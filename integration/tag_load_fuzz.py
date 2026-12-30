# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean tag list model against python-snap7's loaders.

Random CSV tables, JSON objects, browse results and TIA Portal XML documents are written as files
have them and loaded by ``load_csv``, ``load_json``, ``from_browse`` and ``load_tia_xml``; the
oracle (kinds ``tagscsv``, ``tagsjson``, ``tagsbrowse`` and ``tagsxml``) gets the rows, values and
elements Python's own parsers make of them. Wrong numbers, offsets, bits and repeated names occur.

Run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/tag_load_fuzz.py [--seed 1] [--count 1500]
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import random
import xml.etree.ElementTree as ET
from collections.abc import Callable
from typing import Any

from _oracle import compare, text_hex
from snap7.tags import Tag, from_browse, load_csv, load_json, load_tia_xml

TYPES = [
    "BOOL",
    "Bool",
    "bool",
    "INT",
    "Int",
    "REAL",
    "STRING[20]",
    "Time_Of_Day",
    "Date_And_Time",
    "DTL",
    "LTime",
    "MyUdt",
    "Array[0..3] of Int",
    "",
]
NAMES = ["a", "b", "motor speed", "x.y", "Motor", " padded ", "n1", "n2", "n3", "n4"]


def verdict(load: Callable[[], dict[str, Tag]]) -> str:
    try:
        tags = load()
    except Exception:
        return "reject"
    fields = []
    for name, t in tags.items():
        lid = t.access_sequence[0] if t.access_sequence else 0
        assert name == t.name
        fields.append(
            f"{text_hex(name)}:{t.db_number}:{t.byte_offset}:{text_hex(t.datatype)}:"
            f"{t.bit}:{t.count}:{lid}:{t.symbol_crc}"
        )
    return " ".join(["accept", *fields])


def number_text(rng: random.Random) -> str:
    good = str(rng.randrange(300))
    return rng.choice([*[good] * 25, f" {good}", f"+{good}", "1_0", "x", "-3"])


def offset_text(rng: random.Random) -> str:
    good = str(rng.randrange(300))
    if rng.random() < 0.4:
        good += f".{rng.randrange(8)}"
    return rng.choice([*[good] * 25, f"{good} ", f"{good}.1", "-1", "2.9", ""])


def csv_case(rng: random.Random) -> tuple[str, str]:
    columns = ["tag", "db", "offset", "type"] + ["bit"] * (rng.random() < 0.5)
    rows = []
    for _ in range(rng.randint(1, 4)):
        bit = rng.choice(["", " ", "0", "3", "7", "1", "2", "5", " 4 ", "8", "-1", "z"])
        cells = [
            rng.choice(NAMES),
            number_text(rng),
            offset_text(rng),
            rng.choice(TYPES),
            bit,
        ]
        rows.append(cells[: len(columns)])
    out = io.StringIO()
    csv.writer(out).writerows([columns, *rows])
    text = out.getvalue()
    line = " ".join(
        ["tagscsv", *(":".join(text_hex(cell) for cell in row) for row in rows)]
    )
    return line, verdict(lambda: load_csv(text))


def json_value(value: int | str) -> str:
    return f"#{value}" if isinstance(value, int) else text_hex(value)


def json_case(rng: random.Random) -> tuple[str, str]:
    data: dict[str, dict[str, Any]] = {}
    for _ in range(rng.randint(1, 4)):
        info: dict[str, Any] = {
            "db": rng.choice([rng.randrange(100), number_text(rng)]),
            "offset": rng.choice([rng.randrange(-1, 100), offset_text(rng)]),
            "type": rng.choice(TYPES),
        }
        if rng.random() < 0.5:
            info["bit"] = rng.choice([0, 0, 1, 7, "3", "5", 8, ""])
        data[rng.choice([*NAMES, ""])] = info
    items = []
    for name, info in data.items():
        fields = [
            text_hex(name),
            json_value(info["db"]),
            json_value(info["offset"]),
            text_hex(info["type"]),
        ]
        if "bit" in info:
            fields.append(json_value(info["bit"]))
        items.append(":".join(fields))
    return " ".join(["tagsjson", *items]), verdict(
        lambda: load_json(json.dumps(data, indent=1))
    )


def browse_case(rng: random.Random) -> tuple[str, str]:
    defaults: dict[str, Any] = {
        "name": "",
        "lid": 0,
        "symbol_crc": 0,
        "db_number": 0,
        "byte_offset": 0,
        "data_type": "BYTE",
        "count": 1,
    }
    variables, fields = [], []
    for _ in range(rng.randrange(5)):
        full: dict[str, Any] = {
            "name": rng.choice([*NAMES, ""]),
            "lid": rng.randrange(50),
            "symbol_crc": rng.randrange(2**32),
            "db_number": rng.randrange(100),
            "byte_offset": rng.randrange(1000),
            "data_type": rng.choice(TYPES),
            "count": rng.randint(1, 9),
        }
        given = {k: v for k, v in full.items() if rng.random() < 0.8}
        variables.append(given)
        v = defaults | given
        fields.append(
            f"{text_hex(v['name'])}:{v['lid']}:{v['symbol_crc']}:{v['db_number']}:"
            f"{v['byte_offset']}:{text_hex(v['data_type'])}:{v['count']}"
        )
    return " ".join(["tagsbrowse", *fields]), verdict(lambda: from_browse(variables))


def tokens(element: ET.Element) -> list[str]:
    attributes = "".join(
        f":{text_hex(k)}={text_hex(v)}" for k, v in element.attrib.items()
    )
    own = f"{text_hex(element.tag)}:{text_hex(element.text or '')}:{len(element)}{attributes}"
    return [own, *(t for child in element for t in tokens(child))]


def xml_case(rng: random.Random) -> tuple[str, str]:
    space = rng.choice(["", "", "{urn:siemens}"])
    root = ET.Element(rng.choice(["Document", "SW.Blocks.GlobalDB", "Member"]))
    for _ in range(rng.choice([0, 1, 1, 1, 2])):
        attributes = ET.SubElement(root, rng.choice(["", space]) + "AttributeList")
        for _ in range(rng.randrange(3)):
            child = ET.SubElement(
                attributes, rng.choice(["Number", "Number", "Name", "MemoryNumber"])
            )
            child.text = rng.choice(["", "x", number_text(rng), number_text(rng)])
    parents = [root, ET.SubElement(root, space + "Section")]
    for _ in range(rng.randrange(6)):
        attrs = {
            "Name": rng.choice([*NAMES, ""]),
            "Datatype": rng.choice(TYPES),
            "Offset": offset_text(rng),
        }
        member = ET.SubElement(
            rng.choice(parents),
            space + rng.choice(["Member", "Member", "Member", "Comment"]),
            {k: v for k, v in attrs.items() if rng.random() < 0.93},
        )
        parents.append(member)
    text = ET.tostring(root, encoding="unicode")
    parsed = ET.fromstring(text)
    return " ".join(["tagsxml", *tokens(parsed)]), verdict(
        lambda: load_tia_xml(text + "\n")
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=1500)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    cases = [
        make(rng)
        for _ in range(args.count)
        for make in (csv_case, json_case, browse_case, xml_case)
    ]
    return compare(cases, args.seed)


if __name__ == "__main__":
    raise SystemExit(main())
