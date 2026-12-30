# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean DB row model against python-snap7's ``Row``.

``Row.set_value`` writes random values of every type, some out of range, of another kind or past
the end of the DB, onto random bytes (kind ``rowset``); ``Row.write`` and ``Row.read`` move a row
to and from a client that records it (``rowwrite``, ``rowread``), and so do ``DB.write`` and
``DB.read`` for a table of rows (``tablewrite``). The texts
``get_time`` and ``str(timedelta)`` give are compared too (``timetext``, ``spantext``). A float's bits are Python's own,
and a NaN is left out. Numbers and text for a REAL or LREAL, which Python's ``float()`` reads, are
not modelled.

Run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/row_write_fuzz.py [--seed 1] [--count 8000]
"""

from __future__ import annotations

import argparse
import logging
import math
import random
import struct
from datetime import date, datetime, timedelta
from typing import Any

from _oracle import compare, text_hex
from snap7.util import get_time
from snap7.util.db import DB, Row

INTEGERS = {
    "BYTE": (0, 8),
    "USINT": (0, 8),
    "SINT": (1, 8),
    "WORD": (0, 16),
    "UINT": (0, 16),
    "INT": (1, 16),
    "DWORD": (0, 32),
    "UDINT": (0, 32),
    "DINT": (1, 32),
    "LWORD": (0, 64),
    "ULINT": (0, 64),
    "LINT": (1, 64),
}
KINDS = {
    "BOOL": "bool",
    **dict.fromkeys(INTEGERS, "int"),
    "REAL": "float",
    "LREAL": "float",
    "CHAR": "char",
    "WCHAR": "char",
    "TIME": "time",
    "S5TIME": "s5time",
    "DATE": "date",
    "TOD": "day",
    "TIME_OF_DAY": "day",
    "LTOD": "day",
    "LTIME": "span",
    "DTL": "moment",
    "LDT": "moment",
    "DT": "moment",
    "DATE_AND_TIME": "moment",
    "STRING": "text",
    "FSTRING": "text",
    "WSTRING": "text",
    "UDT": "int",
}
SECOND = 10**6


def moment(rng: random.Random) -> datetime:
    year = rng.choice(
        [
            rng.randint(1990, 2089),
            rng.randint(1, 9999),
            *(1969, 1970, 1989, 2090, 2262, 2554, 2555),
        ]
    )
    day = date(year, 1, 1) + timedelta(days=rng.choice([0, 58, 59, rng.randrange(365)]))
    parts = rng.randrange(24), rng.randrange(60), rng.randrange(60)
    return datetime(  # noqa: DTZ001  (PLC times have no zone)
        day.year,
        day.month,
        day.day,
        *parts,
        rng.choice([0, 999999, rng.randrange(SECOND)]),
    )


def value_of(kind: str, type_: str, rng: random.Random) -> Any:
    if kind == "bool":
        return rng.random() < 0.5
    if kind == "int":
        signed, bits = INTEGERS.get(type_, (1, 16))
        top = 2 ** (bits - signed)
        edges = [0, 1, -1, top - 1, top, -top, -top - 1]
        return rng.choice([*edges, *[rng.randrange(-top * signed, top)] * 7])
    if kind == "float":
        value = struct.unpack(">d", rng.randbytes(8))[0]
        small = struct.unpack(">f", rng.randbytes(4))[0]
        return rng.choice([v for v in (value, small, 0.1, 1.5) if not math.isnan(v)])
    if kind == "char":
        text = chr(rng.choice([65, 233, 255, 256, 0xD800, 0xFFFF, 0x1F600, 32]))
        return rng.choice([text] * 8 + ["", text * 2])
    if kind == "time":
        fields = [
            rng.randrange(30),
            rng.randrange(26),
            rng.randrange(62),
            rng.randrange(62),
        ]
        widths = [f"{f:0{rng.choice([1, 1, 1, 1, 1, 2])}d}" for f in fields]
        ms = str(rng.randrange(1000)).zfill(rng.choice([1, 2, 3]))
        text = rng.choice(["", "-"]) + ":".join(widths) + "." + ms
        return rng.choice(
            [
                *[text] * 12,
                "",
                text + " ",
                text[:-1],
                "24:20:31:23.647",
                "-24:20:31:23.649",
            ]
        )
    if kind == "s5time":
        span = timedelta(microseconds=rng.randrange(-5, 10 ** rng.randrange(3, 11)))
        text = str(span)
        return rng.choice(
            [span, text, text, f" {text} ", "2:46:30", "2:46:31", "1:2:3"]
        )
    if kind == "date":
        limits = [
            date(1989, 12, 31),
            date(1990, 1, 1),
            date(2168, 12, 31),
            date(2169, 1, 1),
        ]
        return rng.choice([*limits, *[moment(rng).date()] * 6])
    if kind == "day":
        edges = [-1, 0, 86400 * SECOND - 1, 86400 * SECOND]
        return timedelta(
            microseconds=rng.choice([*edges, *[rng.randrange(86400 * SECOND)] * 8])
        )
    if kind == "span":
        limit = 2**63 // 1000
        edges = [limit, limit + 1, -limit, -limit - 1]
        return timedelta(
            microseconds=rng.choice([*edges, *[rng.randrange(-limit, limit)] * 6])
        )
    if kind == "moment":
        return moment(rng)
    alphabet = rng.choice(["ab c", "aé ", "aéΩ", "a\U0001f600"])
    return "".join(rng.choice(alphabet) for _ in range(rng.randrange(9)))


def value_text(value: Any) -> str:
    if isinstance(value, bool):
        return f"bool:{int(value)}"
    if isinstance(value, int):
        return f"int:{value}"
    if isinstance(value, float):
        try:
            single = str(int.from_bytes(struct.pack(">f", value), "big"))
        except OverflowError:
            single = "x"
        return f"float:{single}:{int.from_bytes(struct.pack('>d', value), 'big')}"
    if isinstance(value, str):
        return "text:" + (",".join(str(ord(c)) for c in value) or "-")
    if isinstance(value, datetime):
        fields = value.timetuple()[:6]
        return "moment:" + ":".join(map(str, [*fields, value.microsecond]))
    if isinstance(value, date):
        return f"date:{value.year}:{value.month}:{value.day}"
    return f"span:{value // timedelta(microseconds=1)}"


def set_case(rng: random.Random) -> tuple[str, str]:
    base = rng.choice(list(KINDS))
    kind = KINDS[base] if rng.random() < 0.9 else rng.choice(list(KINDS.values()))
    value = value_of(kind, base, rng)
    if base in ("REAL", "LREAL") and not isinstance(value, (float, date, timedelta)):
        value = 0.5
    type_ = base
    if KINDS[base] == "text":
        size = rng.choice(["[8]", "[8]", "[4]", "[0]", "[254]", "[255]", "", " 6 "])
        type_ += size
    if rng.random() < 0.2:
        type_ = type_.lower()
    data = rng.randbytes(rng.choice([0, 20, 40, 60, 60, 300, 300]))
    layout = rng.choice([0, 0, 0, 4])
    offset = rng.choice([0, 0, 2, 10])
    byte = layout + rng.randrange(24)
    index = str(byte)
    if base == "BOOL" and rng.random() < 0.95:
        index += f".{rng.randrange(9)}"
    elif rng.random() < 0.3:
        index += ".0"
    buffer = bytearray(data)
    row = Row(buffer, "", db_offset=offset, layout_offset=layout)
    try:
        row.set_value(index, type_, value)
        python = f"accept {buffer.hex() or '-'}"
    except Exception:
        python = "reject"
    line = (
        f"rowset {data.hex() or '-'} {offset} {layout} {text_hex(index)} "
        f"{text_hex(type_)} {value_text(value)}"
    )
    return line, python


class RecordingClient:
    def __init__(self, answer: bytes) -> None:
        self.answer = answer
        self.written: list[tuple[int, bytes]] = []

    def db_write(self, db: int, start: int, data: bytes) -> None:
        self.written.append((start, bytes(data)))

    def db_read(self, db: int, start: int, size: int) -> bytearray:
        return bytearray(self.answer)


def row_cases(rng: random.Random) -> list[tuple[str, str]]:
    data = rng.randbytes(rng.randrange(40))
    size, offset, skip = rng.randrange(20), rng.randrange(20), rng.choice([0, 0, 1, 5])
    db = DB.__new__(DB)
    db.db_number, db._bytearray = 1, bytearray(data)
    row = Row(db, "", row_size=size, db_offset=offset, row_offset=skip)
    answer = rng.randbytes(size)
    client = RecordingClient(answer)
    row.write(client)  # type: ignore[arg-type]
    [(start, sent)] = client.written
    shown = data.hex() or "-"
    cases = [
        (
            f"rowwrite {shown} {offset} {size} {skip}",
            f"accept {start} {sent.hex() or '-'}",
        )
    ]
    try:
        row.read(client)  # type: ignore[arg-type]
        python = f"accept {db._bytearray.hex() or '-'}"
    except Exception:
        python = "reject"
    cases.append((f"rowread {shown} {offset} {answer.hex() or '-'}", python))
    return cases


def table_cases(rng: random.Random) -> list[tuple[str, str]]:
    """A DB of rows, each with an INT as its id or known by its number."""
    size, offset, skip = rng.randrange(2, 9), rng.randrange(6), rng.choice([0, 0, 1, 3])
    count = rng.randrange(7)
    total = count * (size + skip)
    data = bytearray(rng.randbytes(offset + total + rng.randrange(4)))
    for row in range(count):
        start = offset + row * (size + skip)
        data[start : start + 2] = rng.randrange(-4, 4).to_bytes(2, "big", signed=True)
    named = rng.random() < 0.7
    table = DB(
        1, data, "0 id INT", size, count, "id" if named else None, offset, 0, skip
    )
    keys = [
        int.from_bytes(data[at : at + 2], "big", signed=True) if named else row
        for row in range(count)
        for at in [offset + row * (size + skip)]
    ]
    shown = data.hex() or "-"
    answer = rng.randbytes(total)
    client = RecordingClient(answer)
    table.write(client)  # type: ignore[arg-type]
    sent = "".join(f" {start}:{part.hex() or '-'}" for start, part in client.written)
    key_text = ",".join(text_hex(str(key)) for key in keys) or "-"
    line = f"tablewrite {shown} {offset} {size} {skip} {key_text}"
    table.read(client)  # type: ignore[arg-type]
    read = f"rowread {shown} {offset} {answer.hex() or '-'}"
    return [(line, f"accept{sent}"), (read, f"accept {data.hex() or '-'}")]


def text_cases(rng: random.Random) -> list[tuple[str, str]]:
    """A TIME as ``get_time`` gives it and a duration as Python writes it."""
    top = 10 ** rng.randrange(1, 10)
    ms = rng.choice([-(2**31), 2**31 - 1, *[rng.randrange(-top, top)] * 9])
    text = get_time(bytearray(ms.to_bytes(4, "big", signed=True)), 0)
    us = rng.randrange(10 ** rng.randrange(1, 11)) * rng.choice([1, 1, SECOND])
    us %= 86400 * SECOND
    return [
        (f"timetext {ms}", f"accept {text_hex(text)}"),
        (f"spantext {us}", f"accept {text_hex(str(timedelta(microseconds=us)))}"),
    ]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=8000)
    args = parser.parse_args()
    logging.disable(logging.ERROR)  # python-snap7 logs every repeated id
    rng = random.Random(args.seed)
    cases = [set_case(rng) for _ in range(args.count)]
    for _ in range(args.count // 8):
        cases += row_cases(rng) + table_cases(rng) + text_cases(rng)
    return compare(cases, args.seed)


if __name__ == "__main__":
    raise SystemExit(main())
