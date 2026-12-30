# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean data types model against python-snap7's ``S7DataTypes``.

``encode_address`` (kind ``dtaddress``), ``encode_s7_data`` (``dtencode``), ``decode_s7_data``
(``dtdecode``) and ``parse_address`` (``dtparse``) on random ranges, values, bytes and mutated
ASCII addresses. A REAL is compared by its bits, and a NaN is left out: Python may change its
payload.

Run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/data_types_fuzz.py [--seed 1] [--count 4000]
"""

from __future__ import annotations

import argparse
import math
import random
import struct

from _oracle import compare, text_hex
from snap7.datatypes import S7Area, S7DataTypes, S7WordLen

ADDRESSES = [
    "DB1.DBX0.0",
    "DB12.DBX10.7",
    "DB1.DBX5",
    "DB1.DBB3",
    "DB1.DBW10",
    "DB65535.DBD4",
    "M10.5",
    "MW20",
    "MD4",
    "M7",
    "I0.0",
    "IW20",
    "ID1",
    "I3",
    "Q0.1",
    "QW2",
    "QD8",
    "Q9",
]
ALPHABET = "0123456789DBXWMIQ._ -+\tdbmiq,"
EDGES = [0, 1, 7, 255, 256, 65535, 65536, 2**21 - 1, 2**21, 2**24 - 1, 2**24, -1]


def number(rng: random.Random) -> int:
    if rng.random() < 0.5:
        return rng.choice(EDGES) + rng.randint(-2, 2)
    return rng.randrange(2 ** rng.randrange(1, 26))


def address_case(rng: random.Random) -> tuple[str, str]:
    area, word_len = rng.choice(list(S7Area)), rng.choice(list(S7WordLen))
    db, start, count = number(rng), number(rng), number(rng)
    try:
        python = (
            "accept "
            + S7DataTypes.encode_address(area, db, start, word_len, count).hex()
        )
    except Exception:
        python = "reject"
    return f"dtaddress {int(area)} {db} {start} {int(word_len)} {count}", python


def from_bits(bits: int) -> float:
    return float(struct.unpack(">f", struct.pack(">I", bits))[0])


def encode_case(rng: random.Random) -> tuple[str, str]:
    word_len = rng.choice(list(S7WordLen))
    values: list[int] = []
    for _ in range(rng.randint(1, 6)):
        if word_len == S7WordLen.REAL:
            bits = rng.randrange(2**32)
            values.append(0 if math.isnan(from_bits(bits)) else bits)
        else:
            size = 8 * S7DataTypes.WORD_LEN_SIZE[word_len]
            edge = rng.choice([0, 2 ** (size - 1), 2**size]) + rng.randint(-2, 2)
            values.append(
                rng.choice([edge, -edge, rng.randrange(-(2 ** (size - 1)), 2**size)])
            )
    given = (
        [from_bits(v) for v in values] if word_len == S7WordLen.REAL else list(values)
    )
    try:
        python = "accept " + S7DataTypes.encode_s7_data(given, word_len).hex()
    except Exception:
        python = "reject"
    return f"dtencode {int(word_len)} {','.join(map(str, values))}", python


def decode_case(rng: random.Random) -> tuple[str, str] | None:
    word_len = rng.choice(list(S7WordLen))
    count = rng.randrange(6)
    size = count * S7DataTypes.WORD_LEN_SIZE[word_len] + rng.choice([0, 0, 0, 1, -1, 3])
    data = bytes(
        rng.choice([0, 1, 255, rng.randrange(256)]) for _ in range(max(size, 0))
    )
    try:
        values = S7DataTypes.decode_s7_data(data, word_len, count)
        if word_len == S7WordLen.REAL:
            if any(math.isnan(v) for v in values):
                return None
            values = [int.from_bytes(struct.pack(">f", v), "big") for v in values]
        python = "accept " + (",".join(str(int(v)) for v in values) or "-")
    except Exception:
        python = "reject"
    return f"dtdecode {int(word_len)} {count} {data.hex() or '-'}", python


def parse_case(rng: random.Random) -> tuple[str, str]:
    chars = list(rng.choice(ADDRESSES))
    for _ in range(rng.randrange(4)):
        position = rng.randrange(len(chars) + 1)
        op = rng.randrange(4)
        if op == 0 or not chars:
            chars.insert(position, rng.choice(ALPHABET))
        elif op == 1:
            chars[position % len(chars)] = rng.choice(ALPHABET)
        elif op == 2:
            del chars[position % len(chars)]
        else:
            chars.insert(position, str(rng.randrange(1000)))
    text = "".join(chars)
    try:
        area, db, offset = S7DataTypes.parse_address(text)
        python = f"accept {area.name} {db} {offset}"
    except Exception:
        python = "reject"
    return f"dtparse {text_hex(text)}", python


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=4000)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    cases = []
    for _ in range(args.count):
        cases += [address_case(rng), encode_case(rng), parse_case(rng)]
        decoded = decode_case(rng)
        if decoded:
            cases.append(decoded)
    return compare(cases, args.seed)


if __name__ == "__main__":
    raise SystemExit(main())
