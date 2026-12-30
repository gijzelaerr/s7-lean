# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean whole-block model against ``Client.get_pg_block_info``.

Random blocks, most with a load size and MC7 size that fit and some without, are read by
python-snap7 and by the oracle (kind ``wholeblock``). The author, family and name are compared up
to their first NUL, where ``TS7BlockInfo``'s character fields end.

Run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/whole_block_fuzz.py [--seed 1] [--count 3000]
"""

from __future__ import annotations

import argparse
import random

from _oracle import compare
from snap7.client import Client


def block(rng: random.Random) -> bytes:
    size = rng.choice(
        [rng.randrange(36), rng.randint(34, 94), rng.randint(92, 400), 92]
    )
    data = bytearray(rng.randrange(1, 256) for _ in range(size))
    if size >= 36:
        load = size if rng.random() < 0.85 else rng.randrange(500)
        data[8:12] = load.to_bytes(4, "big")
        room = size - 92
        mc7 = rng.randint(0, room) if room >= 0 else 0
        if rng.random() < 0.15:
            mc7 = max(0, room + rng.randint(0, 2))
        data[34:36] = mc7.to_bytes(2, "big")
    return bytes(data)


def python_verdict(client: Client, data: bytes) -> str:
    try:
        info = client.get_pg_block_info(bytearray(data))
    except Exception:
        return "reject"

    def date(text: bytes) -> str:
        return "/".join(str(int(part)) for part in text.split(b"/"))

    numbers = [
        info.BlkFlags,
        info.BlkLang,
        info.BlkType,
        info.BlkNumber,
        info.LoadSize,
        info.MC7Size,
        info.LocalData,
        info.SBBLength,
    ]
    texts = [bytes(t).hex() or "-" for t in (info.Author, info.Family, info.Header)]
    fields = [
        *map(str, numbers),
        date(info.CodeDate),
        date(info.IntfDate),
        *texts,
    ]
    return "accept " + " ".join(fields)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=3000)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    client = Client()
    # block() writes no NUL into the texts, so they are compared whole
    blocks = [block(rng) for _ in range(args.count)]
    return compare(
        [(f"wholeblock {b.hex() or '-'}", python_verdict(client, b)) for b in blocks],
        args.seed,
    )


if __name__ == "__main__":
    raise SystemExit(main())
