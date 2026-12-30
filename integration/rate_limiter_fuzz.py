"""Differential fuzzing of the Lean rate limiter against python-snap7's ``RequestRateLimiter``.

Random requests, some while earlier ones still wait, are made to ``acquire()`` with a clock and a
sleep of this script's; the oracle (kind ``ratelimit``) must give the same waits and refusals.
Rates and times are whole powers of two and whole ticks, which floating point holds exactly.

Run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/rate_limiter_fuzz.py [--seed 1] [--count 4000]
"""

from __future__ import annotations

import argparse
import random

from _oracle import compare
from snap7.error import S7RateLimitError
from snap7.rate_limiter import RequestRateLimiter


def case(rng: random.Random) -> tuple[str, str]:
    period = 2 ** rng.randrange(8)
    rate = 2.0 ** rng.randrange(-3, 11)
    tick = 1 / (rate * period)
    fixed = rng.random() < 0.4
    burst = None if rng.random() < 0.3 else rng.randint(1, 12)
    blocks = rng.random() < 0.6
    now = start = rng.randrange(10**6)
    slept: list[float] = []

    limiter = RequestRateLimiter(
        rate,
        algorithm="fixed" if fixed else "token_bucket",
        behavior="block" if blocks else "raise",
        burst_capacity=burst,
        _clock=lambda: now * tick,
        _sleep=slept.append,
    )
    times: list[int] = []
    delays: list[str] = []
    for _ in range(rng.randint(1, 40)):
        now += rng.choice(
            [0, 0, 1, rng.randrange(3 * period), rng.randrange(20 * period)]
        )
        times.append(now)
        slept.clear()
        try:
            limiter.acquire()
        except S7RateLimitError:
            delays.append("x")
            continue
        ticks = slept[0] / tick if slept else 0.0
        delays.append(str(int(ticks)) if ticks.is_integer() else str(ticks))
    algorithm = "fixed" if fixed else str(limiter.burst_capacity)
    line = f"ratelimit {period} {algorithm} {int(blocks)} {start} {','.join(map(str, times))}"
    return line, "accept " + ",".join(delays)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=4000)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    return compare([case(rng) for _ in range(args.count)], args.seed)


if __name__ == "__main__":
    raise SystemExit(main())
