"""Differential fuzzing of the Lean model of python-snap7's server events and application calls.

The connections of ``server_session_fuzz.py`` are given to ``Server._handle_client`` again, and the
events it reports, with their area, DB, start and size, are compared with the oracle's (kind
``serverevents``). Random calls an application makes on a ``Server`` (areas registered, locked and
unregistered, events queued past the queue's size and picked, parameters, CPU states, event texts)
are compared too (kind ``serverapi``); a lock that would wait is told by the lock itself.

Run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/server_events_fuzz.py [--seed 1] [--count 400]
"""

from __future__ import annotations

import argparse
import datetime as datetime_module
import logging
import random
from collections.abc import Callable

from _oracle import compare, text_hex
from server_fuzz import ADDRESS, _areas, _clock_text, _FixedClock, _show, new_server
from server_session_fuzz import StreamSocket, stream
from snap7.datatypes import S7Area
from snap7.server import EVC_CLIENT_ADDED, Server
from snap7.type import Parameter, SrvArea, SrvEvent

SERVER_AREAS = {
    SrvArea.PE: S7Area.PE,
    SrvArea.PA: S7Area.PA,
    SrvArea.MK: S7Area.MK,
    SrvArea.CT: S7Area.CT,
    SrvArea.TM: S7Area.TM,
    SrvArea.DB: S7Area.DB,
}
CODES = [1, 2, 4, 8, 0x20, 0x40, 0x80, 0x20000, 0x40000, 0, 0x10, 0x123456, 0x89ABCDEF]


def session_case(rng: random.Random) -> tuple[str, str]:
    areas = _areas(rng)
    cpu = rng.choice([0, 4, 8])
    data = stream(rng, areas)
    server = new_server(cpu, areas)
    server.running = True
    server._emit_event(EVC_CLIENT_ADDED)  # as _server_loop does before the handler
    server._handle_client(StreamSocket(data, rng), ADDRESS)  # type: ignore[arg-type]
    events = []
    while event := server.pick_event():
        assert isinstance(event, SrvEvent)
        events.append(
            f"{event.EvtCode}:{event.EvtParam1}:{event.EvtParam2}:{event.EvtParam3}:{event.EvtParam4}"
        )
    line = f"serverevents {cpu} {_clock_text(_FixedClock.reading)} {_show(areas)} {data.hex() or '-'}"
    return line, " ".join(["accept", *events])


def answer(call: Callable[[], object]) -> str:
    try:
        result = call()
    except (RuntimeError, ValueError):
        return "error"
    return str(result)


def api_case(rng: random.Random) -> tuple[str, str]:
    server = Server(log=False)
    keys = [(rng.choice(list(SrvArea)), rng.randrange(3)) for _ in range(3)]
    calls, answers = [], []
    for _ in range(rng.randint(1, 25)):
        area, index = rng.choice(keys)
        wire = SERVER_AREAS[area]
        name = f"{int(wire)}.{index}"
        op = rng.randrange(13)
        if op <= 2:
            data, read_only = rng.randbytes(rng.randrange(6)), rng.random() < 0.3
            server.register_area(area, index, bytearray(data), read_only=read_only)
            calls.append(f"register.{name}.{int(read_only)}.{data.hex() or '-'}")
            answers.append("ok")
        elif op == 3:
            server.unregister_area(area, index)
            calls.append(f"unregister.{name}")
            answers.append("ok")
        elif op <= 5:
            calls.append(f"lock.{name}")
            lock = server.area_locks.get((wire, index))
            if lock is not None and lock.locked():
                answers.append("waits")
            else:
                ok = answer(lambda a=area, i=index: server.lock_area(a, i))  # type: ignore[misc]
                answers.append("ok" if ok == "0" else ok)
        elif op == 6:
            server.unlock_area(area, index)
            calls.append(f"unlock.{name}")
            answers.append("ok")
        elif op == 7:
            code = rng.choice(CODES)
            server._emit_event(code)
            calls.append(f"emit.{code}")
            answers.append("ok")
        elif op == 8:
            event = server.pick_event()
            calls.append("pick")
            answers.append(
                str(event.EvtCode) if isinstance(event, SrvEvent) else "none"
            )
        elif op == 9:
            if rng.random() < 0.3:
                server.clear_events()
                calls.append("clear")
            else:
                calls.append("emit.7")
                server._emit_event(7)
            answers.append("ok")
        elif op == 10:
            parameter = rng.choice(list(Parameter))
            value = rng.choice([0, -1, 1, 5, 1102])
            result = answer(
                lambda p=parameter, v=value: server.set_param(p, v)  # type: ignore[misc]
            )
            calls += [f"set.{int(parameter)}.{value}", f"get.{int(parameter)}"]
            answers += [
                "ok" if result == "0" else result,
                answer(lambda p=parameter: server.get_param(p)),  # type: ignore[misc]
            ]
        elif op == 11:
            status = rng.choice([0, 4, 8, 1, -1])
            result = answer(lambda s=status: server.set_cpu_status(s))  # type: ignore[misc]
            calls.append(f"cpu.{status}")
            answers.append(str(int(server.cpu_state)) if result == "0" else result)
        else:
            event = SrvEvent()
            event.EvtCode = rng.choice(CODES)
            calls.append(f"text.{event.EvtCode}")
            answers.append(text_hex(server.event_text(event)))
            address = rng.randbytes(4)
            event.EvtSender = Server._event_sender((".".join(map(str, address)), 1))
            calls.append(f"sender.{address.hex()}")
            answers.append(str(event.EvtSender))
    areas = [
        (int(code), i, (code, i) in server._read_only_areas, bytes(data))
        for (code, i), data in server.memory_areas.items()
    ]
    return " ".join(["serverapi", *calls]), " ".join(["accept", *answers, _show(areas)])


def overflow_case(rng: random.Random) -> tuple[str, str]:
    """More events than the queue holds."""
    server = Server(log=False)
    codes = [rng.randrange(1, 2**32) for _ in range(1024 + rng.randint(-2, 40))]
    for code in codes:
        server._emit_event(code)
    picks = rng.randint(1, 5)
    picked = [server.pick_event() for _ in range(picks)]
    answers = [str(e.EvtCode) for e in picked if isinstance(e, SrvEvent)]
    line = " ".join(["serverapi", *(f"emit.{c}" for c in codes), *["pick"] * picks])
    return line, " ".join(["accept", *["ok"] * len(codes), *answers, "-"])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=400)
    args = parser.parse_args()
    logging.disable(logging.CRITICAL)
    rng = random.Random(args.seed)
    datetime_module.datetime = _FixedClock  # type: ignore[misc]
    cases = [session_case(rng) for _ in range(args.count)]
    cases += [api_case(rng) for _ in range(5 * args.count)]
    cases += [overflow_case(rng) for _ in range(5)]
    return compare(cases, args.seed)


if __name__ == "__main__":
    raise SystemExit(main())
