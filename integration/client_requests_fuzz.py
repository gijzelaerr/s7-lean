# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean model of how python-snap7's client splits and matches requests.

``Client.read_area`` and ``Client.write_area`` run on a client that records its requests instead
of sending them (kinds ``readsplit`` and ``writesplit``). ``_send_receive_parallel`` reads real
reply PDUs, some out of order, repeated, unknown, refused or cut short, from a connection that
times out when none is left (``gather``). ``szl_list_ids`` and
``parse_process_image_partitions_szl`` read mutated lists (``szlids``, ``partitions``).

Run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/client_requests_fuzz.py [--seed 1] [--count 4000]
"""

from __future__ import annotations

import argparse
import logging
import random
import struct
from typing import Any

from _oracle import compare
from snap7 import Client
from snap7.datatypes import S7DataTypes, S7WordLen
from snap7.szl import parse_process_image_partitions_szl, szl_list_ids
from snap7.type import S7SZL, Area, WordLen


class RecordingClient(Client):
    """A client whose requests are kept and all succeed."""

    def __init__(self, pdu: int) -> None:
        super().__init__()
        self.pdu_length = pdu
        self.requests: list[bytes] = []
        protocol: Any = self.protocol
        protocol.extract_read_data = lambda response, word_len, count: [0] * count
        protocol.check_write_response = lambda response: None

    def _send_receive_with_reconnect(
        self, build: Any, *args: Any, **kwargs: Any
    ) -> Any:
        self.requests.append(build())
        return {}


def request_parts(pdu: bytes) -> tuple[int, int, bytes]:
    """The start (in the client's units), count and data of a read or write request."""
    word_len = S7WordLen(pdu[15])
    count = struct.unpack(">H", pdu[16:18])[0]
    address = int.from_bytes(pdu[21:24], "big")
    if not S7DataTypes.is_element_addressed(word_len):
        address //= 8
    return address, count, pdu[28:]


def split_case(rng: random.Random) -> tuple[str, str]:
    pdu = rng.choice([240, 480, 960, rng.randrange(20, 70), rng.randrange(20, 70)])
    word_len = rng.choice(list(WordLen))
    width = S7DataTypes.get_size_bytes(S7WordLen(word_len))
    limit = 2**24 if S7DataTypes.is_element_addressed(S7WordLen(word_len)) else 2**21
    size = rng.choice([0, 1, rng.randrange(60), rng.randrange(3 * pdu // width + 2)])
    if word_len == WordLen.Bit:
        size = min(size, 60)
    start = rng.choice(
        [
            0,
            rng.randrange(1000),
            rng.randrange(limit),
            limit - size * width + rng.randint(-2, 2),
        ]
    )
    client = RecordingClient(pdu)
    if rng.random() < 0.5:
        line = f"readsplit {pdu} {word_len.value} {start} {size}"
        try:
            client.read_area(Area.DB, 1, start, size, word_len)
        except Exception:
            return line, "reject"
        parts = [request_parts(request) for request in client.requests]
        return line, "accept" + "".join(f" {at}:{count}" for at, count, _ in parts)
    data = bytearray(rng.randbytes(size * width + rng.choice([0, 0, 0, 0, 1])))
    line = f"writesplit {pdu} {word_len.value} {start} {data.hex() or '-'}"
    try:
        client.write_area(Area.DB, 1, start, data, word_len)
    except Exception:
        return line, "reject"
    parts = [request_parts(request) for request in client.requests]
    return line, "accept" + "".join(
        f" {at}:{part.hex() or '-'}" for at, _, part in parts
    )


class ScriptedConnection:
    """Replies one after the other, then a timeout."""

    def __init__(self, replies: list[bytes]) -> None:
        self.replies = list(replies)
        self.connected = True
        self.timeout = 5.0

    def send_data(self, data: bytes) -> None:
        pass

    def data_available(self, timeout: float = 0.0) -> bool:
        return bool(self.replies)

    def receive_data(self) -> bytes:
        return self.replies.pop(0)


def reply_pdu(sequence: int, number: int, error: int = 0) -> bytes:
    """A read reply of one item that holds ``number``."""
    data = struct.pack(">BBHH", 0xFF, 0x04, 16, number)
    head = struct.pack(">BBHHHHH", 0x32, 3, 0, sequence, 2, len(data), error)
    return head + bytes([0x04, 1]) + data


def gather_case(rng: random.Random) -> tuple[str, str]:
    sequences = rng.sample(range(1, 30), rng.randint(1, 8))
    order = [*sequences]
    rng.shuffle(order)
    if rng.random() < 0.3:
        order.insert(rng.randrange(len(order) + 1), rng.choice([99, *sequences]))
    if rng.random() < 0.15:
        order.pop()
    replies: list[bytes] = []
    texts: list[str] = []
    refusing = rng.random() < 0.3
    for number, sequence in enumerate(order):
        if refusing and rng.random() < 0.2:
            replies.append(
                rng.choice(
                    [
                        reply_pdu(sequence, number, 0x8104),
                        reply_pdu(sequence, number)[:-1],
                    ]
                )
            )
            texts.append(f"refused:{sequence}")
        elif refusing and rng.random() < 0.05:
            replies.append(reply_pdu(sequence, number)[: rng.randrange(6)])
            texts.append("short")
        else:
            replies.append(reply_pdu(sequence, number))
            texts.append(f"ok:{sequence}:{number}")
    line = f"gather {','.join(map(str, sequences))} {','.join(texts) or '-'}"
    connection = ScriptedConnection(replies)
    client: Any = Client()
    client.connected = True
    client.connection = connection
    requests = [
        (place, struct.pack(">BBHHHH", 0x32, 1, 0, sequence, 0, 0))
        for place, sequence in enumerate(sequences)
    ]
    try:
        results = client._send_receive_parallel(requests)
    except Exception:
        return line, f"accept raises {str(connection.connected).lower()}"
    shown = "".join(
        f" {place}:{int.from_bytes(response['raw_data'][4:6], 'big')}"
        for place, response in results.items()
    )
    return line, "accept" + shown


def list_cases(rng: random.Random) -> list[tuple[str, str]]:
    size = rng.choice([2, 4, 4, rng.randrange(8)])
    count = rng.randrange(6)
    extra = rng.choice([0, 0, 0, 1, -1, 5, -size])
    body = rng.randbytes(max(size * count + extra, 0))
    data = (struct.pack(">HH", size, count) + body)[: rng.choice([1000, 1000, 1000, 3])]
    szl = S7SZL()
    szl.Header.LengthDR = len(data)
    for index, byte in enumerate(data):
        szl.Data[index] = byte
    try:
        ids = f"accept {szl_list_ids(szl).hex() or '-'}"
    except Exception:
        ids = "reject"
    try:
        records = parse_process_image_partitions_szl(szl)
        found = "accept" + "".join(f" {r.partition}:{r.usage}:{r.ob}" for r in records)
    except Exception:
        found = "reject"
    return [(f"szlids {data.hex()}", ids), (f"partitions {data.hex()}", found)]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=4000)
    args = parser.parse_args()
    logging.disable(logging.ERROR)
    rng = random.Random(args.seed)
    cases: list[tuple[str, str]] = []
    for _ in range(args.count):
        cases += [split_case(rng), gather_case(rng), *list_cases(rng)]
    for pdu in [0, 239, 240, 479, 480, 959, 960, 65535]:
        client = RecordingClient(pdu)
        client._auto_tune_parallel()
        cases.append((f"parallel {pdu}", f"accept {client.max_parallel}"))
    return compare(cases, args.seed)


if __name__ == "__main__":
    raise SystemExit(main())
