"""How a client session ends: its TCP connection closes and nothing else is sent.

RFC 1006 releases a connection by closing TCP. A COTP disconnect request (or any
other byte) at the end of a session is a failure in every fixture that uses this.
"""

from __future__ import annotations

import socket


def peer_closed(connection: socket.socket) -> bool:
    """Wait for the next byte or the end of the connection; do not consume a byte."""
    try:
        return not connection.recv(1, socket.MSG_PEEK)
    except ConnectionResetError:
        return True


def expect_close(connection: socket.socket, message: str) -> None:
    if not peer_closed(connection):
        raise RuntimeError(message)
