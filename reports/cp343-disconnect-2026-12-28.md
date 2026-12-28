# A CP 343-1 stops accepting connections after s7-lean sessions (2026-12-28)

**Setup:** CPU 315-2AG10 (firmware V2.0.8) behind a CP 343-1. The CPU reports at most 16 connections.
Everything was read-only.

**What happened:** s7-lean's command-line tool opens one connection per command. After 14 sessions the CP closed
every new TCP connection right after the COTP connection request. python-snap7 was refused in the same way
afterwards, on three tries 15 s apart. Captures of two earlier days with s7-lean show the same: 14 sessions, then
refusals. python-snap7 and six other clients had just run against the same CPU without trouble.

**Difference on the wire:** s7-lean ended each session with a COTP disconnect request. The CP answered it with a TCP
reset. The other clients close the TCP connection and send no such request.

**Known behaviour:** python-snap7 had the same fault on a CPU 313C behind a CP 343-1
([python-snap7#972](https://github.com/gijzelaerr/python-snap7/issues/972)): the CP answered the request with a reset
and kept the connection's resource until the PLC restarted. Closing only the TCP connection released it.

**Change:** `Transport.disconnect` no longer sends the request. It shuts down its sending side, waits at most one second
for the peer to close, and closes the socket, as python-snap7 does. The integration peers now fail when a client sends
anything at the end of a session.

**Not checked yet:** the changed client on this CPU. It refuses all connections and probably needs a power cycle first.
