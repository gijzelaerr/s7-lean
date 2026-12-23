# Classic S7 0.6.0 readiness — 2026-12-23

The repository owner approved releasing s7-lean on 2026-12-23. `v0.6.0` is the merge commit
of the change that adds this record. No completeness gate changes state in this release.
See [the release notes](../docs/releases/0.6.0.md) for what changed since 0.5.0.

## Corpus

Conformance corpus 1.7.0 has not been published before; the latest published corpus is
1.2.0. This change only sets its `lean_s7_version` to 0.6.0.

## Local validation of the candidate (Linux, Lean 4.37.0-rc1)

- A build from a clean checkout of all seven targets, `s7-lean-tests` (589 DB layout leaves
  in 31 standard DBs matched) and `s7-lean-axioms` (5,344 theorems, 290 documented names,
  179 of 181 codecs, 0 failures).
- All eight generated corpora reproduce exactly; `corpus_package.py --check` and
  `--verify-package`, `conformance.py verify` and `check-oracle` pass.
- `integration/run.py` and `cli_smoke.py` pass against python-snap7 3.0.0. The python-snap7
  consumer matches the baselines of 3.0.0 (95 agree, 302 gap, 52 ambiguity, 141 disagree)
  and 3.8.0 (429, 85, 14, 62).
- All 18 differential fuzzers agree with python-snap7 `ae5f75b`, seeds 1 to 3. This change
  moves the commit CI pins from `d011681` to `ae5f75b`.
- The native Snap7 endpoint tests, client request vectors and chunk sequences pass.
- Every TLA+ configuration gives its recorded result under TLC 1.7.4.
- Ruff 0.16.8 lint and format pass on `integration/` and `tla/`.

Not run locally: the Wireshark corpus comparison, the real-capture replay and the resource
soak. The latest scheduled soak on `main` (2026-12-22, commit `e143aa1`) passed on Linux; its
macOS job was cancelled after 15 minutes with no step run, so there is no macOS soak evidence
for this version unless a later run provides it.

## Not covered

Nothing here qualifies a controller. The hardware items open at 0.5.0 stay open; see
[that record](release-readiness-0.5.0-2026-12-09.md) and `docs/COMPLETENESS.md`.
