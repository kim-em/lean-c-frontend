# Third-party tools and test material

Nothing listed here is committed to this repository. Each item is fetched
at test time at the pinned version, and its licence at that version is
recorded here.

## Tools

| Tool | Source | Pinned commit | Licence |
|---|---|---|---|
| Csmith | https://github.com/csmith-project/csmith | `0cdc710315cfee9035e22ef4363ca479270d1934` | BSD-style (Csmith `COPYING`: "often called the BSD License") |
| YARPGen | https://github.com/intel/yarpgen | `95bbeab657f1dbcbc37d3b55c6f06455aed02b54` | Apache-2.0 (`LICENSE.txt`) |

The pins are in `scripts/install-tools.sh`, which checks out exactly these
commits and verifies them. Generated programs are produced in CI from fixed
seeds and are never committed.

## Test suites and programs

None yet. Later milestones add SQLite, Lua, zlib, musl and libc-test,
Valkey or curl, and c-testsuite, each with a pinned version, a checksum and
its licence.
