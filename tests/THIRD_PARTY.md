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

Fetched by `tests/realcode/run.sh`, `tests/realcode/musl.sh` and
`tests/realcode/valkey.sh` into a
cache directory and verified against the SHA-256 checksums pinned there.

| Program | Version | Source | Licence |
|---|---|---|---|
| zlib | 1.3.1 | https://github.com/madler/zlib/releases/download/v1.3.1/zlib-1.3.1.tar.gz | zlib licence |
| Lua | 5.4.7 | https://www.lua.org/ftp/lua-5.4.7.tar.gz | MIT |
| Lua test suite | 5.4.7 | https://www.lua.org/tests/lua-5.4.7-tests.tar.gz | MIT |
| SQLite (amalgamation and shell) | 3.47.2 | https://www.sqlite.org/2024/sqlite-amalgamation-3470200.zip | public domain |
| c-testsuite | commit `5c7275656d751de0e68b2d340a95b5681858ed07` | https://github.com/c-testsuite/c-testsuite | MIT; some cases come from TinyCC and are LGPL |
| musl | 1.2.5 | https://musl.libc.org/releases/musl-1.2.5.tar.gz (the release signature, `musl-1.2.5.tar.gz.asc`, checked against musl's key `8364 8929 0BB6 B70F 99FF DA05 56BC DB59 3020 450F` when the checksum was pinned) | MIT (`COPYRIGHT`; some parts under BSD-style or public-domain terms compatible with it, listed there) |
| libc-test | commit `f2bac7711bec93467b73bec1465579ea0b8d5071` (2024-10-22), its `git archive` | https://repo.or.cz/libc-test.git (git.musl-libc.org's libc-test, mirrored) | MIT (`COPYRIGHT`) |
| Valkey (with its bundled hiredis, linenoise, Lua 5.1, hdr_histogram and fpconv, and its Tcl test suite) | 8.1.13 | https://github.com/valkey-io/valkey/archive/refs/tags/8.1.13.tar.gz | BSD-3-Clause (`COPYING`); hiredis BSD-3-Clause, linenoise BSD-2-Clause, Lua MIT, hdr_histogram CC0 1.0 (public domain), fpconv Boost Software License 1.0 |

The performance tests (`tests/perf`) generate their inputs; they use no
third-party material.
