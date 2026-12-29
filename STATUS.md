# Status of LeanCFrontend

## Toolchain

`leanprover/lean4:v4.38.0-rc2`

## Milestones complete

A milestone here is complete when its frontend-side tests pass: GCC, the
interpreter and the `--emit=c` round trip (PLAN.md, *Integration with the
compiler core*). Tests through the core are `lean-verified-c-compiler`'s.

- 1 (skeleton, CI, CLI stub, pinned external preprocessor, header smoke
  test, `docs/INTERFACE.md`)
- 2 (the lexer and parser for the accepted C17 grammar and GNU extensions,
  with positions and the parser round trip; the robustness fuzzing harness;
  the two-translation-unit integration fixtures with their hand-built ASTs,
  `LeanCFrontend.Integration.Fixture`, and expected observations,
  `tests/integration`: stages for milestones 2, 9, 10 and 13)
- 3 (target, types, declarations, linkage, inline semantics and layout;
  the layout proofs; the layout and enum cross-checks)
- 4 (expressions: typing and explicit conversions, sequencing, constant
  evaluation and float literal conversion; the `WellTyped` judgement and
  the checker with its soundness proof; bit-fields of every integer type,
  with GCC's types of their values, `IntKind.bits`)
- 5 (statements, functions and initialisers; the cross-translation-unit
  tests, Testing 5, and the normalised comparison of function bodies,
  Testing 6; every diagnostic has a test, PLAN.md, Testing 2, checked by
  `scripts/diag-coverage.py` in `scripts/test.sh`: errors in
  `tests/elab/fail` and the other must-fail suites, warnings in
  `tests/elab/warn`, diagnostics of syntax trees the parser never builds
  and of implementation limits GCC lacks in
  `tests/LeanCFrontendTests/Diagnostics.lean`; the script's commented
  allowlist names the identifiers no program can produce: the
  `internal.*` invariant failures and a few defensive checks)
- 6 (semantics: the interpreter and its libc model, three-way differential
  testing, Csmith and YARPGen with UB screening, and the constant-folding
  and initialiser proofs; `constFold` covers reads of `constexpr` objects
  and their bit-field members; the open items are under *Notes for
  consumers*, "Outstanding for milestone 6")
- 7 (interfaces and real code; PLAN.md, milestone 7, Testing 6, 9 and 11,
  *Diagnostics*), confirmed by perf-baselines run 51709769794 on 503bcd4b,
  every job of which passed: six perf-baselines shards (AMD EPYC 9V74
  three times, 7763 twice, Intel Xeon 6975P-C) and the nightly job (AMD
  EPYC 9V74), whose figures follow. The JSON encoding and decoding of the
  elaborated AST with its schema (`--emit=json`, `--decode-json`,
  `docs/ast.schema.json`; `tests/json/run.sh`: 723 encodings validate
  against the schema, and the 721 programs encoded round-trip, `decode
  (encode p) = p`, 805 checks in all; every real-code unit round-trips
  too), `docs/AST.md`, machine-readable diagnostics (`--diagnostics=json`,
  `docs/diagnostics.schema.json`: 972 diagnostic outputs validate; the
  must-fail tests assert the identifier, and `scripts/diag-coverage.py`
  finds 436 of the 465 identifiers tested and none untested, 29
  allowlisted; lexer diagnostics keep their macro-expansion chain, #590)
  and recovery at declaration and statement boundaries with genuine later
  diagnostics (#590: the `recovery` suite of
  `tests/LeanCFrontendTests/Syntax.lean`, among the 3752 unit tests that
  pass, and the `count N` fixtures of `tests/elab/fail`, GCC 14's counts,
  among the 1203 elaborator tests). The real code (zlib's 17 translation
  units, Lua's 34, SQLite's 2, c-testsuite's 218, musl's 1285, its
  `crt1.c` and 48 generic files, and Valkey's 132, its 48 bundled files
  and 46 test modules) all pass in that job. SQLite, Lua, zlib and
  c-testsuite pass (`tests/realcode/run.sh`): every translation
  unit elaborates, passes the checker and the JSON round trip, and its
  `--emit=c` output elaborates again without diagnostics to the same text,
  compiles with GCC (`-O0 -std=gnu17`) and defines the same external
  symbols as the original; the projects' own tests then run against the
  programs linked from the `--emit=c` output and agree with GCC's build of
  the original: zlib's example, and minigzip in six modes (the compressed
  bytes identical, and each build decompressing the other's); Lua's test
  suite in the basic mode (`lua -e"_U=true" all.lua`, the suite pinned by
  hash; final OK); the SQLite shell on `tests/realcode/sqlite-smoke.sql`;
  and the 218 c-testsuite programs (00162 and 00207, the variable length
  arrays, included again, 00204, which computes on `long double`, since
  milestone 15, and 00216, the static initialisers of flexible array
  members PLAN.md accepts, since #582) print their `.expected` output and exit with 0.
  musl 1.2.5 for x86_64 (`tests/realcode/musl.sh`): of the 1315 C files
  its Makefile selects, 1282 (and `crt/crt1.c`) go through the same checks
  with musl's own flags (`-std=c99 -D_XOPEN_SOURCE=700`, its include path
  and generated headers), among them the 524 that used to be excluded only
  for the GCC explicit register variables of `arch/x86_64/syscall_arch.h`
  (`register long r10 __asm__("r10")` in `__syscall4` to `__syscall6`), and
  the 252 that used to be excluded for long double (all of libm, the
  `*l` functions, printf and scanf, strtold), elaborated since x87 `long
  double` values are supported (milestone 15); the other 33 are
  excluded, each listed with its reasons in
  `tests/realcode/musl-exclusions.txt`, and each must fail with exit status
  1 and exactly the errors its reasons account for. The 48 generic C files
  that x86_64 files replace are elaborated too, as an inventory outside
  libc.a: all 48 go through the checks; so do the 3 of
  `src/malloc/oldmalloc/`, the malloc its Makefile builds instead of
  mallocng with `MALLOC_DIR=oldmalloc`, kept out of libc.a, which has one
  malloc (#582). The 33 libc exclusions: the 22
  complex `*l` functions (`long double _Complex`, whose values stay
  rejected), 8 x87 asm constraints (`src/math/x86_64/*l.c`), and three
  GNU extensions that `-std=c99` rejects as `-pedantic-errors` does. A
  static libc.a is built from the `--emit=c` objects, GCC's objects of the
  excluded files and the 30 assembly files assembled unchanged, and
  libc-test (a pinned commit) is linked statically against it and against
  GCC's build of all of musl: the 338 tests agree test by test, with one
  result each. 333 pass
  in both on a development host (332 in CI's container, where
  `regression/pthread_atfork-errno-clobber` fails in both as root); 5 fail
  in both against musl 1.2.5 itself; these 6, the 4 tests that only exist
  dynamically linked and the API test's `<unistd.h>` are listed in
  `tests/realcode/libc-test-exclusions.txt`; a test that fails in both
  must give the same output in both, with the failure lines listed there,
  and the API test exactly its two listed errors. The run takes about 85 s
  with 8 jobs (about 60 s in CI's container image on the same host). musl's
  C files are also in the preprocessor agreement test (`tests/cpp/agree.sh`).
  Valkey 8.1.13 (BSD-3-Clause; `tests/realcode/valkey.sh`), the larger
  application: of the 135 C files of src/ that its Makefile compiles for
  valkey-server, valkey-cli, valkey-benchmark and the unit tests (with
  `MALLOC=libc`, no TLS, RDMA or systemd), 132 go through the same checks
  with its flags (`-std=gnu11`), and so do all 48 files of its bundled
  hiredis, linenoise, Lua 5.1 (with cjson, cmsgpack, struct and bit),
  hdr_histogram and fpconv (the 13 that compute on long double,
  INCRBYFLOAT, string2ld, the module API, geo, HyperLogLog and timeouts,
  since milestone 15); the other 3 are excluded, each listed with its
  reason in `tests/realcode/valkey-exclusions.txt` and failing with exactly
  those errors: they include `crccombine.h`'s
  `vector_size` type (`rdma.c` and `tls.c`, which declare the module API
  with `__attribute__((common))`, and `setcpuaffinity.c`, whose glibc
  `CPU_ZERO` is `__builtin_memset`, go through since decision 26). Three
  symbols are defined only by GCC's build (`popcountAVX2`,
  `hllDenseCompressAVX2` and `hllMergeDenseAVX2`, which Valkey compiles
  for GCC 5 and later; `tests/realcode/valkey-ref-only.txt`).
  Linked from the `--emit=c` objects (and the excluded files' GCC
  objects), the four programs define the same symbols as GCC's build of
  the original, Valkey's unit tests pass (256 tests in 23 files, the same
  results as the reference), and a server listening only on a Unix domain
  socket (`port 0`) runs `tests/realcode/valkey-smoke.txt` through its
  valkey-cli (strings, lists, hashes, sets, sorted sets, streams,
  HyperLogLog, geo, Lua scripts and functions, transactions, DEBUG RELOAD,
  SAVE) with the same 334 lines of replies as the reference and no error
  reply; valkey-check-rdb accepts each build's RDB file, and
  valkey-benchmark runs. Valkey's 46 test modules (`tests/modules`, for
  the module API tests) go through the same checks, and each build's
  modules are linked from its own objects. Valkey's own Tcl test suite
  runs, with the `--emit=c` build's programs and test modules, every unit
  of its three runners but those excluded in `valkey.sh`, each with its
  reason: `test_helper.tcl`'s `all_tests` (the 134 files of `tests/unit`,
  `unit/type`, `unit/cluster` and `integration`) and its `--moduleapi`
  units (the 48 of `tests/unit/moduleapi`), in one run, and then the older
  runners of `tests/sentinel` (18 units) and `tests/cluster` (6 units).
  In the nightly job of run 51709769794, 4762 tests in 177 of
  `test_helper.tcl`'s 182 units pass (25 skipped), 220 in 17 of
  `tests/sentinel`'s 18 (`08-hostname-conf` left out, below) and 248 in
  all 6 of `tests/cluster`'s. The five excluded: `unit/networking`
  binds every interface, `unit/cluster/announce-client-ip` binds `::1` as
  well as 127.0.0.1, `unit/tls` needs TLS (not built), and
  `integration/cross-version-replication` and
  `unit/moduleapi/cross-version-cluster` need another server version; one
  test of `unit/introspection` that connects from a non-loopback address
  is skipped; and where `localhost` resolves to `::1` first (IPv6 on
  loopback, without a network namespace of the suite's own),
  `tests/sentinel`'s `08-hostname-conf`, whose sentinels would look for
  the servers at `::1`, is left out. `tests/rdma`, Valkey's one other suite, is not run: it needs
  a server built with RDMA (librdmacm and libibverbs) and a soft-RoCE
  device, which only root can make, on a network interface. Every server
  and client is on 127.0.0.1: the extracted copy's `minimal.conf`, the
  older runners' instance configurations (`instances.tcl`), the servers
  that tests start by hand and the Tcl listeners are bound to it, every
  line of the units and runners that could open a listener is checked
  against those reviewed in `tests/realcode/valkey-tcl-listeners.txt`,
  each run is checked to start only the units asked for, and
  `valkey-listen.py` stops and fails a run as soon as anything of it
  listens on another address; the suite runs in a network namespace where
  it can (with no IPv6 address on its loopback interface). A unit that fails is run again once, and, if it fails again,
  with the reference build too; only a failure on the second run counts
  (#584). The nightly workflow installs tcl; locally without `tclsh` the
  suite is skipped with a note. In a container with no network, the Tcl
  tests take about 15 minutes with 8 clients (8 for `test_helper.tcl`, 430
  s before the module API tests, 2.7 for `tests/sentinel` and 4.5 for
  `tests/cluster`, which run one unit at a time) and about 21.5 minutes
  with CI's 4, within the Tcl tests' 40-minute budget for first runs and
  re-runs; `valkey.sh` as a whole about 17 and 24 minutes (1301 s and
  1485 s in that nightly job). Valkey uses glibc's `<sys/socket.h>` with
  `_GNU_SOURCE`, whose socket address parameters are transparent unions
  (`docs/AST.md`, *Transparent unions*). `--emit=decls` now numbers
  composites by their first reference, the bodies included, rather than
  by the table, which the output reorders for anonymous members
  (`tests/emitc/progs/anon_member_order.c`).
  The musl and Valkey exclusions are for features PLAN.md rejects: `long
  double _Complex` values (*Non-goals*), constraints outside the
  documented inline assembly subset (*The elaborated AST*), GNU
  extensions in an ISO dialect, rejected as GCC's `-pedantic-errors`
  rejects them (*Dialects*, docs/DIALECTS.md), and `vector_size`
  (*Accepted language*). So are c-testsuite's 00144 (a conditional that
  discards a qualifier, a constraint violation and so an error,
  *Diagnostics*) and 00210 (`stdcall`, an ABI attribute, *Accepted
  language*).
  The `sqlite3.c` budget is met in the nightly job of run 51709769794
  (AMD EPYC 9V74): 1.76 s, 14.1 calibration units against 15.75 (2 s on
  the median CI runner, decision 92a), peak 396 MB against 1024; and with
  `--emit=json`, 2.16 s, 16.8 units against 23.6 (3 s), peak 508 MB.
  Testing 11's per-phase limits pass on every job of that run: the
  doubling limit on every shape, and the comparison with the model's own
  baseline on every entry it had (107 of the 121 entries on each model,
  106 on the EPYC 9V74); the 14 entries of the shapes added or resized since
  #605, and `knr-wide-definitions` on the 9V74, were compared with
  `default`, reported but not enforced. #623 recorded them from that run
  for the AMD EPYC 7763 and 9V74 and the Intel Xeon 6975P-C, so
  `tests/perf/baseline.json` has every entry for those three; the AMD
  EPYC 9V45, the Intel Xeon 6973P-C (#576's reshaped shapes and
  `knr-wide-definitions` from run 51537177482, #614), Platinum 8573C and
  8370C have all but those 14, compared with `default` until #618 records
  them (decision 97a). Four 6975P-C entries
  (`block-chains [json]`, `decls-block-chains` and `emit-c-block-chains`
  serialisation and `emit-c-typedef-pointers` checking, 1.26 to 1.39
  times their baselines in run 51316299393, baselines from one job of
  run 51273216484 with no serialiser or checker change since) were raised to
  the larger of two 6975P-C readings (decision 96a, #617). `strings`
  lexing, 1.44 to 2.03 times its baselines on every model after #602, is
  back below them since #604. Superlinear costs found on the way and
  fixed, output unchanged but where named:
  - Elaborating a few K&R definitions with very many parameters (#593,
    #598) grew by 2.5 to 2.8 per doubling past 204800 parameters in 8
    definitions. Its work was linear (user-space instructions 2.0 per
    doubling to 1638400), but each pass over all of a definition's
    parameters, and each table of their names (rehashed as it grew),
    misses in the caches at each parameter once a definition has tens
    of thousands. The elaborator now takes about half as many: the
    declared types and the reserved names by position, the tables made at
    their final sizes, and the passes over the parameters for variable
    outer bounds, typedef-written types, computed `goto`s and taken
    addresses only when there are some. New shape `knr-wide-definitions`
    (4 K&R definitions with n/4 `int` parameters, typed only,
    `--no-check`; COVERED elaborate): 498, 1116 and 2497 ms at 204800,
    409600 and 819200 on an AMD EPYC 9R14 host (713, 1860 and 4534
    before). It has a baseline of its own on all seven CI runner models
    (#605, #614, #623). The checker's work on such definitions
    still grows by 2.3 to 2.5 per doubling there, for the same reason
    (the tables of the function's objects, `insertFresh` and
    `buildVars`), which is why the shape does not check (#599).
  - Large functions of statement expressions (#370, #454; #606) were typed in
    time quadratic in their objects: an outermost aggregate initialiser
    held the function's objects and unique names while it was typed (the
    compiler moved its count of the objects after the list, `localCount`),
    the declarations an initialiser's tree or a dropped operand holds were
    collected into arrays as long as the function's objects and scopes
    (`TypedSource.Collected` now holds them from the least index seen),
    and a discarded operand that declares a static object held the
    state's written parts and source-only storage while it was typed
    (`keptCounts`). New shapes `function-array-inits` and
    `discarded-operands` (one function each, typed only, `--no-check`;
    COVERED elaborate): 68 to 680 ms at 4000 to 32000 and 100 to 941 ms
    at 8000 to 64000 on an AMD EPYC 9R14 host (2.6 to 3.5 per doubling
    before). Their baselines, and `constant-p-splits`', no longer opt-in
    (#397 was fixed by #411), are from CI on three models (#623; the
    others, #618).
  - `--emit=summary` printed each type in full, so a chain of
    `__typeof__` function-pointer declarations, each type twice the one
    before as a tree, had output exponential in its length (142 MB at 22
    links, #526); it now prints a type of more than 256 printed nodes by
    generated names (*Notes for consumers*, #610), and its summary takes 97,
    211 and 464 ms at 8000, 16000 and 32000 links on an AMD EPYC 9R14
    host (new shape `typeof-pointer-chain`, summary only, `--no-check`).
    `--emit=typed-coverage` on it is linear since #545. Its JSON encoding
    took time quadratic in its length (0.23, 0.95 and 4.1 s at 250, 500
    and 1000 links there, #611): the encoder's cache of types compared each
    link's type with the up to 8 before it, under one hash, each comparison
    walking down to the chain's start (#612); the pairs of function types found
    different are now remembered too, in a slot per node of the cached
    type (`TypeMemo.memoEq`), and it takes 18 ms at 1000 links, 74, 153
    and 329 ms at 4000, 8000 and 16000 (new shape `typeof-pointer-links`,
    JSON only), its output unchanged. Types of such a chain compared at
    many different offsets (the return types of `b_i` with those of `a_j`
    returning the last link, in #611's review) still take time quadratic
    in the chain, 8.5 times faster than before (0.43, 1.7 and 7.4 s at
    800, 1600 and 3200 links, against 3.5, 14.5 and 62 s): the cache's
    comparisons do not tell two chains apart by their depth (#613).
  - A static initialiser whose conditionals nest in each other's
    conditions through integers converted to pointers took time
    exponential in the depth before it failed (`((int *)(long)X ? 1 : 0)`
    from `X = 1`: 37 s at 16 levels, #607, #610), and as long before a success
    (`((int *)E ? (long)&g : 0)`): constant evaluation (`evalArith`)
    evaluated each condition, failed at the arm, and the sum of addresses
    (`addrSum`) evaluated it again, at every level. The value of each
    integer converted to a pointer is now memoised (`Elab.IntPtrMemo`,
    its keys found by address first), so both are linear in the depth:
    16 levels of the first take 0.5 ms to elaborate, and 500 levels of
    the second 8 ms (new shape `int-pointer-conditions`, 128 to 512
    initialisers 24 deep). A key with nodes other than these evaluators
    walk (a call in an unselected arm) is compared in full
    (`Elab.sameExprX`); its types were compared as trees, so a call whose
    callee is the last of a chain of `__typeof__` function pointers took
    time exponential in the chain (42 s at 22 links, four levels deep,
    #611). They are compared by address first, and then in time linear in
    their nodes in memory (`sameQualType`): 1 ms at 22 links, 68 ms at
    4000. Such keys are still compared in full at each lookup, so a chain
    of such conditionals takes time quadratic in its depth (7.6, 20 and
    73 ms at 100, 200 and 400 levels with a call `f()` in each arm,
    #613).
  - #526's generated names made `--emit=summary` slower on large types
    (perf-baselines run 51537177482, on cf35ea8b; #608, #615): it hashed every large
    type node by node (`TypeNames.query`, recording each node) and
    compared it with the types of its hash (`TypeNames.samePrint`), and
    printed its definition without typedef names. A prototype of 4000
    parameters of a typedef of a pointer type 4000 deep (`def-chain-params`)
    was walked, hashed and compared down each typedef's type, whose 3744
    levels were named: its summary took 2.9 to 4.7 times its baseline on
    every runner (176 ms at 128000 on an AMD EPYC 9R14 host, 44 before);
    such a prototype is now defined with its typedef names
    (`Elab.flatParts`, *Notes for consumers*): 42 ms. One of 256000 small
    callbacks (`callback-params`) was hashed node by node, 2.6 and 2.2
    times as long per doubling from 64000 to 256000 (2.3 s at 256000,
    0.42 before); a type whose components each have at most 256 nodes
    is classed by its text now (`Elab.partsSmall`): 0.45 s. The classes
    of hashed types are found by the hash itself, not by its hexadecimal
    text (the pointer chains of `composite-chains`, 15488 names: 34 ms at
    8000, 11.5 now, 1.2 before the names), and the summary's listing is
    built outside the state monad (`callback-globals`, 256000 objects:
    233 ms, 212 before the names and 245 with them; `block-statics`,
    32000 objects of block-scope typedefs, 63 ms, 58 before and 69 with
    them; what remains is `printedFuel`'s walk of each type before
    `showQualType` prints it, which looks each typedef name up a second
    time). The summary is otherwise unchanged. Four shapes are resized
    (decision 75): the checks of `callback-params` (2.83 and 2.58 per
    doubling from 64000 on an Intel Xeon 6975P-C runner) and
    `compound-scalar-inits` (2.68 and 2.53 from 16000 on an AMD EPYC
    9V74 runner) are steps of the caches, their instructions doubling
    exactly, before #608 as after; they now run from 128000 to 512000 and
    from 32000 to 256000. The summary of `callback-bounds` (2.64 from
    32000 to 64000 on an Intel Xeon 6973P-C runner, the nightly job) was
    hashed node by node too; its instructions double exactly now (185M
    and 374M at 32000 and 64000, 531M and 1068M before), its time in a
    step of the caches (2.84 per doubling to 64000 on the 9R14 host, 2.24
    past it), and it runs from 16000 to 128000. `int-pointer-conditions`,
    whose elaboration was under 40 ms at 128 on fast runners, runs from
    256 to 1024. Their baselines are from CI on three models (#623; the
    others, #618).
  - The summary after #615 was still slower than before #526's names on
    five shapes (perf-baselines run 51582980636, on 355f1c2f, #616):
    `typedef-pointers` 1.65 to 2.09 times its baseline, `array-typedefs`
    and `qualified-array-typedefs` 1.29 to 2.00, `function-typedefs` 1.28
    to 1.59 and `wide-prototypes` 1.27 to 1.34. Each type was walked
    twice, once to count the nodes it prints (`printedFuel`, which looked
    each typedef name of a pointer type up a second time) and once to
    print it; the file's typedefs were put in a map before the first type
    was printed; and the parts of a large type were walked once for its
    key and again for its text. A type is now printed by `showQualType`
    alone when it surely has at most `TypeNames.limit` nodes, found
    without walking below a typedef name, and looking up only those of
    pointer types among a function type's parameters and return type
    (`Elab.surelySmall`, `Elab.fuelL`: a count of 17 nodes of the tree
    walked the 32000 pointers to block-scope typedefs of
    `block-statics` below their names, 105 ms, 55 before the names and
    now), or when it is unqualified pointers to a typedef name of a
    pointer type (`Elab.namedTextUnder`), and named without being
    printed when it surely has more (as many above its typedef names:
    `Elab.surelyLarge`); otherwise in one walk that counts its nodes as
    it prints them (`Elab.showSmall`, a parameter printed by a typedef
    name without a pair returned). The text and the key
    of a large type's parts are made in one walk (`Elab.flatWalk`), and
    the map at the first large type. Those walks print what they may
    discard as little as the counts did: a part surely large is not
    walked (the 32000 function pointers of `typeof-pointer-chain` took
    1.6 s printing 257 nodes of each to discard them, 0.46 with the
    counts, 0.38 now), a run of bare pointers is prepended at once (4000
    objects of an unnamed chain of 512 pointers took 84 ms, 19 with the
    counts and now), a typedef name of an array type of 16 or more
    dimensions is counted before its qualifiers are collected from them
    (1000 functions of 300 parameters of a pointer to an array typedef
    of 3000 dimensions: 4.8 s, 0.13 with the counts and now), and a
    return type is counted before the parameters (1000 functions of a
    typedef of 300 parameters returning a chain of 512 pointers: 4.5 s,
    0.12). A line is made around its type as before the names, its
    beginning before the type is printed, the rest onto it after, and the
    whole appended to the output: one made after its type was printed
    took 14% more time for the 160000 pointer objects of
    `pointer-cond-inits` (148 ms, 130 before the names), one appended in
    parts 7% more for the 256000 function pointers of `callback-globals`,
    and one of a separate tail 7% more for the 128000 members of
    `shared-types`, in as many instructions (#622, which closes #616).
    The summary is unchanged. What
    remains is the cost of the names themselves: `composite-chains`
    names 15490 levels of its pointer chains (11 ms at 8000, 1.2 before
    the names, when its output was a thirtieth of the size).
  Follow-ups that do not block it (decision 97a): #553's remainder
  (elaborate-phase allocation), #599 (wide definitions in the checker and
  prototyped definitions), #613 (the type cache's and static-initialiser
  keys' leftovers), the cost of #526's names (#622) and #618's remaining
  per-model baselines. #620 is fixed: the interpreter's linker compares
  the units' types (`Link.crossCompat`, `Link.enumPairs`) and renumbers
  them (`Link.mapQT`, from each unit's declared types, `Remap.warm`)
  once per node of a function type, through memos keyed by the nodes'
  addresses, so the linked program shares its types' nodes as its units
  do (two units with a chain of 18 typedefs of function types took 1.5 s
  to link, and about 0.1 ms now; the `linked-chains` shape of
  `tests/perf/scaling.py`, 256000 deep, takes 3 s). #636 is fixed:
  the pairs of composites that each memoised pair of function types
  reaches are a tree whose subtrees are the memo's, shared (`Link.crossT`,
  which is `Link.crossC` with trees, `crossT_toSet`), and the check adds
  them to its worklist through a memo of the shared nodes added, by
  address, each once, following a left spine (a prototype of many
  parameters) as a list (`PairTree.addM`, whose specification is
  `PairTree.addTo`), where each level kept its own set, quadratic when
  each level adds a structure; and the memo of the pairs already settled
  no longer copies its set at each comparison (`crossCompatSettle`),
  quadratic in the structures of two units. The `linked-struct-chains`
  shape (a chain of function types each returning a structure of its own)
  links 32000 deep in 0.8 s and 380 MB, against 58 s and 25 GB before.
  #639 is fixed: the link's comparisons (`crossCM`, `enumPairsCM`)
  follow a pair of function types directly only when their components
  are flat and they have at most `Link.linkDirectParams` (16) parameters
  (`Link.linkDirect`, which checks the count first, of both types for
  `crossCM`); a wider flat prototype goes through their memos, so that
  one prototype that many members or parameters share is compared and
  visited once. The renumbering (`TypeRemap.ctM`) goes through its memo
  at every function type, so that the linked program shares each
  renumbered function type, where each use copied the flat ones (and
  `pruneLinkedCompatible`, whose memo is by address, then compared each
  copy again). The `linked-wide-members` shape (n members and a function
  of n parameters, all of one prototype of n structure-pointer
  parameters, and n members of a type without a prototype in one unit
  and that prototype in the other) links 4000 wide in 32 ms and 86 MB,
  against 15.8 s and 11.4 GB before. `tests/cli/run.sh` links a
  prototype of 120000 such parameters on a 1 MB stack
  (`LEAN_MAIN_USE_THREAD=0`), #636's stack overflow.
  #645 is fixed: each pair of units has, in each sense (identical or
  compatible), one cache for the link (`Link.CrossCache`), which every
  check of the pair (`Link.crossCompatC`) starts from and extends: the
  memo of the walks (`crossCM`), whose context no longer holds the pairs
  known (the worklist skips those, and fails on those known
  incompatible), the pairs found compatible and incompatible, and the
  shared nodes of trees all of whose pairs are known compatible
  (`CrossCache.visited`, extended by each check that succeeds), so that a
  wide prototype that many structures share is compared and visited once
  in the link, not once per check; a member that reaches a pair known
  incompatible fails the check at once. The caches are of one unit at a
  time (every check is of a composite of the unit being linked against an
  earlier unit's), dropped after it. The memo (`Link.CompatMemo`) is one
  map, from which a check's cache is erased before the check
  (`crossCompatMemo.run`; the compiler moved a `let` of the erasure past
  the check, which then copied the pairs known at each check), and each
  unit's set of its own names is built once (built in the renaming
  function, it was built again at each name, quadratic in the globals).
  The `linked-wide-structs` shape (n structures, each with a member of
  one prototype of n structure-pointer parameters, and an object of each)
  links 8000 in 0.24 s, against 8.4 s before.
- 8 (the C17 defect resolutions documented and tested, and the C23 subset
  apart from `#embed`, each feature tested in its dialect and rejected in
  earlier ones, `docs/DIALECTS.md`)
- 9 (threads and atomics: `_Thread_local`/`__thread`, `_Atomic` and
  `<stdatomic.h>`, and the atomic builtins, on every object: read-modify-
  writes of objects that are not lock-free (`_Atomic unsigned __int128`,
  packed members) are compare-exchange loops through the generic
  `libatomic` functions (which get run-time orders), memory orders and
  `weak` arguments with side effects are evaluated unsequenced with the
  other operands, and `_Atomic` of a structure or union that is still
  incomplete gets GCC's layout, per qualifier set, once the base is
  completed (docs/AST.md, *Atomic types*, *Atomic
  operations*); `_Atomic` of an incomplete enumeration, a constant order
  outside 0 to 5 on a fence, and `__real__`/`__imag__` of an atomic complex
  object stay rejected. The two-thread test programs, with their expected
  observations, are `tests/emitc/progs/threads_tls.c` and
  `threads_pthread.c`; thread-local objects across translation units are
  in `tests/integration/fixture-m9`)
- 10 (variably modified types: every variably modified type of PLAN.md,
  *Accepted language*, including block-scope `static` objects of any
  variably modified type, old-style definitions with variably modified
  parameters, type names with bounds in parameter declarators, and
  pointer updates of every form, atomic ones included, and casts to
  variably modified types in static initialisers; `va_arg` of a VLA
  type is an error, `expr.va-arg-type`, since GCC fails on it with an
  internal compiler error: `docs/AST.md`, *Variably modified types*)
- 11 (the built-in preprocessor, including `#embed`; it agrees with the
  external one on the whole corpus, the headers and the real code, and is
  the default)
- 12 (`Target.aarch64_linux`, with its cross-checks against
  `aarch64-linux-gnu-gcc` under `qemu-aarch64`: predefined macros, headers,
  layout, enums and static data, and the `--emit=c` round trip of the
  whole runnable corpus and the multi-file programs, with the layout and
  static data cross-checks on every program and output;
  `tests/aarch64/run.sh`)
- 13 (inline assembly; PLAN.md, *Statements: Inline assembly*, the
  documented subset): symbolic immediates, x86-64's punctuation operands,
  write-only `"=rm"` aggregates in memory, immediates among an output's
  places, clobbered inputs that are immediates and templates that are not
  UTF-8 are supported (`docs/AST.md`, *Inline assembly*). Left unsupported
  by the owner's decision are forms whose acceptance by GCC depends on
  its register allocation rather than on the program, so that no rule
  the frontend can state matches it; each is rejected with its
  `unsupported.*` diagnostic: clobbers that take every register an
  output allows when it allows memory too (`"=am"(x)` with `eax`
  clobbered: GCC 11 accepts it for a named global or static object, and
  rejects it for `ga[1]`, `s.b`, `*p` and locals, at `-O0` and `-O2`;
  `unsupported.asm-clobber-conflict`), the same for an input that is an
  lvalue (accepted or rejected depending on the optimisation level), and
  read-write `"+rm"` aggregates (`"+rm"(*p)` rejected through a pointer,
  accepted for a local object; `unsupported.asm-operand`), as are
  `"=rm"` aggregates of 1, 2, 4, 8 or 16 bytes (GCC may put them in a
  register, with a warning for 16). Also outside the faithful subset:
  x86-64's `%&` (accepted only with local-dynamic TLS references) and the
  address of a thread-local object as an `i` operand (accepted only without
  PIE and PIC). On AArch64 (GCC 15) the same rules hold for `"=rm"`
  aggregates, `"=ri"` and clobbered immediates
  (`tests/asm/aarch64-linux/forms.c`); GCC rejects addresses as `i`
  operands there, and an integer-valued pointer (`"i"((void *)8)`, which it
  accepts) stays `unsupported.asm-immediate`; `"=am"`-style output
  conflicts are rejected even for a global, and `"+rm"` aggregates are
  rejected at `-O0` and accepted at `-O2`. The test programs for the
  core's inline-asm slice are `tests/emitc/progs/asm_x86.c`,
  `tests/emitc/progs/asm_x86_forms.c`, `tests/asm/x86_64-linux/*.c` and
  `tests/integration/fixture-m13`.
- 14 (complex arithmetic: `float _Complex` and `double _Complex`, with
  GCC's results at run time and in constant folding, static initialisers
  included, where a part adding infinities of opposite signs folds as GCC
  folds it, `docs/AST.md`, *Static and thread storage*; atomic complex
  objects and complex compound assignment to atomic objects; see
  *Available*. `__real__`/`__imag__` and `++`/`--` of an atomic complex
  object stay rejected. Calls and returns of complex values through the
  core are under *Waiting on*)
- 15 (`long double`: the x87 80-bit extended format on `x86_64-linux`,
  IEEE binary128 on `aarch64-linux`, from `lean-hardware-float`'s models,
  and binary64 on `x86_64-linux-ldbl64`; literals checked against
  `strtold`, conversions (those with `__int128` exact, never through
  `double`), arithmetic, comparisons, constant folding and static
  initialisers, `WellTyped`, the checker and its proof, the interpreter,
  `--emit=c` and JSON, differentially tested against GCC on both targets
  (`tests/ldbl128/run.sh` under qemu; `tests/interp/progs/x87_*.c`,
  `tests/staticdata/long-double.c`, `tests/floatlit`); see *Available*,
  "`long double` values (milestone 15)". `--reject=long-double` keeps its
  whole contract (#79), and `long double _Complex` stays rejected)
- 16 (embedding C in Lean: pinned environments and their records,
  `include_c` and the freeze, typedef names as a stable field,
  declaration provenance with file hashes, and the optional elementwise
  builtins; see *Available*)
- 17 (source fidelity: tokens with spelling ranges and expansion chains
  from the built-in preprocessor, ranges in the preprocessed text and
  presumed lines from the external one, first and last tokens on every
  syntax tree node, and `paren` nodes; see *Notes for consumers*, the two
  milestone 17 entries. The reconstruction test (`--emit=reconstruct`)
  passes with both preprocessors, the source-text checks with the
  built-in one only, on the corpus (`tests/reconstruct/run.sh`, with the
  fixture `tests/reconstruct/fidelity.c`: pasted, stringised and
  `__LINE__` tokens, nodes of macro and file pieces and an `#include`
  inside an initialiser, which must give `fidelity.expected` with each
  preprocessor; and `tests/LeanCFrontendTests/Fidelity.lean`) and on every
  translation unit of the real code (`tests/realcode/run.sh`, `musl.sh`
  and `valkey.sh`, every c-testsuite program but 00144 and 00210
  included); every successful run must print one valid report, and each
  preprocessor must check and re-parse some nodes in each suite. The structural round trip passes, and so does
  the `sqlite3.c` budget. Of Testing 11's per-phase limits, the doubling
  limits are met and enforced (`tests/perf/scaling.py`, with the shapes
  `reconstruct-*`), and so is the comparison with a per-runner baseline:
  `tests/perf/baseline.json` has the `reconstruct-*` shapes, and the
  other shapes #242 listed, for each of the six CI processor models seen
  since milestone 18 (#575, from perf-baselines run 51273216484, and
  run 51198784589 for the EPYC 9V45); a model not yet seen is compared
  with `default`, reported but not enforced)
- 18 (staged elaboration; PLAN.md, *Staged elaboration*; see *Available*):
  typing (`typeSource` and its forms, and `--emit=typed-json`, whose JSON
  round-trips and validates against docs/typed-source.schema.json in every
  configuration of the staged oracle, both targets and the real code,
  `scripts/typed-roundtrip.sh`: 2729 programs on the host, 5061 in the
  aarch64 container and 1819 of the real code, 0 failures, and for each of
  the 242 kinds of the typed codec, `tests/json/typed_kinds.py`, #533,
  #534) keeps the constructs *Staged elaboration* names as written, with
  their spans, parentheses and typedef names, and more of the syntax tree
  too, among them the integer constant expressions (#487, #498), the
  unevaluated bounds, `__alignof__` operands and string initialisers
  (#503, #507), the rest of what typing folded or dropped (#508, #512),
  the parentheses of a builtin's designator, `typeof_unqual`'s operand and
  `[*]` (#514, #517), typedef names under `_Atomic`, mode bases and `(V)`
  (#518, #519), `assume`'s arguments (#520, #522), and each declaration's
  typedef names, positionally, and declarator parentheses (#524, #525),
  and the designators of initialisers and of `__builtin_offsetof` with
  their spans, a written empty `else`, and C23's `(void)` against `()`
  (#527, #528), and the variable length array declarators with their spans
  (`vlaDeclarator`) and the typedef name of a declaration that declares
  nothing (#530, #531). The coverage check, `--emit=typed-coverage`
  (docs/AST.md, *The coverage check*), finds nothing not kept, of what it
  checks, on the whole corpus, both targets, and the real code
  (`scripts/typed-coverage.sh`, each file with its own flags; declarators
  since #525, initialiser lists and statement kinds since #528, and since
  #531 each construct *Staged elaboration* names with its own span, each
  with a test that the check finds it missing, `namedSpansKept` and
  `namedSpansReview`: 1795803 constructs checked on the host, 3533344 in
  the aarch64 container, both targets together, and 8736051 on the real
  code, on a host with the recorded compiler; #531); what it leaves out,
  each with its reason there, is the arguments of attributes that are not
  expressions of the program or that typing ignores, builtin callee names,
  the standard attributes' token arguments, and the spans of statements
  that have no expression, which the tree's statements do not have
  (follow-ups: those spans and asm template details; smaller residual
  cases are #513; the check does not resolve scopes for the kind of a VLA
  bound, #532). The pure `TypedSource.lower` makes and names the
  temporaries (#404) and reports no source diagnostic (a `LowerError` is
  the internal diagnostic `internal.lower`); `TypedSource.Program` and
  `lower` are public API, with a theorem for every elaboration entry point
  that its program is `lower` of its typing's tree, with typing's
  diagnostics for the entry points that return them (`elaborateOpts`
  returns the program only, docs/INTERFACE.md, so `elaborateOpts_lower`
  states the program; PLAN.md, decision 91) (`elaborate_lower` and the
  rest, `LeanCFrontend/Elaborate.lean`, `Frontend.lean`, and for
  `include_c` and `inline_c` `Pinned.checked_lower` and
  `Pinned.runInline_checkRun_lower`). The AST JSON, diagnostics and exit
  status match the pre-split elaborator's (`tests/staged/run.sh`: 0
  different on the corpus's 4219 entries, the 3788 for aarch64-linux and
  the 1858 of the real code), each file in every configuration (dialect
  and flags) a suite or Lean test elaborates it in, `tests/profile/fail`
  under each `--reject=CLASS` included (#488, #490; #491, #500; #501,
  #515), the embed fixture in its manifest's environment and c-testsuite's
  excluded files too (#502, #504), but for decision 56's change and
  decision 77d's renaming of the generated names (#405, #484, checked by
  `tests/staged/bijection.py`, which compares the type rows the documents
  reach, not unreferenced ones, a follow-up). Every other re-recording is
  for a change of output made since the split, not by it (the position
  format of #402, the `--reject=atomics` change of #330 and the others),
  named in its note in the oracle files
  (`tests/ldbl64/progs/math_builtins.c`, whose input #287 rewrote, has its
  reason in that commit, not a note; a follow-up), which is not a
  difference, for the AST and the diagnostics alike (decision 90,
  PLAN.md); the entries for files, flags or classes newer than the split
  (such as `tests/staticdata/fcommon.c` and its `-fcommon`) have no output
  before the split to compare with, and were checked against their suites'
  expectations instead. `tests/aarch64/guest_preload.c`, the preload
  library of the qemu runs, which `tests/cpp/agree.sh` elaborates, is in
  the oracle too, its output byte-identical to the elaborator's before the
  split on both targets (#533, #534).

## Available

- `lean-cfront --print-cpp-command FILE` and `--print-cpp-env`: the exact
  external preprocessor command line and environment
  (`docs/PREPROCESSING.md`). First on `main` in the milestone-1 merge.
- `lean-cfront --emit=parse FILE` and `--emit=parse-roundtrip FILE`: the
  lexer and parser for C11/C17, the C23 subset and the GNU extensions, with
  source positions, the concrete syntax tree printer and the parser-level
  round trip (milestone 2, apart from its integration gate). These emits
  check syntax only: rules applied during elaboration, such as the
  rejection of inline `asm` statements before milestone 13, are not.
- Milestone 3: the elaborator for types, declarations, scopes, linkage,
  inline semantics, enums, integer constant expressions and layout.
  `lean-cfront --emit=summary FILE` lists the declarations and
  `--emit=layout FILE` the composite layouts and enum types. The type and
  program AST (`LeanCFrontend.Ast`) is documented in `docs/AST.md`, and its
  JSON encoding is stable at version 1 (*Notes for consumers*);
  expressions and statements arrived in milestones 4 and 5.
- Milestones 4 and 5 (in part) and 8: function bodies. Expressions with
  explicit conversions and sequencing, constant evaluation, statements,
  both initialiser forms, K&R parameters, compound literals, statement
  expressions and builtins; static data (`--emit=data`, cross-checked
  against GCC); the C17 defect resolutions and the C23 subset, including
  `constexpr` (`docs/DIALECTS.md`). `--time-phases` and the scaling tests
  (`tests/perf`). zlib, Lua, SQLite and c-testsuite elaborate, and pass
  their own tests through the `--emit=c` round trip (`tests/realcode`).
  So do musl and Valkey, but for their excluded files, each listed with
  its reason, whose GCC objects are linked in: Valkey's tests pass (but
  for the Tcl units `valkey.sh` excludes, each with its reason), and
  musl's libc-test agrees test by test with GCC's build of all of musl,
  6 of its 338 tests failing in both (milestone 7). The `WellTyped` judgement
  (`LeanCFrontend/Check/WellTyped.lean`), the checker and its soundness proof
  (`LeanCFrontend/Check/Soundness.lean`); `lean-cfront` runs the checker on
  every output unless `--no-check`. `--emit=c` (milestone 5) and its round
  trip (`tests/emitc/run.sh`): the corpus runs identically after the round
  trip; the output elaborates again to the same declarations, tables,
  static data and function bodies, under the normalisation of
  `docs/AST.md` (`--emit=decls`, which lists the bodies with their locals,
  initialisation steps and casts normalised); the layout (with bit probes)
  and static data cross-checks pass on the corpus and on the output; the
  output is a fixed point after one iteration, and the same with either
  preprocessor; all of it also for `aarch64-linux` under `qemu-aarch64`
  (`tests/aarch64/run.sh`). Cross-translation-unit tests
  (`tests/emitc/multi`, 31 multi-file programs: shared declarations,
  tentative definitions, `extern` objects of incomplete type, C99 and GNU
  inline semantics, static locals, enums and typedefs, function pointers,
  thread-local objects (also in two threads), weak symbols and aliases,
  forward-declared and untagged types, and more): each file is checked as above, and the originals linked, the
  outputs linked, and the interpreter on the linked units (`lean-cfront
  --run FILES`, `docs/INTERP.md`) behave the same. Floating constants are `FloatBits` (`BitVec 32`/`BitVec 64` bit
  patterns); literals are converted by `lean-hardware-float`'s literal
  conversion, with the float literal theorems (`LeanCFrontend/Float/Literal.lean`:
  `convertLit_eq`, `convertLit_overflow`, `convertLit_finite`,
  `convertLit_zero`), and static initialisers fold floating arithmetic
  through its C view.
- `lean-cfront --run FILE...`: the interpreter (`LeanCFrontend.Interp`,
  milestone 6), with UB detection, the exploration of unspecified orders,
  a libc model, the linking of several translation units
  (`LeanCFrontend/Link.lean`), the constant-folding property test
  (`--emit=constfold-check`) and the constant-folding theorem
  (`LeanCFrontend/Interp/ConstFoldProof.lean`, `constFold`); documented in
  `docs/INTERP.md`. The proof
  that merging zero runs preserves the bytes and size of a flattened
  initialiser (`LeanCFrontend/Interp/FlatInit.lean`). Differential tests on
  hand-written programs (`tests/interp`, with the `--emit=c` round trip)
  and on Csmith and YARPGen programs (`tests/generators/interp.sh`). Floating
  point goes through `lean-hardware-float`'s C view, x86-64's or AArch64's
  (`LeanCFrontend/Float/CView.lean`; `docs/INTERP.md`, *Floating point*).
- `docs/INTERFACE.md`: who supplies what across the frontend/core
  interface, and the two-translation-unit fixture.
- Milestone 12 (in part): the second target, `--target=aarch64-linux`
  (`Target.aarch64_linux`: AAPCS64, LP64, glibc; plain `char` and
  `wchar_t` unsigned, `long double` binary128, the 32-byte AAPCS64
  `va_list` structure, AAPCS64 bit-field alignment rules), preprocessed
  with a cross compiler (`--cc=aarch64-linux-gnu-gcc`). Its predefined
  macros, headers, layouts, enums and static data are cross-checked
  against `aarch64-linux-gnu-gcc` 15 (`tests/aarch64/run.sh`, in the nightly workflow),
  which also runs the preprocessor agreement test for it: the built-in
  preprocessor (the default for both targets) takes the cross compiler's
  search list and agrees with it, and runs the `--emit=c` round trip of
  the corpus and the cross-translation-unit programs under
  `qemu-aarch64` (PLAN.md, Testing 13).
- `lean-cfront --emit=json FILE`: the elaborated AST as versioned JSON
  (`"format":"cfrontend/ast","version":1`, milestone 7), with interned
  types and a files table; documented in `docs/AST.md` with the schema
  `docs/ast.schema.json`. `--decode-json FILE` (or `-` for standard input)
  reads it back with a strict decoder, checks the round trip and runs the
  checker. The Lean API is `LeanCFrontend.Ast.JsonCodec` (`encodeChecked`,
  `decode`). A program nested deeper than the decoder's limit (10000) is
  refused when encoding (`unsupported.json-depth`).
- `lean-cfront --diagnostics=json`: diagnostics as JSON lines
  (`"format":"cfrontend/diagnostic","version":1`), documented in
  `docs/INTERFACE.md` with the schema `docs/diagnostics.schema.json`.

- Milestone 11: the built-in preprocessor (`--cpp=internal`, now the
  default; `--cpp=external` runs the host's `cc -E` as before). Translation
  phases 1 to 4 in Lean (`LeanCFrontend/Preprocess/Internal*`), with exact
  columns and macro-expansion chains carried through parsing and
  elaboration into diagnostics (as notes, also in `--diagnostics=json`),
  and the token-level interface `InternalCpp.preprocessTokens`.
  `tests/cpp/agree.sh` compares the two preprocessors
  (`docs/PREPROCESSING.md`, *The agreement test*).

- Milestone 14: complex arithmetic. `float _Complex` and
  `double _Complex` (and `long double _Complex` declarations), GNU
  imaginary constants, `__real__`, `__imag__` and `__builtin_complex`,
  conversions, the mixed real/complex operations, GCC's multiplication and
  division (infinities and NaNs as GCC 13 and 15 compute them at `-O0`, on
  x86-64 and, with fused multiply-adds for `double _Complex` division,
  AArch64), equality, constant folding and static initialisers, in the
  AST, `WellTyped`, the checker and its proof, the interpreter, `--emit=c`
  and JSON; `<complex.h>` elaborates (with C11's `CMPLX`), and the own
  `<tgmath.h>` has its complex half. `__STDC_NO_COMPLEX__` is no longer
  defined. Atomic complex objects and complex compound assignment to atomic
  objects are supported (*Notes for consumers*), and every static complex
  product and quotient, with infinite or NaN parts or by zero, folds as
  GCC folds it (`docs/AST.md`, *Static and thread storage*). Still to
  come: calls and returns of complex values through the core (see
  *Waiting on*).

- Milestone 10: variably modified types. Variable length arrays,
  pointers to them, VLA typedefs and parameters (`[*]` in prototypes),
  runtime `sizeof`, and freeing on every exit from their scope, through
  every layer: the AST (`docs/AST.md`, *Variably modified types*), the
  `WellTyped` judgement, checker and soundness proof (the scopes of
  variably modified declarations, jumps into them rejected, frees on every
  jump and at the end of each body, canonical runtime size expressions),
  the interpreter (with UB detection for non-positive and too large sizes
  and for use after the end of an array's lifetime), `--emit=c` and its
  round trip, the JSON encoding (version 1, extended) and `--emit=summary`
  (variably modified parameters and VLAs per function).
  `__STDC_NO_VLA__` is no longer defined.
- Milestone 13 (apart from the differential tests through the core): GNU
  `asm` statements. Basic and extended `asm` and file-scope `asm`
  (`Program.fileAsms`) become `Stmt.asm` nodes, with outputs (`=`/`+`,
  early clobber), inputs, named operands, clobbers and the `volatile`
  flag, and constraints parsed into a structured form (`LeanCFrontend/Asm.lean`:
  register classes `r q a b c d S D x`, `m`, `i`, `n`, matching `0`–`9`,
  `&`) and checked per target (`Target.asm`: x86-64 has all the classes,
  AArch64 `r` and `x`; the clobber names of each). Constraints outside the
  subset, `asm goto` and the other restrictions are diagnosed
  (`docs/AST.md`, *Inline assembly*). `WellTyped` (`AsmOK`), the checker
  and its soundness proof cover them; the interpreter reports
  `unsupported asm` when it executes one; `--emit=c`, `--emit=summary` and
  JSON print them. Tests: `tests/elab` (ok and fail fixtures),
  `tests/emitc/progs/asm_x86.c` (the full `--emit=c` round trip),
  `tests/asm/run.sh` (programs that execute their asm, original against
  round trip, for x86-64 on the host and for AArch64 under qemu from
  `tests/aarch64/run.sh`, and target-specific diagnostics), and
  `tests/LeanCFrontendTests/Asm.lean`.
  Also supported since: symbolic immediates on x86-64 (`"i"(&g)`,
  `"i"("str" + 1)`, `"i"((long)&g)`), x86-64's punctuation operands
  (`%*`, `%+`, `%;`, `%~`, `%^`, `%!`), write-only `"=rm"` aggregates of
  sizes other than 1, 2, 4, 8 and 16 bytes (in memory), immediates among an
  output's places (dropped), an input with an immediate place whose
  registers are all clobbered when it is an integer constant (that
  immediate), and templates whose bytes are not UTF-8 (`AsmInfo.bytes`);
  tests `tests/asm/x86_64-linux/forms.c`, `tests/emitc/progs/asm_x86_forms.c`,
  `tests/elab/ok/asm-forms.c`. Not supported, with explicit diagnostics:
  the forms listed under milestone 13 in *Milestones complete* and `asm goto`. `--emit=c` keeps
  file-scope `asm` where GCC outputs it among the function definitions
  and the objects (`docs/AST.md`, *`--emit=c`*; test
  `tests/emitc/progs/asm_file_order.c`), so an `asm` that measures the
  object before it in its section round-trips. A `register` object as a
  memory operand is rejected by the elaborator only (the AST does not
  record `register`).
- GCC local explicit register variables (`register long r10
  __asm__("r10") = x;`, GCC manual, *Local Register Variables*), as musl's
  `arch/x86_64/syscall_arch.h` and `arch/aarch64/syscall_arch.h` use them
  for system calls: `LocalVar.asmRegister` records the register (by its
  canonical name), the object is otherwise an ordinary automatic object
  (in the interpreter too), and as an operand of an extended `asm` whose
  constraint allows the register it is in that register (`docs/AST.md`,
  *Explicit register variables*). The register names are checked against
  the target's (`asm.register-name`), and GCC's other rejections among the
  operands are diagnosed (`asm.register-clobber`, `asm.register-conflict`);
  `WellTyped` (`FunctionBodyWT.regVars`, and `AsmOK` through
  `AsmTarget.pinProblem`), the checker and its soundness proof cover them;
  `--emit=c` prints them back (`register long r10 __asm__("r10");`),
  `--emit=summary` lists them, and JSON encodes them. Not supported, with
  explicit diagnostics: global register variables
  (`unsupported.global-register`), `asm` labels on other block-scope
  objects and on K&R parameter declarations (`unsupported.asm-label`), and
  the registers, types, qualifiers (`volatile`, `const`) and operand uses
  outside the subset, many of which GCC accepts (`unsupported.asm-register`,
  `unsupported.asm-register-operand`; an operand that is an expression of a
  register variable, such as `(long)r10`, is among them). Tests:
  `tests/elab/ok/asm-register-vars.c`, `tests/elab/fail/asm-register-*.c`,
  `tests/emitc/progs/asm_regvars_x86.c` (raw system calls, `pread64` and
  `mmap` among them so that the results depend on `r10`, `r8` and `r9`,
  original against round trip), `tests/emitc/progs/regvars_plain_x86.c`
  (register variables without `asm`, which the interpreter runs),
  `tests/asm/aarch64-linux/regvars.c` (the same under qemu),
  `tests/asm/*/fail/regvar-*.c`, `tests/json/regvars.c` (the checker's
  rules, one corrupted encoding each) and `tests/LeanCFrontendTests/Asm.lean`.

- The Lean API (#38): `LeanCFrontend.elaborate env source`, a pure function
  from a source text and an explicit environment (`LeanCFrontend.Env`: target,
  dialect, profile, `-D`/`-U`, `-include`, search list, header files,
  `__DATE__`/`__TIME__`) to a checked `Ast.Program` with its warnings, or
  the diagnostics; `elaborateIO`, which reads missing headers from the
  disk on demand and returns the environment with them, so that
  `elaborate` reproduces the result; `Env.probe` (and
  `ExternalCpp.CheckedEnv.toEnv`), the environment `lean-cfront` uses; the
  constructors `Env.x86_64LinuxGlibc` and `Env.aarch64LinuxGlibc`, which
  probe nothing; `elaborateOpts opts source`, the `Options`-based form
  (built-in preprocessor only; `cpp.external-unavailable` for
  `cpp := .external`); and the environment's JSON form (`Env.toJson`,
  `Env.ofJson`, `"format":"cfrontend/env","version":1`), which refuses to
  write a target that is not built in. Documented in
  `docs/INTERFACE.md`, *The Lean API*; tests in
  `tests/LeanCFrontendTests/Api.lean`.
- Elaboration profiles (#40): `lean-cfront --reject=CLASS,...` and
  `Options.profile`/`Env.profile` reject statement expressions,
  unstructured `switch` labels, variably modified types, atomics,
  thread-local storage, complex types, `__int128`, `long double` (#79),
  `_BitInt` and `__builtin_memcpy` with a non-constant size, each with a
  `profile.CLASS` error, and set `__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__`,
  `__STDC_NO_COMPLEX__` (with `__GCC_IEC_559_COMPLEX` 0) and (by its absence) `__SIZEOF_INT128__` for both
  preprocessors. Documented in `docs/INTERFACE.md`, *Elaboration
  profiles*; tests in `tests/profile/run.sh` and
  `tests/LeanCFrontendTests/Api.lean`.
- Profile classes for GNU extensions (#102), all in `--reject=all`:
  `asm-label` (assembler names on the program's declarations; not those of
  system headers, so glibc's `__REDIRECT` declarations stay),
  `register-variable` (explicit register variables, local and global),
  `nonscalar-cast` (casts to a structure or union type: the cast of one to
  its own type, and the cast to a union, which is never supported) and
  `bit-field-type` (GCC's types of bit-field widths as `sizeof`,
  `_Alignof`, `typeof`, `__auto_type` and `_Generic` see them, so also the
  declarations and casts of such a type through `typeof`; reading and
  computing with a bit-field's value stay accepted), each with a
  `profile.CLASS` error. The dialect option #102 also suggests, giving
  bit-field values their declared type, is not provided. Documented in
  `docs/INTERFACE.md`, *Elaboration profiles*; tests in
  `tests/profile/fail/{asm-label,register-variable,nonscalar-cast,bit-field-type}*.c`,
  `tests/profile/ok`, and `tests/LeanCFrontendTests/Api.lean`. The profile
  suite checks every header of the header smoke test under `--reject=all`
  on `x86_64-linux`, `x86_64-linux-ldbl64` and `aarch64-linux`.
- Profile classes `mode`, `machine-constraint` and `libc-builtin` (#114),
  in `--reject=all`: `mode` attributes that change the type they apply to
  (outside system headers: glibc's `register_t` stays), the
  machine-specific `asm` constraint letters (x86-64's `a`, `b`, `c`, `d`,
  `S`, `D`, `q`, `x` and `N`; AArch64's `x` and `N`), and GCC's libc
  string and memory builtins (#106), which become unknown builtins
  (`__has_builtin` 0, with `__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__` defined).
  An `asm` operand also keeps its constraint as written when the
  elaborator changed it (`AsmOutput.written`, `AsmInput.written`: x86-64's
  `N` resolved, an output's immediate dropped). Documented in
  `docs/INTERFACE.md`, *Elaboration profiles*, and `docs/AST.md`, *Inline
  assembly*; tests in `tests/profile/fail/{mode,machine-constraint,libc-builtin}*.c`,
  `tests/profile/ok/{mode-asm-builtins,mode-system}.c`,
  `tests/LeanCFrontendTests/Api.lean` and `tests/LeanCFrontendTests/Json.lean`.
- Each declaration's alignment specifiers and their spelling (#111):
  `DeclLoc.alignas` (`_Alignas`, C23 `alignas`) and `DeclLoc.gnuAligned`
  (GCC's `aligned`), per declaration of an object (and `gnuAligned` of a
  function), apart from the effective `GlobalVar.align` and the merged
  `explicitAlign`. Documented in `docs/AST.md`, *Objects*; tests in
  `tests/LeanCFrontendTests/Json.lean` and `tests/json/align.c`. Members
  (`Ast.Member`) do not record theirs yet.
- Access to the floating-point environment (ledger 26; #49): `#pragma
  STDC FENV_ACCESS ON`, `OFF` and `DEFAULT` at file scope and at the start
  of a compound statement or statement expression, with their scopes (C11
  7.6.1); elsewhere `pragma.fenv-access-placement`, and an on-off switch
  other than those `pragma.stdc-malformed`. The floating-point operations
  in the scope of `ON` carry the AST's `fenvAccess` flag and are never
  folded; static initialisers and integer constant expressions are still
  evaluated rounding to nearest. `--emit=c` writes the pragmas again from
  the flags, compiles each definition with flagged operations with
  `#pragma GCC optimize ("O0", "rounding-math")`, reads constant
  operands (constant expressions included) from `static const volatile`
  objects and stores operations whose values are discarded or may be
  folded away to `volatile` objects, so that GCC (which ignores the
  pragma) computes what the program does. The interpreter models the
  dynamic rounding mode and the five exception flags for `float`,
  `double` and `long double` (binary128 and x87), conversions from
  `__int128` included (`fesetround`, `fegetround`, `feclearexcept`, `feraiseexcept`,
  `fetestexcept`), and complex `*` and `/` as GCC's run-time library
  computes them in the mode; it explores the places of flagged operations
  among sibling calls, reports a floating-point operation without the
  flag run in another mode as `ub fenv-access-off`, and reports as
  unsupported what it does not model (`fenv-flags`: a flag that depends on
  operations outside the scope; `fenv-printf`). Atomic floating compound assignments and the conversions of
  K&R `float` parameters carry the flag too (on the atomic operation and
  on the parameter). Not supported in the scope: C23's `FENV_ROUND
  FE_TONEAREST` (`unsupported.pragma`); `FENV_ROUND` with another direction than
  `FE_TONEAREST` or `FE_DYNAMIC` stays `unsupported.pragma` everywhere.
  `docs/AST.md`, *The floating-point environment*; `docs/INTERP.md`, *The
  floating-point environment*. Tests in `tests/elab/fail/pragma-fenv-*.c`,
  `pragma-stdc-malformed.c` and `pragma-fenv-access-round.c`,
  `tests/elab/ok/pragma-fenv-access.c`, `tests/LeanCFrontendTests/Bodies.lean`
  (which operations get the flag), `tests/interp/progs/fenv_*.c` and
  `tests/ldbl128/progs/fenv.c` (against GCC `-frounding-math` builds, on
  x86-64 and AArch64), `tests/interp/ub`
  and `unsupported/fenv_*.c`, and `tests/cli/run.sh` (both preprocessors,
  and the `--emit=c` output at `-O2`).
- `long double` in every type position under a profile (#79):
  `--reject=long-double` (also in `--reject=all`) rejects `long double`
  written anywhere in the program, also where it is not a value
  (declarations, casts, `sizeof`/`_Alignof` operands, compound literals,
  `_Generic` associations, so also folded constants such as `char
  a[sizeof(long double)];`, case labels and static initialisers), on
  every target including `x86_64-linux-ldbl64`, with `profile.long-double`;
  declarations in system headers are not rejected, the values they give
  are. The other option of #79, a target with a binary64 `long double`,
  is `x86_64-linux-ldbl64` (#48). Documented in `docs/INTERFACE.md`,
  *Elaboration profiles*; tests in `tests/profile/fail/long-double*.c`
  (also on `x86_64-linux-ldbl64`) and `tests/LeanCFrontendTests/Api.lean`.
- No Annex F claim under a profile (#50): `--reject=annex-f`
  (`ProfileFeature.annexF`, also in `--reject=all`) rejects no construct;
  it leaves `__STDC_IEC_559__` undefined and sets `__GCC_IEC_559` and
  `__GCC_IEC_559_COMPLEX` to 0, for both preprocessors, so that glibc's
  `stdc-predef.h` claims neither Annex F nor Annex G either (in C23, nor
  `__STDC_IEC_60559_BFP__` or `__STDC_IEC_60559_COMPLEX__`). Without it the
  GCC-compatible macros are kept. Documented in `docs/INTERFACE.md`,
  *Elaboration profiles*, and `docs/PREPROCESSING.md`, *Library
  conformance*; tests in `tests/profile/run.sh` and
  `tests/LeanCFrontendTests/Api.lean`.
- Stopgap profile class for #347, `--reject=nested-tag-body`
  (`ProfileFeature.nestedTagBody`), also in `--reject=all`. It rejects,
  as `profile.nested-tag-body`, a tag body that the elaborator still
  declares out of source order: in the arguments of the atomic builtins
  and in `__builtin_va_start`'s operands after the first. The positions
  that #344, #353 and #347 made correct are not rejected (since #347: the
  bounds of adjacent array dimensions, `aligned` arguments and the
  specifiers after them, and the initialisers of arrays of unknown size).
  `--reject=array-self-init` (`ProfileFeature.arraySelfInit`) is kept as
  a class that parses but rejects nothing, as #347 typed the initialisers
  it rejected correctly. Without the profile nothing changes. Documented
  in `docs/INTERFACE.md`, *Elaboration profiles*; tests in
  `tests/profile/fail/nested-tag-body-*.c` and
  `tests/profile/ok/nested-tag-body.c`.
- `__builtin_alloca`, `__builtin_alloca_with_align` and
  `__builtin_alloca_with_align_and_max` (#365), and in the GNU dialects
  the calls of `alloca` that GCC 14 compiles as the builtin (glibc's
  `<alloca.h>` maps `alloca` to `__builtin_alloca`): the node
  `Builtin.alloca align max`, with storage that lives until the function
  returns, in the checker (`BuiltinOK`), the interpreter (`Frame.allocas`,
  freed at the return), `--emit=c` (which prints `__builtin_alloca`) and
  the JSON encoding; `--reject=alloca` (`ProfileFeature.alloca`, also in
  `--reject=all`) rejects them, with `__has_builtin` 0 for the three
  builtins. Documented in `docs/AST.md`, *Builtins*, `docs/INTERP.md`,
  *Memory model*, and `docs/INTERFACE.md`, *Elaboration profiles*; tests in
  `tests/interp/progs/alloca*.c`, `tests/interp/ub/alloca_*.c`,
  `tests/elab/ok/alloca*.c`, `tests/elab/fail/alloca-*.c`,
  `tests/profile/fail/alloca*.c` and `tests/profile/ok/alloca.c`.
- GNU `__alignof__` of an expression as GCC 14 folds it (#356): the
  alignment of the object or member it designates, also through the
  indirections GCC folds (`*&x`, `(&x)[0]`, `*(&x + 1 - 1)`, `*&s.m`),
  with the object's redeclarations, assembler names, system-header and
  block-scope declarations as for `x` itself; an indirection that does
  not fold gives the larger of its type's alignment and that of the
  pointer its operand converts points to (`*(char *)p` is 8 for `long
  *p`, `*(char *)(a + 1)` is 1 for an array `a`); GCC's
  function alignment, 4 on AArch64, for function types and designators;
  and of an rvalue, the alignment of an aligned type GCC gives it (`(0,
  t)`, `-t`, `t = 1`, `t++` are 16 for `L16 t` of an aligned typedef
  `L16`). Where GCC's folding depends on what the AST does not record (the
  typedef names of a cast to the object's own type, `*(long *)&x`) or the
  frontend does not follow (offsets that are not constants, pointers
  whose target GCC's rule does not settle; whether GCC gives an
  arithmetic or conditional expression an operand's aligned type, or a
  call the aligned result type of a function compatible with its own),
  and the readings differ, the query is rejected, `unsupported.alignof-expr` (class `alignof-expr`,
  also in `--reject=all`, `profile.alignof-expr`). Documented in
  `docs/AST.md`, *Operators* (`alignofType`), and `docs/INTERFACE.md`,
  *Elaboration profiles*; tests in `tests/elab/ok/alignof-object.c`,
  `tests/elab/fail/alignof-expr-*.c`, `tests/interp/progs/alignof_object.c`
  and `tests/profile/fail/alignof-expr.c`.
- GNU compatibility (#45):
  - `aligned` on a typedef of any complete type, and at a pointer
    declarator, as in GCC: the type keeps its size and gets the alignment
    (`Quals.align`; `docs/AST.md`, *Types*: aligned types), which objects,
    members, bit-fields, parameters, compound literals and arrays of an
    aligned array type take; an array of an element whose alignment
    exceeds or does not divide its size is an error
    (`decl.array-alignment`). Which `aligned` counts, and redefinitions,
    follow GCC 11 (`docs/AST.md`, *Types*); compatibility, in the
    elaborator, the checker (`Compatible`, `compatB`) and the
    interpreter, ignores the alignment at every level. Not supported:
    lowering an alignment below the type's own (`unsupported.attribute`). Tests in
    `tests/elab/ok/typedef-aligned.c` and `typedef-aligned-review.c`, `tests/elab/fail/array-aligned-*.c`
    and `attr-aligned-*.c`, `tests/layout/aligned_scalar_typedef.c` and
    `tests/emitc/progs/typedef_aligned_scalar.c`.
  - Under `-fpermissive`, a character array initialised from a string
    literal longer than the array (its terminating null aside) is a warning
    and the string is truncated, as GCC does by default
    (`init.string-too-long`; otherwise an error, as before; PLAN.md,
    *Diagnostics*).
  - Under `-fpermissive`, K&R implicit `int` (`decl.implicit-int`) is a
    warning, as in GCC 13 and earlier (GCC 14 made it an error unless
    `-fpermissive`).
  - Under `-fpermissive` (#78), an integer from a pointer without a cast
    (`conv.pointer-to-int`: initialisation, assignment, argument and
    return, as in `int t[2] = {NULL, NULL};` with `NULL` as `((void *)0)`)
    is a warning, as in GCC 13 and earlier and in GCC 14 and later with
    `-fpermissive`; the AST has the explicit `pointerToInt` conversion,
    which `--emit=c` prints as a cast, so its output compiles without
    `-fpermissive`. A static initialiser that converts an integer-valued
    pointer constant to a narrower integer (`(int)(void *)0`, explicitly
    or so) is that integer constant, as GCC accepts. An escape sequence out
    of range for its code unit (`const.escape-out-of-range`: `'\x1234'`,
    `'\777'`, `u'\x12345'`, in character constants and string literals
    of every prefix) is a warning, and the unit keeps its low bits, as GCC
    does (a plain or `u8` constant's byte is then read as its `char` or
    `unsigned char`), also in `asm` strings. In `#if` the built-in
    preprocessor gives the warning `cpp.if-escape`, with the same
    truncation, in every mode, as GCC's preprocessor warns: with
    `--cpp=external` a GCC host gives its warning (`cpp.warning`) and the
    same value, but a Clang host rejects the escape (`cpp.error`), even
    with `-fpermissive`. Both are errors otherwise, as before (PLAN.md,
    *Diagnostics*). A pointer converted to a wider integer (`__int128`) is
    sign-extended, as GCC does on both targets, at run time and in static
    initialisers, and `&*q` in a static initialiser is `q` (C11
    6.5.3.2p3), also for an integer-valued `q` (`&*(int *)0`). Tests in `tests/elab/warn/*-permissive.c`,
    `cpp-if-escape.c`, `tests/elab/fail/pointer-to-int-*.c` and
    `asm-escape-out-of-range.c`, `tests/interp/progs/pointer_to_int128.c`
    and `tests/cli/run.sh` (`permissive2`: `--run` with both preprocessors,
    the external one GCC, and the `--emit=c` round trip against GCC).
  - Under `-fpermissive` (#91), an integer `+=` a pointer (`long x; int *p;
    x += p;`) is the `conv.pointer-to-int` warning too, as in GCC 13 and
    earlier and in GCC 14 and later with `-fpermissive`, and is computed as
    GCC does: `p + x`, the pointer arithmetic with `x` scaled by the
    element size, converted to `x`'s type by `pointerToInt` (`toBool` for
    `_Bool`), in one read-modify-write of `x`, the new expression node
    `intPtrAddAssign lhs ptr elemSize fromCompute` (`docs/AST.md`): the left
    operand is evaluated once, unsequenced with the right one, as for
    `compoundAssign`, in the checker (`IntPtrAddAssignOK`), the interpreter
    and the normal form. On a lock-free atomic integer it is an `atomicRMW`
    with the new operation `intPtrAdd elemSize fromCompute` (GCC emits a
    compare-exchange loop); on one that is not lock-free, the
    compare-exchange loop through `libatomic` of the milestone-9
    follow-ups (`intPtrAddAssign` on the temporary). `--emit=c` prints `x += p` and disables GCC's
    `-Wint-conversion` for the file (`#pragma GCC diagnostic`), so its
    output compiles without `-fpermissive`; re-elaborating it needs
    `-fpermissive`. A pointer to a variable length array is not supported
    (`unsupported.int-plus-vla-pointer`). Without the flag it is an error
    (`conv.pointer-to-int`, it was `expr.type`); `x -= p` stays an error
    (`expr.type`) with it too, as in GCC. Tests in
    `tests/elab/warn/compound-pointer-to-*-permissive.c`,
    `tests/elab/fail/compound-*.c`, `tests/json/permissive/int_ptr_add.c`
    and `tests/cli/run.sh` (`permissive2`: single evaluation, packed and
    bit-field members, atomics, both evaluation orders and the
    unsequenced access, against GCC and through `--emit=c`).
  - The C99 dialects `-std=c99` and `-std=gnu99` (also `c9x`,
    `iso9899:1999`, `iso9899:199x`, `gnu9x`): `__STDC_VERSION__` is
    `199901L`; the C11 keywords are accepted as GCC accepts them in C99, in
    `gnu99` and, in `c99`, under `__extension__` or in system headers
    (otherwise `dialect.c11-keyword`), and so are anonymous members and
    typedef redefinitions (`dialect.c11-anonymous-member`,
    `dialect.c11-typedef-redefinition`); in `c99` the `u`, `U` and `u8`
    prefixes are not string or character prefixes and `__STDC_UTF_16__`
    and `__STDC_UTF_32__` are not predefined (`docs/DIALECTS.md`; a Clang
    host preprocesses `gnu99` as `gnu11`, so both preprocessors read
    `u"x"` alike). The
    `--emit=c` output for `c99` puts `__extension__` on the C11 forms.

- The 64-bit `long double` target (#48): `lean-cfront -mlong-double-64`
  (or `--target=x86_64-linux-ldbl64`; `Target.x86_64_linux_ldbl64` in the
  library) is x86-64 Linux with GCC's `-mlong-double-64`: `long double` is
  binary64 (8 bytes, aligned to 8), its values are accepted (constants
  with `L`, arithmetic, conversions, objects, calls, `va_arg`,
  `__builtin_infl`, `__builtin_huge_vall`, `__builtin_nanl`) and
  interpreted, the predefined macros and `<float.h>` match
  `gcc -mlong-double-64`, and `--emit=c` output says it needs
  `-mlong-double-64` and refuses to compile without it (a
  `_Static_assert`). x86-64 only (GCC has no such AArch64 option).
  Documented in `docs/AST.md`, *Targets*, and `docs/INTERFACE.md`; tests
  in `tests/ldbl64/run.sh`.
- `long double` values (milestone 15): supported on every target. On
  `aarch64-linux`, where `long double` is IEEE binary128, and on
  `x86_64-linux`, where it is the x87 80-bit extended format: literals
  (rounded directly to the format, and checked against `strtold`), the
  usual arithmetic conversions, conversions to and from every arithmetic
  type (those with `__int128` and `unsigned __int128` exact, never through
  `double`), arithmetic and comparisons (the AST's kind `longDouble`),
  constant folding and static initialisers (`float128` and `float80`
  items), `__builtin_infl`, `__builtin_huge_vall`, `__builtin_nanl`, calls,
  `va_arg`, the `<math.h>` classification and comparison macros, the
  interpreter (with `printf`'s `L` conversions, `%La` in glibc's x87 form
  on `x86_64-linux`), `#pragma STDC FENV_ACCESS ON` (the dynamic rounding
  mode and the five flags), `--emit=c` and JSON; `WellTyped`, the checker
  and its proof cover them. Every binary128 operation is
  `lean-hardware-float`'s generic IEEE reference operation
  (`IEEEFloat.Ref`) at the policy of GCC's binary128 arithmetic
  (`FloatBits.softFloat128Policy`); every x87 operation is
  `lean-hardware-float`'s x87 model (`X86Float.X87`, its milestones
  20a to 20c: `fadd`/`fsub`/`fmul`/`fdiv`, `fsqrt`, `fucomi`, `fld`/`fst`
  and `fild`/`fistp` at precision control 64, with the C view
  `X86Float.C.LongDouble`), behind `LeanCFrontend/Float/X87.lean`; the
  unsupported encodings (pseudo-NaNs, pseudo-infinities, unnormals) are
  operands the x87 treats as invalid, and the interpreter counts them as
  signalling NaNs. `LeanCFrontend/Float/FreeX87.lean` covers x87 `+ - * /`
  (`arith80_forced`), and, for the model's functions, which no C operation
  reaches (`__builtin_sqrt` is `double`'s, and `fma` is used only by complex
  arithmetic), `sqrt` and `fma` (`sqrt80_forced`, `fma80_forced`); the x87
  `FENV_ACCESS` `sqrt` is model-only too. Not covered: x87 conversions
  (`convertSelf_forced` claims only that the result is the operand).
  `CView.toInt?_eq_spec` states the conversion to an integer is the
  library's specification on every format (`X86Float.X87.toInt?` for
  x87), and `LeanCFrontend/Float/X87.lean` that each `FENV_ACCESS` operation at
  round to nearest is the default one (`x87BinWith_add` …,
  `x87SqrtWith_nearest` and the others, and `x87ToBinary128With_nearest`
  for the conversion to binary128, which no target reaches, #132). Tests in `tests/ldbl128/run.sh`,
  against `aarch64-linux-gnu-gcc` under qemu (`scripts/test.sh` runs it),
  and for x87 in the interpreter suite (`tests/interp/progs/x87_*.c`:
  arithmetic, conversions, comparisons, `printf`'s `%La`/`%Lg`, denormals
  and pseudo-denormals, NaN payloads, `FENV_ACCESS` modes, `sizeof` and
  `_Alignof`), the static data suite (`tests/staticdata/long-double.c`),
  the layout cross-checks and the literal suite (`tests/floatlit`, long
  double literals against `strtold`); `--reject=long-double` still
  rejects them. `long double _Complex` values stay rejected on every
  target (PLAN.md, milestone 15).
- Free floating results (#51): `--run` reports on a second line,
  `floating: forced` or `floating: free FILE:LINE:COL`, whether a run
  executed a floating operation whose result C does not determine (an
  operation that is not exact with a NaN result or a signalling-NaN
  operand; the exact ones, `-x`, `fabs`, `copysign`, `conj` and a
  same-format conversion, are never free, #127),
  counting typed static initialisers; `Interp.Result.freeFloat` holds the
  first such location. `LeanCFrontend/Float/Free.lean` proves that a result
  not reported free is the only one the C view permits, for `+ - * /`,
  `sqrt`, `-x` and `fabs` of `float` and `double` and the conversions
  between them (not complex `*` and `/`), on both targets, and
  `LeanCFrontend/Float/FreeX87.lean` the same for x87 `long double` `+ - * /`
  (up to the value: an encoding of the same value is permitted too; also
  for the model's `sqrt` and `fma`, which no C operation reaches), and
  `Interp.noteFloat_ok` that recording leaves the report `forced` only
  for such results. Documented in
  `docs/INTERP.md`, *Free floating results*; tests in
  `tests/interp/floating`.
- The host's floating-point environment (#128): the binary32 and binary64
  arithmetic is `lean-hardware-float`'s integer implementation, never the
  host FPU, so results do not depend on the host's rounding mode or
  flush-to-zero controls (`LeanCFrontend/Float/Host.lean`). Documented in
  `docs/INTERP.md`, *The host's floating-point environment*; tested by
  `tests/interp/host-fenv.sh` under an `LD_PRELOAD` that sets each other
  mode, flush to zero and denormals-are-zero.
- `const.overflow` (a constant expression whose folding overflowed,
  C17 6.6p4) is reported even where the constant comes from a system
  header; other warnings in system headers are still not reported
  (lean-c-frontend#20).

- Milestone 16: embedding C in Lean (`docs/INTERFACE.md`,
  *Embedding C in Lean*). Pinned environments (#191,
  `LeanCFrontend/Pinned.lean`): manifests with named include roots bound per
  build (toolchain, package, machine, and the frontend's virtual root),
  logical paths in locations, `__FILE__`, `__BASE_FILE__` and canonical
  names, the refusal of absolute names and of paths that leave every
  root, the record of every lookup (misses included), read (SHA-256 of
  the raw bytes, a pure Lean implementation, `LeanCFrontend/Util/Sha256.lean`)
  and canonical identity, and of every effective query with its
  parameters and answer, the expected record and its replay;
  `elaborateBytes` and `elaborateBytesIO`. The library `LeanCFrontendEmbed`
  (#192): `include_c "f.c" using "M.json"`, the freeze of `Elaborated`
  (each distinct type once, as a `let`), `lake exe lean-cfront-embed update` (the only writer of
  expected records) and `check` (the replay that the lakefile pattern
  makes part of Lake's up-to-date decision), tested in a consumer package
  in two checkouts (`tests/embed/run.sh`: byte-identical literals, drift
  reports on fresh and incremental builds, cache restore refused after a
  drift, as a dependency, outside Lake, at two thread counts; a
  dependency's machine root bound by the root package's roots file, #252). Typedef
  names as a stable AST field (#193). Declaration provenance with header
  hashes (#194; docs/AST.md, *Declaration provenance*): every declaration
  of an object or function records whether its identifier's expansion site
  is in system-header context (from the built-in preprocessor's include
  context, or from the external one's line markers) and the SHA-256 of the
  physical file read there, kept exactly by the JSON encoding and the
  frozen literal (`tests/LeanCFrontendTests/Provenance.lean`, the pinned
  and embedding tests). Clang's elementwise builtins (#195;
  docs/AST.md, *Builtins*): with `--elementwise-builtins`
  (`Env.elementwiseBuiltins`, in the environment's JSON, and the manifest
  member `"elementwiseBuiltins":true`, so in the record's manifest digest),
  `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}` on `float`
  and `double` elaborate, `__has_builtin` is 1 for them in both
  preprocessors (0 without the option), and `lean.h` of the pinned
  toolchain takes them; the interpreter computes them with
  `lean-hardware-float`'s IEEE 754-2019 operations and their exceptions;
  `--emit=c` prints each as a call of an always-inlined helper it defines
  (`extern inline` with `gnu_inline`, so no symbol, and callable from
  inline definitions with external linkage; in the scope of `FENV_ACCESS
  ON` for nodes with the flag, whose exceptions the output keeps, also for
  discarded results at `-O2`), and the normalisation of the round trip
  equates the two, flags included. `tests/elementwise/run.sh` checks signed
  zeros, subnormals, infinities, quiet and signalling NaNs and the
  exceptions against IEEE, the interpreter with both preprocessors, the
  GCC-compiled round trip, the fixed point and the normal form, and the
  bundled Clang (clang 23, the reference for the original source) where it
  agrees with IEEE; where it does not (it raises invalid for quiet NaN
  operands, returns signalling NaNs unquietened and removes discarded
  calls under `FENV_ACCESS ON`), its output is recorded
  (`flags.clang`; docs/INTERP.md, *Clang's elementwise builtins*). With
  it every exit criterion of the milestone is met.

## Waiting on

No milestone of this repository waits for another repository
(PLAN.md, *Integration with the compiler core*).

For information, what `lean-verified-c-compiler` will run under its own
milestones, from the test programs and expected observations supplied
here:

- the integration fixtures (`tests/integration`, `docs/INTERFACE.md`,
  *Integration fixture*), through the core's skeleton (its milestone 1;
  kim-em/lean-verified-c-compiler#4);
- the inline-assembly programs `tests/emitc/progs/asm_x86.c` and
  `tests/asm/x86_64-linux/*.c`, through its inline-asm slice
  (kim-em/lean-verified-c-compiler#23);
- the calls and returns of complex values (`tests/interp/progs/complex_*.c`),
  through its complex slice, with the profile entry for complex `*` and `/`
  (`docs/INTERP.md`, *Complex multiplication and division*) to be added to
  its `docs/PROFILE.md` (issue #11);
- the two-thread programs `tests/emitc/progs/threads_tls.c` and
  `threads_pthread.c`, once its TLS and atomic code paths exist (its
  milestone 9).

`lean-hardware-float`'s literal conversion and C view, requested in
kim-em/lean-hardware-float#3, are adopted (a pinned Lake dependency,
requirement `hardwarefloat`).

## Notes for consumers

- **The probe's runner** (docs/PREPROCESSING.md, *The probed environment*).
  `ExternalCpp.probe` and `ExternalCpp.probeChecked` take an optional
  `ExternalCpp.ProbeRunner`, the function that runs each host-compiler
  process of the probe: given the command, its arguments with the target's
  `Target.ccFlags` first and the standard input, it gives the exit code
  with the captured standard output and standard error, or an error. The
  default, `ProbeRunner.default`, is `runCapture`, so callers that pass
  none see no change. A caller can give one that replays the outputs of an
  earlier probe, sparing its host-compiler runs (nine at first, and more
  for Clang in `gnu99` and for a dialect flag the host refuses); the
  replayed outputs must be what `runCapture` would give now, for the same
  command as found from the working directory and `PATH`, environment and
  installation and include directories. The probe still reads `CPATH` and
  `C_INCLUDE_PATH` and writes the frontend's headers, `probeChecked` checks
  a successful probe for the target on the environment parsed from the
  answers (`cpp.target`), so
  `CheckedEnv` still comes only from a check (its constructor stays
  private), and `ExternalCpp.run` runs the host compiler itself. Tests in
  `tests/LeanCFrontendTests/Api.lean` (*api: probe runner*), among them
  a probe of a command that does not exist, answered by replay.
- **A bind mount of the header cache before it in the search list**
  (docs/PREPROCESSING.md, *The frontend's headers*): the external preprocessor passes the mount to
  the host compiler, whose own rules for a directory named twice decide
  where it finds the bundled headers; the text said it finds them through
  the mount.
- **Compound literals in parameters' size expressions outside a
  function** (#510; docs/AST.md, *Printing C*). A compound literal in a
  parameter declarator at file scope (`void h(int n, int a[(int){n}]);`,
  `int g(int n, int (*a)[(int){n}]) { ... }`) is accepted, as GCC 14
  accepts it with `-pedantic-errors`: before, it was typed as a
  file-scope literal, whose initialiser must be constant
  (`init.not-constant`). It is now an automatic object: of a prototype
  that is not a definition's, whose sizes are not evaluated, nothing; of
  a definition, one of the function's `locals`, declared at the start of
  its body (in the body's block list) when its entry evaluates it, as
  the hidden bounds of type names there are, and set on entry (6.9.1p10;
  GCC 14 makes it on entry too, black-box tests). In the typed source
  tree, its `compoundLit` has no `decl` (a `declare` statement declares
  it). `--emit=c` prints a compound literal in a parameter's size
  expression that a declarator prints, or in an outermost bound the body
  sets, as a compound literal, as written: before, a K&R definition's
  output (`int f(n, a) int n; int (*a)[(int){n}]; {...}`) used
  `__compound_literal_0` in its declarator before the body declared it,
  which GCC rejects, and that of an outermost bound (`int a[(int){n}]`)
  did not elaborate again (`internal.check`: its entry set the bound
  with an object it did not make). Such a literal no longer keeps an
  outermost bound or a `typeof` operand out of its declarator, so that the
  output keeps the order of the entry's evaluations. A GNU range
  designator with a value that is not constant in such a literal outside
  a function is `unsupported.init-range` (GCC 14 evaluates the value
  once, into an object the function would hold). Two shapes of literal
  cannot be printed in a declarator (docs/AST.md, *Printing C*: a split
  read of a literal with a volatile part, an evaluated `typeof` in its
  type name), whose output does not compile. Programs without such
  literals are unchanged.
- **Typed source tree: an atomic compound assignment's lowering names
  its operands** (#660; the typed-JSON format changes in place, decision
  36; the AST and its JSON do not; docs/AST.md, *The typed source tree*).
  For lvcc and lean-c-ffi-proofs, and anyone else who reads
  `--emit=typed-json`: in the `value` of an `atomicCompound` (its atomic
  operation, which holds the assignment's operands as written again), an
  expression that is the assignment's `lhs` or `rhs` is no longer
  written out in full but as `{"kind":"compoundOperand","operand":"lhs"}`
  (or `"rhs"`), an object with only those two members (no `type`, `cat`,
  `loc` or `span`). Read it as that `atomicCompound`'s `lhs` or `rhs`: the
  innermost `atomicCompound` whose `value` it is in (a nested one's
  `value` names its own operands; its `lhs` and `rhs` may name the outer
  one's). The decoder gives it that operand, the same value in memory, as
  typing shares it, and refuses one anywhere else (outside a `value`, in
  a statement or an initialiser inside one, or `rhs` for `++` and `--`,
  which have none), and so does the schema, whose expressions of a
  lowering are the new definitions `exprL` and `exprLR` (with `atomicL`,
  `atomicLR`, `stmtExprValueL` and `stmtExprValueLR`). It appears only there: a reader that resolves it
  where it reads an expression of an `atomicCompound`'s `value` sees the
  trees it saw before. The operands written in full there doubled the
  document at each nested assignment: `a += (a += (... 1))` 18 deep was
  227 MB, and its round trip took 12 s (15 kB and 0.05 s now).
- **WellTyped loosening: compatible definitions of separate units**
  (#580, decision 95a; the AST and its JSON gain a field, `WellTyped`
  accepts more linked programs; docs/AST.md, *The composite table*). A
  linked program's complete composite entry may list other complete
  entries (`Composite.linkedCompatible`, JSON `"linkedCompatible":[N...]`,
  absent when empty, set by linking only) of definitions of other units
  compatible with its own as C11 6.2.7p1 makes them, though not the same
  type: members of compatible types that differ (an array of unknown and
  one of constant length, a function type without and with a prototype
  whose parameters the default argument promotions leave unchanged, an
  enumerated type and its compatible integer type), a union's members in
  another order, and composites reached through such members or through a
  tag one unit leaves incomplete. `Program.linkedTagCompat`, and so
  `Compatible.linkedTag` and `Compatible.atomicLinkedTag`, now also hold of
  such a pair, and of nothing else: two entries that list a third need not
  be compatible (compatibility across units is not transitive). The
  decoder refuses the list on an incomplete entry, and an entry it names
  that does not list the entry in turn or is not compatible with it in
  that sense (same kind, tag, size, alignment and corresponding members'
  names, offsets, widths and qualifiers, and member types compatible with
  the table's related composites). Tables of one translation unit, and
  linked programs without such definitions, are unchanged; linking no
  longer shares one entry between a definition and another unit's that
  is compatible but not the same (such as a structure pointing to a tag
  incomplete in one of the units), which are two entries listing each
  other. With it, calls and accesses between such units are no longer
  reported as `ub incompatible-call` or `ub effective-type`, and the
  linked program passes the checker (`--erase-enums`). Linking also makes
  one entry of two enumerations whose enumerators differ only in their
  order. The typed source tree's decoder (`--emit=typed-json`'s format)
  now refuses `linkedCompatible` and `linkedForward` lists, which only
  linking sets.
- **`--emit=summary` prints large types by generated names** (#526;
  docs/AST.md, *Generated type names*). A type the summary would print
  with more than 256 type nodes (a typedef name counting as one) is
  printed as `__lcf_tK`, defined by a line `type __lcf_tK: ...` after the
  listing, in which its parts of more than 256 nodes are named in turn;
  the definitions print no typedef names, but for a type of the listing
  whose parts each print with at most 256 nodes, one of them by a typedef
  name (each a file-scope typedef of its type, none beginning with
  `__lcf_t`), which is defined as the listing would print it, with its
  typedef names. Summaries whose types print with at most 256 nodes are
  unchanged.
- **Typed source tree: a prototype's parameters listed once, not at each
  bound** (#546; the typed-JSON format changes, the AST and its JSON do
  not; docs/AST.md, *The typed source tree*). The written part
  `prototypeBound` no longer has `params`: it has `scope`, a span, and
  `count`, and the parameters in scope there are the first `count` of
  those of the new written part `prototypeParams` of the same
  `writtenParts` whose `span` is `scope` (`span`, `params`, each with
  `name` and `type`, and `outer`, `null` or `{scope, count}`, the
  prototype around it and how many of its parameters are in scope),
  followed by those its `outer` gives, as `params` listed them before
  (innermost prototype first). Typing keeps one `prototypeParams` for each
  prototype a kept bound is in or is inside of, and the decoder refuses
  a `scope` or `outer` that no such part of the same `writtenParts` has
  (with that many parameters at least), an `outer` whose span does not
  strictly enclose the part's own, and two different such parts of one
  span. A definition with n
  callback parameters such as `void (*p)(int[n])` kept Θ(n²) parameter
  entries, and took 585 ms to elaborate at 4000 (37 ms now).
- **Internal-linkage redeclarations with different aligned types, and
  attributes on labels** (#550, leftovers of #548; values and acceptance
  change; docs/AST.md, *Objects*, *Attributes*). Found by black-box tests
  of GCC 14 (x86-64) and GCC 15 (AArch64):
  - A reference to an object or function with internal linkage whose
    declarations differ in the alignments of aligned types
    (`Quals.align`) now has the latest declaration's at every depth (with
    its typedef names), as GCC keeps the latest type there: after `static
    L *p; static long *p;` (`L` an aligned typedef of `long`) a reference
    to `p` has the type `long *` (it was `L *`'s alignment), and
    `__alignof__ (*p)`, `__alignof__ (p[0])` for arrays, `__alignof__
    ((0, v))` and `__alignof__ (*f ())` follow (they gave the first
    declaration's value, silently); also through `extern` and a
    block-scope `extern`, in its block. External linkage keeps the first
    declaration's, as before, and so does an old-style function
    definition (without a prototype). Two pointer types that differ
    merge, whatever the linkage, to a pointer type without an alignment,
    as in GCC (`static long *p; static P p;` and `P e; long *e;`, with an
    aligned pointer typedef `P`, give `__alignof__ ((0, p))` 8; it was
    32), also for a call's result (`P f (void); long *f (void);`). Below
    the top, a typedef name whose alignment the merge dropped is dropped
    too. The entity's own `type` is unchanged (the first declaration's
    alignments), compatible with every reference's.
  - On a label, `aligned`, `warn_if_not_aligned`, `section`, `mode`,
    `strict_flex_array`, `vector_size` and `designated_init` are now
    rejected, as by GCC (`attr.label-attribute`, a new identifier;
    `attr.section-not-allowed`; `attr.mode-type`): `l:
    __attribute__((aligned(8)));` is "alignment may not be specified for
    'l'". An `aligned` whose argument is in error gives that error alone,
    as in GCC; `aligned (0)` there, and `mode` of an argument that is not
    an identifier, are ignored with a warning (`attr.ignored`), as by GCC.
  - A compound literal (or string literal) at file scope in the argument
    of an ignored GNU attribute before the tag of a specifier without a
    body (`struct __attribute__((aligned (sizeof ((int){1})))) T *p;`) no
    longer makes an unused object of the program: it is in the typed
    source tree's `sourceOnly` storage, as GCC makes no object. (In a
    function, what such an argument declares stays the program's: `({
    extern long x; 1; })` there declares `x`.)

- **Ignored GNU attributes' arguments, `()` with attributes alone, and the
  alignment of a call's result** (#548, leftovers of #541-#544; values
  and acceptance change; the syntax tree's `Params.empty` gains the
  attributes; docs/AST.md, *Attributes*, *Operators* (`alignofType`), the
  `transparent_union` list). Found by black-box tests of GCC 14 (x86-64)
  and GCC 15 (AArch64):
  - `int (__attribute__((aligned(32))) *f(void)); int *f(void) { ... }`
    (and the same with an aligned typedef, `I32 *f(void); int *f(void) {
    ... }`) was an internal error (`internal.check`): a `return` now
    converts its value to the function's result type composed with its
    other declarations', which the checker reads, a pointer to an `int`
    aligned to 32, as GCC keeps the first declaration's.
  - `__alignof__ (f ())` of a function named in the call, whose
    declarations write their function declarators, is now the alignment
    GCC gives (it was refused, `unsupported.alignof-expr`): with external
    linkage the first declaration's of the chain the visible one composes
    with (`int (__attribute__((aligned(32))) f(void));` gives 32, `L f
    (void); long f (void);` the alignment of `L`, the other order `long`'s),
    with internal linkage the latest declaration's (`static L f (void);
    static long f (void);` gives `long`'s). Still refused: a function
    declared through a typedef name of function type, and a call through
    a pointer.
  - GNU attributes alone in a parameter list are `()`, ignored (`int f
    (__attribute__((unused)));` is `int f ()`, it was rejected as an
    implicit `int` parameter; `int (__attribute__((aligned(32))))` in a
    type name is the function type `int ()`, it was `int`).
  - Every GNU attribute before the tag of a specifier without a body is
    ignored, silently, as GCC ignores it there, even when the definition
    follows: `struct __attribute__((fallthrough(k))) T *p;`, `hot (1)`,
    `aligned (3)`, `mode (DI)`, `transparent_union`, `vector_size` there
    were rejected, `hot`, `may_alias`, unknown ones warned about.
  - The arguments of every GNU attribute GCC knows where it ignores it (on
    a statement or a label, before such a tag, alone in a parameter list)
    are now typed, as GCC types them, but for the identifier first
    argument of `access`, `cleanup`, `format` and `mode`:
    `__attribute__((hot(missing)));` and `__attribute__((unused(missing)));`
    on a null statement, accepted before, are errors (`expr.undeclared`),
    as `[[gnu::aligned(missing)]] x = 1;` and `l:
    __attribute__((aligned(missing)));` are. Each is kept in the typed
    source tree as a `writtenParts` entry of the existing kind `attrExpr`,
    with the attribute's name; `--emit=typed-coverage` checks those GCC
    types on every target; lowering drops them, so the AST is unchanged
    (but for a compound literal at file scope in one before such a tag,
    typed in place there, as `aligned`'s was, so that what the arguments
    declare stays in scope: an unused object of the program, until #550).

- **GNU `__alignof__` through a compound assignment or a compound literal
  with side effects, `aligned` at the start of a parenthesised
  declarator, and the arguments of GNU `fallthrough`** (#541, #542, #543,
  #544, from lvcc's reviews; values and acceptance change, no format
  change; docs/AST.md, *Operators* (`alignofType`), *Attributes*, *The
  typed source tree*, *The coverage check*). Found by black-box tests of
  GCC 14, 13, 11 and 15 (which agree), at `-O0` and `-O2`:
  - `__alignof__ (*(char *)(p += (i = 0)))` for `long *p` was 8; GCC
    gives 1, as for every compound assignment of a pointer whose offset
    has side effects (an assignment, an increment, a call not of a
    `const` function, a volatile read, a compound literal, ...), also under
    conversions, an addition, a comma and a subscript whose address is
    taken (#541). `__alignof__ (*(char *)((int){0}, p))` was 8; GCC gives
    1: a compound literal, and `sizeof` of a variable length array, have
    side effects for GCC's folding wherever they are evaluated, at file
    scope too, also in an offset's conditional (`p + ((int){0} ? 0 : 0)`;
    #542). The address of a subscript of a conditional with an arm that is
    a comma expression with side effects or such a compound assignment
    (`*(char *)&(c ? (i++, p) : q)[0]`, 1 in GCC, was 8) is now refused
    (`unsupported.alignof-expr`), but where the condition is an integer
    constant expression (`0 ? (i++, p) : q` is `q`, 8). An offset whose
    only side effects are a compound literal or `sizeof` of a variable
    length array is not moved out, but for `(int){0} & 0`, a comma and a
    conditional (`p + sizeof (vla)` stays 8, `p + ((int){0} & 0)` is 1);
    some other `&` of them are refused.
  - `aligned` at the start of a parenthesised declarator (#543) no longer
    aligns a function (`void (__attribute__((aligned(32))) g)(void);`:
    `__alignof__ (g)` is 1, was 32; with an `aligned (4)` elsewhere 4), and
    before a pointer, array or function declarator it now aligns the type
    the declarator derives from, as GCC does, rather than the declared
    entity (`int (__attribute__((aligned(32))) *p)`: `__alignof__ (p)` is
    8, was 32, and `*p` has an aligned `int` type, `Quals.align` 32, so the
    AST's type of `p` changes; `int (__attribute__((aligned(32))) a[2])` is
    now rejected, `decl.array-alignment`, as GCC rejects it). The
    declaration attributes there before a pointer declarator (`section`,
    `weak`, `alias`, `visibility`, `used`, the inline ones, `tls_model`,
    `common`) are now ignored with a warning, as GCC ignores them (they
    were applied to the declared object). Newly refused
    (`unsupported.attribute`): such an `aligned` on `void` or another
    incomplete type, on a variably modified type, or lowering an
    alignment; newly accepted: a typedef of a function type with one at
    the start of the parentheses (`typedef void (__attribute__((aligned(32)))
    F)(void);`, refused before).
  - The arguments of GNU `fallthrough` (`__attribute__((fallthrough
    (e)))`) are now typed as GCC 14 types them, not evaluated: an
    undeclared name (`fallthrough (missing)`), an implicit declaration of
    a function, the address of a `register` object or of an undefined
    label are errors (they were accepted with the `attr.ignored` warning,
    which stays). Each is kept in the typed source tree as a
    `writtenParts` entry of the existing kind `attrExpr` with `attribute`
    `"fallthrough"`, and `--emit=typed-coverage` checks it; lowering
    drops it, so the AST is unchanged. The arguments of the `assume` and
    `fallthrough` attributes of a statement (of one attribute of a
    declaration) are now typed in one scope: `fallthrough (sizeof (enum {
    K = 1 }), K)` is accepted, as in GCC (it was an error). The `assume` cases of #544
    (`assume (missing)`, also after a statement expression's value under
    `sizeof`, `assume ((void)0)`, `assume` of a structure object) were
    fixed by #522 and are now tests.
  Not changed (found while probing, left as they were): `__attribute__
  ((hot (missing)));` and other known GNU attributes with an undeclared
  argument on a null statement are accepted (GCC rejects them), and
  `int (__attribute__((aligned(32))))`, a function type for GCC, is taken
  as `int`.
- **The typed JSON reads back the empty braces of a compound literal
  taken as its object's initialiser, `T t = (T){};`, and every typed
  tree the corpus, both targets and the real code give round-trips and
  validates** (#533, milestone 18; in place in typed source tree version
  1, from the commit that makes it; docs/AST.md, *The typed source tree*).
  An initialiser `compound`'s `init` is a `list` or, for `(T){}` and
  `(int){}` (C23 6.7.10's empty braces, at file or block scope, nested in
  a list or a designated item), `empty`: typing gave `empty` before, which
  the decoder and docs/typed-source.schema.json refused
  (`internal.typed-json-roundtrip`), so a consumer that reads only `list`
  there must read `empty` too. `scripts/typed-roundtrip.sh` runs
  `--emit=typed-json-roundtrip` and the schema on every configuration of
  the staged oracle (`tests/staged/run.sh --list`), on both targets, and
  with `--realcode` on the real code (refusing the oracle's recording
  modes; a real-code check the oracle skips fails);
  `tests/json/typed_kinds.py` (in tests/json/run.sh) makes every kind of
  the encoder, read from `TypedSource/Json.lean` and the AST encoding
  functions it calls (builtins, types, arithmetic kinds, `asm` places,
  ...), from a small generated input, but for the eight typing does not
  make (`Init.steps`, its three steps and their paths' two, `vlaAlloc`:
  only what typing reads back from the AST has them; the `embedder`
  builtin, which only an embedder declares), which a crafted document
  makes and unit tests round-trip. The guarantee is for a built-in
  target: the encoder refuses a target of the caller's that is not one. tests/json/permissive is
  round-tripped too. The staged oracle now hashes
  `tests/aarch64/guest_preload.c` (tests/cpp/agree.sh elaborates it), whose
  output is a7f1831's on both targets. The AST, its JSON and every other
  output are unchanged; WellTyped and the proofs are not touched.
- **Every construct PLAN.md's *Staged elaboration* names has a span of its
  own in the typed source tree, and the coverage check requires that
  span, not only what is inside it** (#530, milestone 18; in place in
  typed source tree version 1, from the commit that makes it; docs/AST.md,
  *The typed source tree*, *The coverage check*). New in the tree:
  - each item of an initialiser list (`InitItem`) has `span`, the item as
    written (from its first designator, or its initialiser, to the end of
    its initialiser; `[0, 0]` for an item of a split read, which is not
    written), and `designatorList`, its designators' span (without the
    `=`; omitted for an item without designators);
  - a new written part, `vlaDeclarator bound loc span`: each variable
    length array declarator (a size not an integer constant expression,
    or `[*]`, whose `bound` is `null`), with its span (`a[n]`, `(*p)[n]`,
    `[n]` in a type name, both `w[n]` and `w[n][m]`), in every declarator
    and type name, parameters with `static` or qualifiers in the brackets
    included;
  - `typeName` parts (`name` `null`) for the type name of `sizeof`,
    `_Alignof`, `__alignof__`, `typeof`, `typeof_unqual` and
    `__typeof__`, at the type name's own span, and for the type the
    specifiers of a declaration that declares nothing give, at the
    declaration's span: `typedef int T; void f(void) { T; }` keeps `T`,
    which the check now checks instead of leaving out.

  `--emit=typed-coverage` now requires: each item's span and its
  designator list's, in the list compared; a compound assignment's own
  node with its operator (`+=` is not `-=`, nor `=`); the operand of
  `sizeof`, `__alignof__` and `typeof` as the node's operand or as a kept
  `typeof` operand, and a type name operand's `typeName` at its span;
  `sizeof (type-name)` a `sizeofType` or `vlaSizeof` node and `_Alignof` an
  `alignofType` node (a wrapper with the same span no longer suffices);
  each array declarator whose size is not a fixed array bound's
  `ConstExpr`, and each `[*]`, its `vlaDeclarator` (and none on an array
  of fixed length); each call of an atomic builtin (`__atomic_*`,
  `__c11_atomic_*`, `__sync_*`, and so the `<stdatomic.h>` macros) the
  `builtinCall` of that name, unless a declaration hides the builtin and
  the call is one of the variable it declares (its `var` at the callee's
  span); a statement expression its `stmtExpr` node (not a `folded`
  value); and parentheses their `paren` node or `parens` part, as before.
  Each operand of `sizeof` and `__alignof__` must be that of the node with
  the enclosing expression's span, the type name of `sizeof`, `_Alignof`
  and `typeof` is checked against the type of its own `typeName` part, an
  identifier the tree has as an `enumConst` must be that constant's name
  (so an array bound of fixed length is not another constant's), and an
  array declarator's length kind as written must be the tree's (a variable
  one, or unspecified where a type name not evaluated has its bounds
  erased, or incomplete as a pointer's target, as a cast's in a static
  initialiser has). The
  typed-tree JSON codec, `tests/json/typed_schema.py` and
  docs/typed-source.schema.json have the new fields. The AST, its JSON and
  every other output are unchanged; WellTyped and the proofs are not
  touched.
- **The typed source tree keeps every designator with its span, a written
  `else ;`, a sole `void` parameter and `return` of a `void` expression;
  the coverage check checks initialisers' items and statements** (#527,
  milestone 18; in place in typed source tree version 1, from the commit
  that makes it; docs/AST.md, *The typed source tree*, *The coverage
  check*). Each designator of an initialiser list's item (`member`,
  `index`, `range`) and of `__builtin_offsetof` (`member`, `index`) has a
  new `span` field, its tokens as written (from its `.` or `[` to its
  name or `]`; for offsetof's first designator, its identifier): `[2]`
  in `{ [2] = 7 }` had none of its own, nor had `.b` in `{ .b = 1 }`. The
  statement `ite` has `e` `null` when no `else` is written; a written
  `else ;` is a `null` statement, as both were before. A `voidParam` part
  is now kept for every sole `void` parameter, `(void)` as well as `(V)`,
  so that C23's `()`, the same function type, is told from `(void)`.
  `return e;` of an expression of type `void` in a function returning
  `void` (GNU) is a `ret` with that expression, not a `seq` of `e;` and
  `return;` (lowering still makes those two statements, in a block
  without objects). The read of a compound literal that a later
  designator splits (`{ .s = (struct S){ v, 2 }, .s.a = 3 }` with a
  volatile member) is a `list` with the read's span, no longer an empty
  one. `--emit=typed-coverage` now requires, of each braced list (empty
  braces too), a list of the tree at its span with as many items, each
  item with exactly its designators (span, kind, member name, the spans of
  their expressions) and its initialiser at its span; offsetof's
  designators in its node; a sole `void` parameter's `voidParam`, of type
  `void`, and none inside C23's `()`; each statement with an expression to
  be a statement of its kind with that expression (an `if` with or
  without its `else`, `while`, `do`, `switch`, `for` by its condition or
  step with its clauses, `return e;`, an expression statement, a
  `__vla_bound` assignment's `vlaBound`, a computed `goto`), with null
  branches and bodies where those written are; an `asm` statement at its
  position, and a `#pragma` statement with its text. Statements without
  an expression are counted as left out: the tree's statements have no
  spans. The typed-tree JSON codec,
  `tests/json/typed_schema.py` and docs/typed-source.schema.json have the
  new fields. The AST, its JSON and every other output are unchanged;
  WellTyped and the proofs are not touched.
- **The typed source tree keeps each declaration's typedef names, a
  redeclaration's too, the parentheses of declarators and the parameter
  declarations as written; the coverage check checks the declarators**
  (#524, milestone 18; in place in typed source tree version 1, from the
  commit that makes it; docs/AST.md, *The typed source tree*, *The
  coverage check*). Two new `writtenParts` kinds:
  `declaredType` (`type`, `loc`, `span`), the type a declaration of an
  object or function declares, as written, at its identifier, when that
  type has a typedef name below the outermost ones `DeclLoc.spelling`
  records (`typedef int T, U; void f(int (*)(T), int (*)(U)); void f(int
  (*)(U), int (*)(T));` kept the second declaration's names nowhere: the
  function's type is composed, and has the first's), and for every
  declaration in the argument of `assume`; and `param` (`name`, a string
  or `null`, `type`, `adjusted`, `static`, `loc`, `span`), every parameter
  declaration of a parameter list but a sole `void` one, its type
  before the adjustment, as written, and its qualified type after it (`int a[]`, `int
  a[static 4]`, `int g(void)`, `int a[const 2]`, `void f(const int);`
  and the identifiers of a prototype's parameters were kept nowhere).
  The existing `typeName` kind gains a `name` field (a string or
  `null`): the name a typedef declaration declares, `null` for the type
  name of `va_arg` and an enumeration's underlying type. The existing `parens` kind now also keeps the
  parentheses of a parenthesised declarator (`int (c)[2];`, `int
  (*(d))(void);`, `sizeof (int (*)(void))`), in every declarator, each
  pair's span. `--emit=typed-coverage` now requires them (it walked
  through declarator parentheses without checking them), checks a
  typedef name inside a type composed from several declarations against
  the declaration's own `declaredType` (it matched the composed type's
  names: the case above was reported as not kept, and a tree that lost a
  name could pass), and checks the declarators: each declared
  identifier must be that of an entity declared at its position (an
  object, function, parameter or typedef, by name), a member or a
  `param`; each pointer (with its qualifiers, inside a type), array and
  function declarator (with its parameter count and `...`) must be one
  in the tree's type at its place, and the specifiers' qualifiers those
  of the type they give inside it; each parameter declaration must have
  its `param`, with its adjusted type. The assembler name of a declarator (`int x asm ("y");`)
  is kept as a `text` part (owner `asm`, index 0), which the check
  requires by owner and index; for it, the syntax tree's `InitDeclarator.mk` now has the
  place of the label's string literal (`Option (Loc × StrLit)`). The
  typed-tree JSON codec, `tests/json/typed_schema.py`
  and docs/typed-source.schema.json have the new kinds. The AST, its
  JSON and every other output are unchanged; WellTyped and the proofs are
  not touched.
- **The argument of `assume` is typed and kept; the coverage check
  matches typedef names by position** (#520, #521, milestone 18; in place
  in typed source tree version 1, from the commit that makes it;
  docs/AST.md, *Attributes*, *The typed source tree*, *The coverage
  check*). The argument of GCC's `assume` attribute
  (`__attribute__((assume (e)))`, `[[gnu::assume (e)]]`) was never typed,
  so `__attribute__((assume (undeclared_y > 0)));` was accepted; it is now
  typed as GCC 14 types it, wherever the attribute is written (a null
  statement, a label, before another statement, a declaration, a tag's
  specifier), every argument, not evaluated: undeclared names, the address
  of a `register` object, a label used but not defined, an assignment not
  in parentheses (a syntax error, as in GCC), a number of arguments other
  than one where GCC counts them (a null statement, a label, a
  declaration, a member: `attr.bad-argument`) and, on a null statement, an
  argument that is not a scalar (`expr.type`, with GCC's messages) are
  errors, and an `assume` GCC ignores is ignored with a warning
  (`attr.ignored`; the standard `[[assume (e)]]`, which GCC 14 does not
  know, is ignored, its argument not typed). Each argument is kept as a `writtenParts` entry of the existing
  kind `attrExpr` (`attribute` `"assume"`, its `index`, `e`, `value`); the
  JSON codec and schema are unchanged. Lowering drops it: the AST, its
  JSON and every other output of an accepted program are unchanged (what
  it names is not used, what it declares is not the program's, and a
  redeclaration in it adds no alignment to an object, where GCC applies
  one). The
  syntax tree (`Syntax.Stmt`) has a new constructor, `attributed`, for C23
  attributes before a statement other than a null, expression or
  labelled one, which the parser warned about and dropped
  (`parse.ignored-attribute`, still given). `--emit=typed-coverage`
  checks `assume`'s argument (it was left out), and now checks each
  typedef name at its place in the type it is written in, rather than
  among all the names of the type: `_Atomic (T (*)(T))` passed against a
  tree that lost the parameter's `T` (and not inside a typedef name the
  tree has where the source has a declarator: `sizeof (T *)` against
  `sizeof (P const)` for `typedef T *P`); also `_Alignas (T)`'s typedef names
  against its `ConstExpr`'s type (they were checked against all the
  tree's names). Its time is now linear in the program (it was quadratic:
  12000 lines took 8 s, now 0.4 s).
- **The typed source tree keeps the typedef names under `_Atomic`, of a
  type a `mode` attribute replaces, and of `(V)`** (#518,
  milestone 18; in place in typed source tree version 1, from the commit
  that makes it; docs/AST.md, *The typed source tree*, *The coverage
  check*). A new `writtenParts` kind, `atomicBase` (`type`, `loc`,
  `span`), keeps the type `_Atomic` makes atomic as written, with its
  typedef names and qualifiers, which the atomic type's base
  (`CType.atomic`, unqualified and without a typedef name) does not:
  `_Atomic (T)` and `_Atomic T` with `typedef int T;` kept no `T`. There
  is one for each `_Atomic ( type-name )` specifier, with the specifier's
  span, and for each `_Atomic` qualifier among declaration specifiers,
  with the qualifier's span (the last one's), holding the type the other
  specifiers give before their qualifiers (with `__auto_type`, the type
  inferred from the initialiser); none for `_Atomic` in a pointer
  declarator or a parameter's array brackets, whose pointee keeps its
  names. `--emit=typed-coverage` now checks those typedef names against
  it (they were left out), and also finds the typedef names below an
  atomic type's base (`T * _Atomic p;` was reported as not kept). Two
  more kinds keep typedef names that were lost: `modeBase` (`type`,
  `loc`, `span`), the type that `mode` attributes replace, as written,
  when they change it, at the last of them (`T x __attribute__ ((mode
  (QI)));` kept no `T`; the check left it out, or, for an attribute
  after the declarator, reported it as not kept), and `voidParam`
  (`type`, `loc`, `span`), a sole `void` parameter written with a typedef
  name, `(V)`, which the function type, without parameters, does not keep
  (reported as not kept). The check enforces both; it no longer leaves out
  any typedef name but those of a declaration that declares nothing
  (without `_Atomic`) and of a declarator with no entity at its position.
  The AST, its JSON and every other output are unchanged.
- **The typed source tree keeps every construct as written, and a check
  says so** (#514, milestone 18; in place in typed source tree version 1,
  from the commit that makes it; docs/AST.md, *The typed source tree*,
  *The coverage check*). Three new expression kinds, which lowering,
  `Expr.rawNode` and `Expr.node` see through to `e`: `calleeWrappers`
  (`wrappers`, `e`), the parentheses, `&` or `*` around a builtin's (or
  `alloca`'s) name in a call, `(__atomic_load_n) (p, 0)`, which were
  dropped; `staticCompoundLit` (`e`), a file-scope compound literal, which
  was only the `var` of its object; and `realImag` (`imag`, `e`),
  `__real__` and `__imag__` of a real operand, which were only the
  operand or zero. New `writtenParts` kinds: `star`, the `*` of `[*]`
  (`void f(int a[*]);` has `int a[]`'s type); `typeofType`, the type name
  of `typeof` and `typeof_unqual`, with its typedef names and qualifiers
  (`typeof_unqual (I)` kept neither); `text`, the message of
  `_Static_assert` and the string arguments of `section`, `alias`,
  `visibility`, `tls_model`, `deprecated` and `nodiscard`, with their
  spans; `boundSize`, the bound of a variably modified compound literal
  GCC takes as its object's initialiser list, and a size that reads a
  `__vla_bound` object; `boundAssign`, the `--emit=c` form of a bound's
  assignment; `typeName`, `va_arg`'s type name with its typedef names
  (the node's type is unqualified), and the type each typedef declaration
  gives its name, as written (`typedef A B;` lost `A`: `typedefs` has
  `B`'s type spelled `B`; a redefinition kept nothing), and an
  enumeration's underlying type as written (`enum E : U` kept only the
  kind); `parens`, the parentheses
  around a compound literal GCC takes as its object's initialiser list
  and around an attribute's string argument. `foldedArgs` now also holds C23 `va_start`'s second
  argument (now typed, its declarations discarded, as GCC does: an
  undeclared name there is an error, which was accepted) and the
  expected value of a file-scope `__sync` compare-and-swap; `folded` an
  `asm` immediate (as written, with its value, even when they are the
same). A parenthesized `mode` argument, `mode((QI))`, is now rejected
(`attr.bad-argument`), as GCC does; it was accepted. `attrName`'s `span` is
  now the identifier's, not the argument's (they differ only with
  `wrappers`). The new optional program member `replacedFunctions` keeps
  the `gnu_inline` definitions a later definition replaced, with their
  bodies. `lean-cfront --emit=typed-coverage` checks that every
  construct of the syntax tree has a node of its kind with its span (a
  testing aid; `tests/json/run.sh` runs it on the corpus,
  `scripts/typed-coverage.sh` on the whole corpus or the real code). The
  AST, its JSON and every other output are unchanged.
- **The typed source tree keeps the rest of what typing folded or
  dropped as written** (#508, milestone 18; in place in typed source tree
  version 1, from the commit that makes it; docs/AST.md, *The typed
  source tree*). Four new expression kinds: `folded` (`written`,
  `value`), an expression typing folded, as written and not evaluated,
  beside the value lowering gives (a `constexpr` object's read, which was
  an `intConst` or a constant with the read's span; `__builtin_complex`
  and the complex `*` and `/` of constants; a statement expression's
  value GCC folds to an lvalue, `({ (0, y); })`, which kept only the
  `var`); `foldedArgs` (`args`, `e`), the arguments typing folded into a
  builtin's call, which the tree dropped (constant memory orders and weak
  flags, the `weak` flag the generic `__atomic_compare_exchange` drops,
  both operands of `__atomic_always_lock_free` and
  `__atomic_is_lock_free` folded to a constant, the type selector of
  `__builtin_object_size` and `__builtin_dynamic_object_size`, the
  alignment of `__builtin_alloca_with_align`, `va_start`'s parameter
  before C23); `extension` (`e`), GNU `__extension__`, and `plus` (`e`),
  unary `+`, which the tree had dropped, keeping only the span. The new
  constant expression kind `alignasType` keeps the type name of `_Alignas
  (type)` (an `alignofType`). The new optional member `writtenParts`, of
  the program and of a function body (after `constExprs`), keeps the
  bounds of the parameters of a prototype that is not a definition's
  (`prototypeBound`, `void g(int n, int a[n++]);`, `sizeof (void (*)(int,
  int[n++]))`, with the parameters in scope there, `params`) and the
  arguments of the attributes `alloc_size`, `alloc_align`, `mode` and
  `malloc` (`attrExpr`, and `attrName`, with the operators around the
  name, `wrappers`); the
  attributes `vector_size` and `cleanup` are refused, so keep nothing.
  Lowering drops all of it: the AST, its JSON and every other output are
  unchanged. `Expr.rawNode` and `Expr.node` see through the four new
  nodes (to `value` or `e`); `Expr.ownNode` is the node itself. Still
  not kept as written: the string arguments of attributes (`section`,
  `alias`, `visibility`, `tls_model`, `deprecated`) and the message of
  `_Static_assert`, kept as their strings only; the arguments of
  attributes typing ignores; type names, kept as types without spans;
  and the extra arguments of C23 `va_start`, which are not typed (as in
  GCC). (#514 keeps the strings and the C23 `va_start` argument, which
  GCC does type.)
- **The objects made in size expressions that are not evaluated are
  listed** (#509; the AST changes in place, decision 36; docs/AST.md,
  *Function bodies* and *What typing makes*). A compound literal, the
  object declared in a statement expression or the hidden bound of a
  variable length array type name inside a size expression that is not
  evaluated is now one of the function's `locals` (and of its block's or
  statement expression's list), never initialised nor used, as the objects
  of other code that is not evaluated were already (`sizeof ((int){n})`,
  `__builtin_types_compatible_p (int (*)[(int){n}], int *)`, a generic
  selection's controlling expression): in the type name of `sizeof` or
  `_Alignof` of a type that is not a variable length array (`sizeof (int
  (*)[(int){n}])`), of a cast in a static initialiser, of `_Alignas
  (type)`, and in a parameter's declarator in a prototype that is not a
  definition's (`int (*fp)(int (*)[(int){n}]);`, `void h(int
  a[(int){n}]);`, `sizeof (void (*)(int, int[(int){n}]))`); and the
  objects of code that is not evaluated inside a statement expression
  that is itself not evaluated (`sizeof (({ sizeof ((int){n}); }))`, in
  the function's `locals` only). Before, the AST left them out, though
  typing had made them (numbered them), which `--emit=locals-check`
  reported as `internal.locals`. Such an object of variably modified type
  (a compound literal `(int (*)[n]){0}` there, and as before in the
  operand of `sizeof` or `_Generic`, `sizeof ((int (*)[n]){0})`) is now in
  the function's `locals` only, with `inBlock` false, as the objects of a
  dropped statement expression are: it was in its block's list, whose
  `--emit=c` declaration read bounds never set, and which, after a `case`
  label, jumped into the scope of a variably modified identifier (#510,
  item 1). GCC evaluates none
  of these size expressions (black-box tests, no literal is made), and
  neither does the AST: only the lists change, and `--emit=c` declares
  the objects. No corpus file nor real-code unit has such a construct
  (the staged oracles are unchanged).
- **The typed source tree keeps unevaluated bounds, `__alignof__`
  operands and string initialisers as written** (#503, milestone 18; in
  place in typed source tree version 1, from the commit that makes it;
  docs/AST.md, *The typed source tree*). The size expressions of a type
  name that are not evaluated, which the tree dropped, are kept, typed,
  with their spans, in the new node `unevaluatedBounds` (`bounds`, each
  with `bound` and `size` as `typesCompatible`'s, and `e`, the expression
  they are written in, which lowering gives): in `sizeof` of a type that
  is not a variable length array (`sizeof (int (*)[++n])`), in
  `_Alignof`, and in a cast to a variably modified type in a static
  initialiser. GNU `__alignof__` of an expression keeps its operand, in
  the new node `alignofExpr` (`operand`, `value`), as `sizeofExpr` does.
  The initialiser `string` of a character array has a new required member
  `e`, before `units`: the string literal as written, with its
  parentheses and spans (`char s[] = (("abc"));`), typed, whose string is
  in `sourceOnly.strings` (a generated name `.str.OWNER.sN`); the program's
  `strings` are as before. And the conversion of a cast to a variably
  modified type (inside `vmTypeName` or `unevaluatedBounds`) has the
  cast's span; it had its operand's. Lowering drops all of it: the AST,
  its JSON and every other output are unchanged. `Expr.rawNode` and
  `Expr.node` see through the two new nodes (to `e` and `value`);
  `Expr.ownNode` is the node itself. Not kept yet: the bounds of a
  parameter's declarator in a prototype that is not a definition's, the
  type name of `_Alignas (type)`, and the operands of
  `__atomic_always_lock_free` and `__atomic_is_lock_free` when they fold
  to a constant.
- **The typed source tree keeps integer constant expressions as written**
  (#487, milestone 18; in place in typed source tree version 1, from the
  commit that makes it; docs/AST.md, *The typed source tree*). Each
  integer constant expression whose value the AST holds folded is kept,
  typed, with its span (and its `sizeof` operands and typedef names),
  beside the folded value: enumerator values, the lengths of array
  declarators of fixed length (in typedefs, members, parameters, casts and
  `sizeof` too), bit-field widths, the operands of `_Alignas` and of
  `__attribute__ ((aligned (e)))`, `_Static_assert` conditions and `case`
  labels (each end of a GNU range). They are `TypedSource.ConstExpr`s
  (the site, the expression and its value) in the new
  `FunctionBody.constExprs` and `Program.constExprs`, in source order (in
  `--emit=typed-json`, the optional member `constExprs` of a function
  body and of the program, after `typeofOperands`, each with `kind`, the
  site's fields, `e` and `value`). Lowering uses the folded values and
  drops the expressions: the AST, its JSON and every other output are
  unchanged. An enumeration constant is now the typed node `enumConst`
  (`name`, `value`; lowered to `intConst`), and the read of a C23
  `constexpr` object folded into its constant has the read's span (it had
  none). What the tree keeps of code checked but not evaluated (a generic
  selection's other association, the operand of `__builtin_constant_p`)
  that declares an object with static storage now refers to the object by
  its symbol in `sourceOnly` (before, by an index a later object of the
  program could take, so the reference could name that one). Also, the type of an embedder builtin's signature that is
  GCC's integer type of a width (`IntKind.bits`, which a Lean embedder can
  write) was spelled `?` in every JSON encoding, which no decoder read
  back: it is now spelled as GCC names it, `<unnamed-signed:40>` or
  `<unnamed-unsigned:5>`, which `Ast.BuiltinType.parse?` (and so the AST,
  typed and environment decoders) reads; one of a width no bit-field type
  has is refused by the encoders (`encodeChecked`, `Env.toJson`).
- **A cast of a null pointer constant is not one (#494).**
  `(void *)(void *)0`, `(void *)NULL` (with `NULL` as `((void *)0)`),
  `(V)(V)0` with `typedef void *V` and `(void *)(void *)(1-1)` were
  classified as null pointer constants; per C17 6.3.2.3p3, and as in
  GCC 14, they are not. So `c ? p : (void *)(void *)0` with `int *p` is a
  `void *` (6.5.15p6; it was an `int *`, with wrong values for arithmetic
  on it), and the operand is no longer wrapped in `nullToPointer`: in a
  comparison, conversion or conditional with another pointer it converts
  by `pointerToPointer`, and in ISO C dialects a function pointer no
  longer compares with, or is assigned, initialised, passed or returned
  from, it (`conv.incompatible-pointer`, as GCC's -pedantic-errors). The
  checker's `isNullPtrConst` no longer accepts the identity `conv cast`
  of a `void *` null pointer constant (a tightening). An object pointer
  compared with a `void *` now converts to the `void *` (6.5.9p5; the
  `void *` converted to the object pointer's type before, which for a
  pointer to a variable length array spelt its bound in `--emit=c`).
  `__atomic_always_lock_free` and `__atomic_is_lock_free` still take a
  null pointer value such as `(void *)(void *)0` or `(char *)0` (now
  too) as having the type's usual alignment, as GCC 14. AST and JSON
  unchanged.
- **GCC's `may_alias` is kept on types (#480; AST change, decision 36;
  docs/AST.md, *May-alias types*).** `__attribute__((may_alias))` and
  `__may_alias__`, ignored with a warning (`attr.ignored`) before, now
  give the type `Quals.mayAlias` (a new field, default false), and a
  structure or union defined with it `Composite.mayAlias` (new, default
  false), placed as GCC 14 places it: typedefs (the x86 intrinsic
  headers' `__m128i_u` included), declarations, members, parameters,
  pointer declarators, parenthesised declarators, type names, C23
  `[[gnu::may_alias]]` (on a parameter, after the adjustment). It is part
  of `QualType.same` and the checker's type identity, and compatibility
  ignores it; it survives typedefs, qualification, `typeof` of lvalues and
  of the rvalues GCC keeps it for (`(D) x`, `-d`, `(0, d)`, `d = e`, ...),
  `_Atomic` and composite types; an rvalue's own type has none, as before. JSON: `"mayAlias":true` on a type's
  `quals` and on a composite, absent when false (older documents decode
  unchanged; the decoder refuses `"mayAlias":false` in `quals`); both
  schemas have it. `--emit=c` prints it back (a fixed point), `--emit=decls`
  as `may_alias`, the interpreter exempts its accesses from the
  effective-type check, and linking refuses a structure or union that is
  may-alias in one unit and not in another (`link.error`). New refusals:
  on an array type or an enumeration's definition, and a redeclaration
  that adds it, at any depth, to an object's type or a function's result
  type (`unsupported.attribute`); `typeof`/`__auto_type` of an rvalue
  whose may-alias-ness the frontend does not know, such as arithmetic on
  a may-alias value (new identifier `unsupported.may-alias-rvalue`).
  Still `attr.ignored`: on a reference to a structure, union or enum, on
  a typedef or declaration of one (with GCC's warning "ignoring
  attributes applied to '...' after definition"), on a function type, an
  enumerator or a statement. A consumer that models TBAA must now treat
  may-alias lvalues as character-typed; one that compares `Quals` with
  `==` sees `D` and `double` as different types, as with `align`. The
  built-in preprocessor's `__has_attribute(may_alias)` is now 1, as GCC's,
  so the feature-query table changes and records made before this change
  are a drift (`pinned.drift`, docs/INTERFACE.md, *The feature queries*).
- **Generated names are numbered within their owner and role** (#405,
  decision 77d; in place in AST version 1, from the commit that makes it;
  docs/AST.md, *What typing makes*, the generated names). The translation
  unit's one counter of generated names is gone, so a name no longer
  depends on how many names the rest of the unit drew: adding a variable
  length array or a string literal to one function leaves every other
  function's generated names, and the symbols other declarations own, as
  they were. The automatic objects of a function definition are
  numbered within it and their role, the name's base, from 0: a renamed
  `x` is `x.0`, `x.1`, ...; compound literals `__compound_literal.N`;
  the temporaries `__vla_bound.N`, `__stmt_expr_value.N`, `__va_list.N`,
  `__range.N`, `__atomic_tmp.N`, `__atomic_val.N`. Two functions can now
  have objects of the same generated name (each is its own function's).
  The symbols of string literals, lifted block-scope statics and
  file-scope compound literals are qualified by the declaration or
  definition that owns them, the function definition they are in or else
  the file-scope declarator, and numbered within it: `.str.main.0`,
  `count.f.0` (a `static int count;` in `f`), `__compound_literal.p.0`
  (in `int *p = (int[]){1};`); `base.N` in a declaration without a
  declarator. Each definition and declaration of a name owns its own:
  a function's later definition (after a `gnu_inline` one) is `f.def1`
  (`.str.f.def1.0`), a declaration that is not a definition `f.decl0`
  (a string in a prototype's array size). In code checked but not evaluated the numbers are `sN`.
  A generated symbol that an `asm` label of the program has gets the
  first suffix `.K` that no symbol has (the unit's counter before). Every
  generated key is opaque within its namespace (the symbols, or one
  function's automatic objects): rely on its being unique there and having
  a `.`, and on nothing else about its spelling. Every AST that has a
  generated name changes; the renaming keeps every reference bound to its
  definition, inside types too, and changes nothing else (declaration
  order, positions, diagnostics, exit status), which
  `tests/staged/bijection.py` checks on the whole corpus, both targets,
  and the real code (`tests/staged/bijection.sh OLD NEW DIR`; the oracle
  entries that changed are re-recorded). With interned types, two
  functions' variable length array types can now share an entry of the
  JSON `types` table, so the table can be shorter and its indices differ.
  In the typed source tree a temporary's id (`TypedSource.TempId`) is
  `%`, the kind's letter, its number, `@` and its function definition's
  place in the unit (`%b0@2`). `--emit=c` prints the new names mangled
  as before (`.str.f.0` is `__str_f_0`, a lifted `count.f.0` is `count`);
  the `__vla_bound_paramK` names it shares with typing are unchanged at
  both ends.
- **Declarations of a builtin's name hide the builtin, as in GCC 14, or
  are refused** (#477; docs/AST.md, *Builtins*). A call `name(args)` was a
  builtin whatever declaration of `name` was in scope; now an object
  (function pointers included), parameter, enumeration constant, typedef
  name or `static` function of the name in scope, at any scope and in a
  system header as elsewhere, hides the builtin, also in the operands of
  `sizeof`, `typeof` and `_Generic` (calling an object that is not a
  function is `expr.call`), until its scope ends. A use or a definition of
  a function with external linkage named like a builtin (`__builtin_`,
  `__sync_`, `__atomic_`, `__c11_atomic_`) is refused,
  `unsupported.builtin-redeclaration` (new): GCC 14 calls the builtin or
  the function depending on the declaration's type, the arguments and the
  optimisation level. A declarator or enumerator naming a builtin that GCC
  parses as a keyword (`__builtin_complex`, `__builtin_choose_expr`, ...)
  is `parse.expected`. A libc builtin's call (`__builtin_strlen`) where
  the C name is a `static` function in scope, or a function with internal
  linkage has the symbol, is `unsupported.builtin` (#372: GCC calls the
  C library's function or that one depending on the optimisation level
  and on an `__asm__` label). `--emit=c` names a local, enumerator or
  lifted object named like a builtin `__lcf<name>`, and an object with
  linkage or a function so too, with an `__asm__` label that
  keeps its symbol, so that the output's builtin calls stay builtins.
  Embedders' builtins are unchanged: no declaration hides them.
- **Warning options, and the warning `warn.deprecated` (#473; new; on by
  default; the capability `warning-options`; docs/INTERFACE.md, *Warning
  options*).** The CLI takes `-Werror=NAME`, `-Wno-error=NAME`, `-WNAME`
  and `-Wno-NAME` (`Options.warnings`, `Env.warnings`, and a manifest's
  and record's `"warnings"`, an array of the options as written, present
  only when there are some, so existing manifests, records and their
  digests are unchanged), processed in order as GCC 14 processes them,
  for the names `lean-cfront --warning-names` lists with the diagnostics
  each controls: `implicit-function-declaration`, `implicit-int`,
  `int-conversion`, `incompatible-pointer-types` (GCC 14's default errors,
  which `-fpermissive` makes warnings, as before), `pointer-sign` and
  `deprecated-declarations`. GCC's other names are refused
  (`option.unsupported-warning`) where they could make GCC reject a
  program the frontend accepts (`-Werror=format`, bare `-Werror`,
  `-pedantic-errors`, `-Wno-return-mismatch`, `-Wsystem-headers`, ...),
  and accepted and ignored otherwise (`-Wall`, `-Wno-error=format`);
  names GCC does not know are errors, as in GCC
  (`option.unknown-warning`). New, on by default: `warn.deprecated`, at
  each use of an entity declared `deprecated` (GNU or C23 attribute), as
  GCC 14's -Wdeprecated-declarations warns (also in unevaluated operands,
  and once per declarator for a deprecated typedef name or tag). It
  replaces the warning `attr.ignored` ("attribute 'deprecated' ignored")
  that a GNU `deprecated` gave, except on a pointer declarator, where it
  stays (and is `unsupported.attribute` with
  `-Werror=deprecated-declarations`); a C23 `[[deprecated]]` that GCC
  ignores now has GCC's warning "'deprecated' attribute ignored"
  (`attr.ignored`), and `deprecated(1)` is `attr.bad-argument`. A
  consumer that treats warnings as failures sees the new warnings on
  programs that use deprecated declarations (glibc deprecates a few
  functions). `#pragma GCC diagnostic error "-WNAME"` for a listed name is
  refused (`unsupported.pragma`); the other `#pragma GCC diagnostic`
  forms change nothing, as before. One change of `-fpermissive`: a
  conditional with operands of incompatible pointer types (`c ? ip :
  dp`), an error in every mode before, is now GCC 14's default error
  -Wincompatible-pointer-types, which `-fpermissive` makes a warning (the
  result is a `void *`, as before). The CLI reports refused warning
  options before reading any input, `-E` included. The diagnostics of
  programs that use none of this are unchanged.
- **`__builtin_expect` keeps GCC's evaluation of its hint and a call's
  sequence points** (#400; `docs/AST.md`, *Builtins*). A call whose
  operands have side effects is no longer its first argument: with a hint
  that has none, it is `({ e; })`, a statement expression with no objects
  whose value is the converted argument (so `x = __builtin_expect (x++,
  1L)` is defined, as in GCC); with a hint that has side effects that GCC
  evaluates, `({ (void) c; e; })`, the hint first, as GCC evaluates it.
  The typed tree has these as a new `BuiltinLowering`, `sequencedArg`
  (JSON kinds `sequencedArg` and `sequencedConv`), with the evaluated hint
  among `args`. A hint with side effects of a value that GCC may fold to a
  constant (and then not evaluate the hint) is refused,
  `unsupported.builtin-expect`; one of an integer constant expression is
  dropped, as GCC drops it. `sizeof` and `typeof` of an operand whose
  type's bound is set in an arm a constant condition does not select
  (`sizeof *(0 ? (int (*)[++n])0 : 0)`, which GCC 14 gives as `4 * (n +
  1)`, incrementing `n`) are refused, `unsupported.vla-dead-arm`, instead
  of an indeterminate read (and, for `typeof`, an internal error).
- **The manifest in `include_c`'s value** (#463, for lvcc's
  `SystemFiles.intake`; no change to the manifest or the record, whose
  digests stay valid; the literal of every `include_c` and `inline_c`
  changes). `Embed.Included` has a field `manifest : Pinned.Manifest`,
  next to `manifestPath`: the manifest the unit was elaborated with,
  frozen as a literal as the record is (its target as the constant of its
  name, `Embed.targetConsts`). At elaboration `include_c` and `inline_c`
  check (`Embed.frozenManifest`) that its digest is `record.manifest` and
  that it passes `Manifest.validate`, so a consumer uses `u.manifest`
  without the manifest file and without hashing it again. The kernel
  computes the digest too: `example : u.manifest.digest = u.record.manifest
  := by decide +kernel` holds, in about 3 s for a manifest of 300 bytes
  (0.6 s per 64-byte block of its canonical JSON; tests/embed/run.sh,
  tests/LeanCFrontendTests/Embed.lean). For that, `Json.renderTo` is
  structural rather than `partial`, a string that needs escapes is folded
  over as a list of characters, and `Sha256.digest` has no `while` loop or
  well-founded recursion; their results are unchanged. `Manifest.validate`
  does not reduce in the kernel (`String.contains`, `String.splitOn` and
  subarrays are stuck there): rely on the elaboration-time check, or
  `#guard` it. The value of a unit on a header program
  (`TailIncluded`) has the manifest too. The freeze of a manifest, which
  freezes its target by name, is a scoped instance
  (`Embed.ManifestFreeze`). A computable `def` of a unit whose manifest
  has more than about 2000 `-D`/`-U` options needs `noncomputable` or a
  larger `maxRecDepth`, as one of a large program does.
- **A folded round trip in a static initialiser records the source's
  conversions (#451, from lvcc; new, in place in AST version 1, from the
  commit that makes it; docs/AST.md, *Conversions* and *Static and thread
  storage*).** A static initialiser that converts an address to an
  integer and back (`static F p = (F)(unsigned long)impl;`, `(void
  *)(unsigned long)impl`, `(F)(unsigned long)&obj`, `(int *)((long)a +
  4)`) is still folded, in `GlobalInit.typed`, to the pointer constant of
  the address, a `pointerToPointer` conversion (`(F)impl`, `(int *)((char
  *)a + 4)`), but that conversion now says which of the source's
  conversions it stands for: the conversion node has a new field,
  `ExprNode.conv`'s `replaced : List ConvKind` (also in the typed source
  tree; JSON `"replaced":["pointerToInt","intToPointer"]`, written only
  when not empty; the decoder rejects an empty array), in source order:
  `pointerToInt`, the conversions between integers on the way (`(int
  *)(long)(unsigned long)&obj` gives `[pointerToInt, cast,
  intToPointer]`), then `intToPointer`. Every other conversion has it
  empty, so their JSON is unchanged. `WellTyped` and the checker accept a
  record only on a `pointerToPointer` conversion of a static initialiser
  (`Env.staticInit`, set by `Env.global`) and only of that form
  (`ReplacedOK`, a tightening); what a pointer constant evaluates to
  (`ptrVal`) and the flattened initialiser are unchanged. A consumer
  that refuses implementation-defined pointer-integer conversions
  (6.3.2.3p5, p6) can now give the source's reason for these
  initialisers, and refuse `(G)(unsigned long)impl` between different
  function pointer types as it refuses it on an automatic object; one
  that ignores the field sees the same AST as before. `--emit=c` prints
  the folded pointer constant, as before, so its output has no record.
  Staged oracle entries changed only for the corpus programs with such an
  initialiser (re-recorded); `asm` immediates, which fold the same round
  trips, record nothing.
- **Static initialisers fold what GCC folds algebraically (#631; more
  programs accepted, no change to the AST or its JSON format; docs/AST.md,
  *Static and thread storage*).** An integer product with a factor 0 is
  `intConst 0` whatever the other factor's value (`int q = g * 0;`), a
  conditional whose condition's truth is not known is its arms' value when
  they have the same one (`&w ? 0 : 0`, `(long)&g + 4 ? 0 : 0`; pointer
  arms written the same way, `g ? &a[1] : &a[1]`, are that pointer
  constant, the conditional not kept), and an
  address in an integer narrower or wider than a pointer folds where the
  addresses cancel out (`(int)(long)&g - (int)(long)&g`, `(__int128)(long)&g
  - (long)&g`), each only where the operands not known are evaluated as C
  defines for every value (so signed arithmetic on such a narrower integer
  that may overflow, `(int)&g + 1 - (int)&g`, stays `init.not-constant`,
  though GCC folds it). The typed initialiser holds the value, as for
  any arithmetic; a round trip through a wider integer
  (`(int *)(long)(__int128)(long)&g`) records its casts in `replaced`
  (`[pointerToInt, cast, cast, intToPointer]`), conversions between
  integers as before. A consumer that needs the operands reads the typed
  source tree. Not in `asm` immediates, nor in integer constant expressions.
- **Static initialisers fold GCC's identities (#638; more programs
  accepted, no change to the AST or its JSON format; docs/AST.md, *Static
  and thread storage*).** The arms of a conditional whose condition's
  truth is not known are compared after GCC's folds (`g ? &a[g * 0 + 1] :
  &a[1]`, `g ? &a[1] : &a[1] + 0`, `g ? "ab" : "ab"`, conditionals nested
  in the arms), and, of operands whose values are not known, `x - x`, `x ^
  x`, `x == x` (and the other comparisons of an integer with itself, and
  `==` and `!=` of a pointer), `x & 0`, `x | -1`, `x % 1`, `x && 0` and `x
  || 1` are folded, each only where the operands not kept are defined for
  every value (so `(g + 1) - (g + 1)`, `w - w` of an undefined weak `w`,
  `g % -1`, `g / g` and `p - p`, which GCC folds, stay
  `init.not-constant`; floating comparisons, `d < d`, are not folded by
  design). Two string literals of the same elements as arms are the
  first (as arms only: `"a" == "a"` stays refused); pointer arms must
  also have the same extents and the conditional's type. Operands are
  compared only when neither has more than twice the other's nodes and
  8, so chains of `-` take no more time than outside a static
  initialiser. The check that a dropped operand is defined no longer
  re-checks the operands it has checked, so nested `x * 0` (#631) and `x
  & 0` of sums of addresses take time polynomial in their depth, not
  exponential (more programs accepted in time: `((((long)&x * 0) +
  (long)&x + 1) * 0) + ...` 24 deep). A free floating operation in an
  operand only some values evaluate is refused also where that operand
  is one a fold drops (`h * (g ? (0.0 / 0.0 == 0) : 0)`, which #631
  accepted). Not in `asm` immediates, nor in integer constant
  expressions. Since #648 each node of such an initialiser is evaluated
  once for each of the evaluators' settings (`Elab.IntPtrMemo.nodes`):
  the sum of addresses (`addrSum`) evaluated every node as an
  arithmetic constant before taking it apart, and each fold checked the
  operand it drops through it, so nested folds took time about n^3 to
  n^4 in their depth (1.5 s to elaborate 64 levels of `& 0`, 3.9 s 128
  of `* 0`, 8 s 100 levels of `& 0` in redundant parentheses) and
  chains of `-` and `^` quadratic in their length (0.2 s and 0.9 s at
  1000). They are linear now (2.7, 4 and 2.5 ms at those depths, 9.5
  and 16 ms at 1000; new shapes `nested-folds` and `fold-chains`). The
  values accepted and refused are unchanged. Only nodes made of the
  constructors `Elab.sameExprC` compares exactly are kept (a `sizeof`
  of an expression, `__extension__`, unary `+` and parentheses are, and
  since #650 calls, assignments, `++`, `--`, commas and bit-fields, so
  that one in an unselected arm no longer makes an initialiser as slow
  as before #648: 16 chains of 1000 `^` after `(0 ? f() : 0)`, 15 s to
  0.35 s, and 200 levels of `& 0` above `(0 ? s.b : (long)&x)`, 90 s to
  0.06 s). And since #650 only in an initialiser with an operation a
  fold may take apart (arithmetic, comparison, unary or logical), or a
  part of more than 32 nodes that the evaluators evaluate together, not
  counting the integers converted to pointers in it, which are
  evaluated once each (`Elab.partUpTo`): the `int-pointer-conditions`
  shape, conditionals and conversions in parts of a few nodes each,
  took 17% longer to elaborate with them. Since #653 every constructor
  is compared exactly (statement expressions, compound literals,
  `va_arg`, atomic operations as written and as builtins, the operations
  of variably modified types, generic selections and the other nodes
  `Expr.node` looks through; an atomic compound assignment by its
  lowering, which holds its operands as written, so that each nested
  one is walked once), but for a folded scalar in an initialiser as
  written, so that one of them in an unselected arm no longer makes
  an initialiser as slow as before #648 (16 chains of 1000 `^` after `(0
  ? ({ 1; }) : 0)` and the like, 11 s to 0.3 s; 200 levels of `& 0` above
  `(0 ? (p - p) : (long)&x)`, `p` a pointer to a variable length array,
  90 s to 0.06 s; CLI time bounds of each). The walk that keeps the
  integers converted to pointers makes no closure and no `Option` at
  each node, and the evaluators look no node up where no node is kept:
  the int-pointer-conditions shape takes 0.3% more instructions than on
  a198b949 (1% on 8a972cc2), the check of whether to keep the
  evaluations of each node (`Elab.partUpTo`, a walk of the
  initialiser).
- **`--empty-params-as-void` only refuses (#460; a change of the option's
  meaning, and of what the capability `empty-ident-list-as-void`
  announces, which keeps its name; no change to the AST or its JSON
  format; docs/INTERFACE.md and docs/DIALECTS.md, *Empty parameter
  lists*).** The option no longer gives a definition `void f() { ... }`
  the prototype `void f(void)`: the definition, and every reference to
  it, keeps its C17 type `()`, without a prototype (`"prototyped":false`),
  in the AST and in typing, so `_Generic`, `__builtin_types_compatible_p`,
  `typeof`, composite types and compatibility mean what they mean without
  the option (`_Generic(&f, void (*)(int): 1, default: 0)` is 1, as with
  GCC; under #430 it was 0). Instead, a call with one or more arguments
  whose callee designates such a function (`f(1)`, `(f)(1)`, `(&f)(1)`,
  `(*f)(1)`) is `expr.call-args` wherever it is, before the definition as
  well as after it (under #430 a call before it, through an earlier
  `void f();`, was accepted). A call through a pointer object, a cast, a
  conditional or a comma expression is not traced and is accepted, as
  without the option. A program the option accepts has the same AST,
  diagnostics and `--emit=c` output, byte for byte, as without it;
  `--emit=c` therefore writes the definition as `void f()` again. The
  option's other settings (CLI, `Options`, `Env`, manifests, records) are
  unchanged.
- **Source positions are per file, and the frontend's headers are named
  `<cfrontend-include>/NAME` (#402, #290; a deliberate change in place in
  AST version 1, decision 36, from the commit that makes it; docs/AST.md,
  *Source positions*).** A position's `offset` (`SrcPos.offset`, the 4th
  element of a JSON position `[file, line, col, offset]`) was the token's
  byte offset in the whole preprocessed translation unit; it is now the
  token's byte offset in its own file's text: the lines that the line
  markers assign to the file, one after another, without the line markers
  and the blank lines. The shape of positions, and their files, lines and
  columns (what diagnostics print), are unchanged. So a header gets the
  same positions in every unit that includes it alike, whatever the unit's
  name or the text before the `#include` (the case of #273: `<lean/lean.h>`
  from `fnv.c` and `h.c`, whose programs now extend the header program,
  `Check.checkExtends`). In one unit a file and an offset still identify a
  token, and offsets order the positions of one file; positions of
  different files are ordered by the new optional top-level member
  `sections` (`Program.sections`, also in the typed source tree): the runs
  of consecutive tokens of one file, in order, each `[file, offset of its
  first token]` (a program linked from several units has none, and orders
  only the positions of one file). Compare positions with `SectionIndex.key` (section, then
  offset) where the documentation compared offsets: the order of
  `fileAsms` and `pragmas` against the declarations, `scopeStart` and
  `scopeEnd`, and `defRange` inside `declRange`. An offset of 0 no longer
  marks a position that is not a token's (the first token of a file has
  it too). The frontend's own headers are presumed to be in
  `<cfrontend-include>` (`<cfrontend-include>/stddef.h`) with both
  preprocessors, in line markers, `-E` output, positions and the files
  table, instead of their cache directory under `$XDG_CACHE_HOME` or
  `$HOME`, so no output depends on `$HOME` (#290); `--print-cpp-env`
  still shows the real directory. Every staged oracle entry was
  re-recorded; the differences are in positions and file names only.
- **`--empty-params-as-void`, and `--capabilities` (#430; new; no change
  to the AST or its JSON; docs/INTERFACE.md, *Empty parameter lists* and
  *Frontend capabilities*; docs/DIALECTS.md, *Empty parameter lists*).**
  The option (CLI `--empty-params-as-void`; `Options.emptyParamsAsVoid`,
  `Env.emptyParamsAsVoid`, written in the environment's JSON as
  `"emptyParamsAsVoid":true` only when on; a manifest's optional
  `"emptyParamsAsVoid":true`, part of its digest and so of the record)
  types a function definition with an empty identifier list, `void f()
  { ... }`, as the prototype `void f(void)`, as C23 does, so a call of it
  with arguments after the definition is `expr.call-args`. (Superseded by
  #460, above: the option now only refuses the calls with arguments, and
  the definition keeps its C17 type.) Declarations
  that are not definitions keep `()` without a prototype and compose with
  the definition as usual; in the C23 dialects the option changes nothing.
  It is off by default, and without it nothing changes. It is advertised
  by the frontend capability `empty-ident-list-as-void`, which the new
  `lean-cfront --capabilities` prints (one per line;
  `LeanCFrontend.frontendCapabilities`). The frontend capabilities are
  not written into the AST or typed-source documents, whose
  `"capabilities"` member is unchanged (`["sizeof-erased-vm",
  "used-externals"]`).

- **`-fcommon`, and `GlobalVar.nocommon` (#419; new, in place in AST
  version 1, from the commit that makes it; docs/INTERFACE.md, *Tentative
  definitions*; docs/AST.md, *Objects*).** The option `-fcommon` (CLI
  `-fcommon`, undone by a later `-fno-common`; `Options.fcommon`,
  `Env.fcommon`, written in the environment's JSON as `"fcommon":true`
  only when on; a manifest's optional `"fcommon":true`, part of its digest
  and so of the record) makes every external tentative definition a common
  symbol (`GlobalVar.common`), as gcc14-gcc's `-fcommon` does: not an
  initialised one (`= 0` included), nor a `static`, `weak`, `section(...)`
  or thread-local one, nor one whose last tentative definition has
  `nocommon`; `retain` and `noinit` on an object are then
  `unsupported.attribute`. It is off by default, and without it no object
  becomes or stops being a common symbol, but an effective `nocommon` is
  now recorded, so the JSON, `--emit=summary` and `--emit=c` outputs of a
  program with one change. The AST has a new optional field, `GlobalVar.nocommon : Bool` (JSON
  `"nocommon":true`, absent when false; the decoder rejects
  `"nocommon":false` and `nocommon` on an object that is not an external
  tentative definition, or is thread-local or `common`), true when an
  external tentative definition, neither thread-local, weak nor in a named
  section, has `nocommon` on its last tentative definition, with or
  without `-fcommon`. `WellTyped` and the checker require that of it
  (`GlobalWT.nocommon`); `--emit=c` prints `nocommon` there, and
  `--emit=summary` says `nocommon`. A consumer that ignores the field is
  unaffected: `common` alone still decides whether an object is a common
  symbol. Also fixed: a common symbol that another declaration of its
  symbol makes weak through an assembler name (`int x
  __attribute__((common)); extern int wx __asm__("x")
  __attribute__((weak));`), which failed the checker (`internal.check`),
  is `unsupported.common-symbol` (GCC's assembler rejects it).

- **The `va_list` composite's members are aligned as their types (#420;
  in place in AST version 1, from the commit that makes it; docs/AST.md,
  *Builtins*).** Composite 0, the structure behind `__builtin_va_list`
  (`__va_list_tag` on x86-64, `__va_list` on AArch64), gave every member
  `align` 1; each member's `align` is now its type's alignment, as for a
  member of the same structure written out: 4, 4, 8, 8 on x86-64
  (`gp_offset`, `fp_offset`, `overflow_arg_area`, `reg_save_area`) and 8,
  8, 8, 4, 4 on AArch64 (`__stack`, `__gr_top`, `__vr_top`, `__gr_offs`,
  `__vr_offs`). Nothing else in the composite changes (offsets, size and
  alignment were already right), but composite 0 is in every program, so
  every JSON document changes in those values. A consumer that checks
  `Member.align` against the member's type (rejecting a `va_list` object
  before) now accepts it.

- **The external identifiers a unit uses, and a link check of them (#335,
  decision 78; new in place in AST version 1, from the commit that makes
  it):** `Program` (and `TypedSource.Program`) has a new field,
  `usedExternals : Array String`, the symbols (after `__asm__` labels) of
  every object and function with external linkage that the unit uses in
  the sense of C11 6.9p5, each once, sorted by code point, whether or not
  the AST keeps the reference. Constant folding drops some
  (`extern int missing; int x = 0 && &missing;`, `1 ? 7 : !&missing`,
  `1 || &missing`, `0 ? missing : 0`), and so do the operands typed but
  not evaluated: a generic selection's controlling expression and other
  associations, `__builtin_constant_p`'s operand, the bounds in
  `__builtin_types_compatible_p`'s types. The rule follows the dialect:
  C11's in `c11`, `c17`, `gnu11` and `gnu17` (only an operand of
  `sizeof`, `_Alignof` or `__alignof__` with an integer constant result is
  exempt); C23 6.9.1p5's in `c23` and `gnu23`, which also exempts a
  non-variably-modified `typeof` operand, the controlling expression and
  the unselected associations; GNU `__typeof__` has the `typeof`
  exemption in every dialect (docs/AST.md, *Used external identifiers*).
  In JSON it is the program member `"usedExternals"` (absent when empty;
  the decoder refuses a list out of order or with a repeat), and every
  `--emit=json` and `--emit=typed-json` document has the capability
  `"used-externals"`: `"capabilities":["sizeof-erased-vm","used-externals"]`.
  `Link.link`, and `lean-cfront --run` with one file or several, now run a
  link check (`Link.checkUses`): a symbol some unit uses that no unit
  defines (an inline definition does not count), that the linked
  program's AST does not refer to, that is not weak, that no unit declares
  in system-header context and that is not a C standard library name
  (`Link.libraryNames`, from C23 Annex B) is an error, `link.error` `undefined reference to 'missing'`. GCC 14
  links all of these programs (its output keeps no reference); the
  frontend is deliberately stricter. A consumer with its own link check
  (lean-verified-c-compiler's, lvcc#807) can read the field instead of
  walking the AST; it does not list the functions the frontend calls on
  the program's behalf (`libatomic`, the libc functions of builtins)
  unless the program names them. `--run` with one file now records the
  declarations' provenance, which the check reads. `--emit=c` does not
  reproduce the uses the AST does not keep. The attributes (`attrs`) of a
  symbol that several C names share through `__asm__` labels, that none
  defines and none refers to, are now those of the names used in the
  sense of 6.9p5 (before, the entry's own), so that the check sees whether
  the use is weak.
- **Units on a header program, by construction** (#409; new, from the
  commit that fixes #409; `WellTyped` and the AST are unchanged).
  `LeanCFrontend.Ast.Tail` (`Ast.Tail`, `Ast.Program.extend`) and
  `LeanCFrontend.Check.Header` (both imported by `LeanCFrontend`):
  `HeaderOK t H S` (proved once, `headerOK_of_parts`), `checkTail`,
  `checkTailConsts`, the tail's chunks (`tailGlobalsFrom_step` and so
  on) and `wellTyped_extend` (`wellTyped_extend_of_globals` without
  `checkTailConsts`) give `WellTyped t (H.extend T)` from facts about the
  tail and lookups in `H`'s summary, never walking `H`'s declarations
  (the tail's typedefs read its type tables); `extends_extend`
  is `H ≤ H.extend T`. `LeanCFrontendEmbed.Header` (imported by
  `LeanCFrontendEmbed`): the command `c_header hdr := include_c "f" using
  "m"` (the constants `hdr` and `hdr.summary`, noncomputable) and the
  term `include_c "f" using "m" extending hdr` (the value
  `Embed.TailIncluded.toIncluded hdr.elaborated.program x`, only the tail
  in its literal; a unit that is not the header program extended, which
  is stricter than `checkExtends`, or that adds a thread-local or
  undefined weak symbol is frozen whole, with a warning that says why). Until #402 the unit's
  primary file name must have the same length as the header program's.
  On the FNV-1a unit on `<lean/lean.h>` the unit's kernel time is 0.85 s
  (was about 17 s), and its facts other than its chunks 0.02 s whatever
  the number of the header's declarations. docs/INTERFACE.md, *Units on a header program*;
  `tests/LeanCFrontendTests/KernelHeader.lean`; `tests/embed/run.sh`,
  section 12.

- **Pointers to character types of different signedness, accepted with a
  warning (#418; the AST is unchanged; docs/AST.md, *Conversions*;
  docs/DIALECTS.md).** For lvcc's WinQuake (`char *` assigned to a `byte
  *`, an `unsigned char *` as `sprintf`'s first argument), a conversion as
  if by assignment between pointers to two distinct types among `char`,
  `signed char` and `unsigned char`, with the same `const` and `volatile`
  qualifiers and neither `_Atomic`, which C17 6.5.16.1p1 forbids and
  which was `conv.incompatible-pointer`, is accepted in every dialect
  with the new warning `conv.char-pointer-sign` (GCC's -Wpointer-sign), in
  simple assignment, fixed parameters of prototyped calls, `return` and
  scalar initialisers (aggregate subobjects and static objects included;
  static initialisers are still checked as constant expressions). The
  conversion is the node the cast to the target type gives, `conv
  pointerToPointer e` with `fromCast`, so the program is the one with the
  cast written (typedef names included: `BP x = c;` for a pointer typedef
  `BP` is `BP x = (BP)c;`), and `--emit=c` prints the cast; so `fromCast`
  marks the conversion as a cast's, not as written in the source.
  `-fpermissive` is unchanged for the conversions that stay errors.
  `WellTyped` and the proofs are unchanged. GCC 14 also warns, where the frontend still
  refuses, about a change of qualifiers (`char *` to `const unsigned char
  *`, so `strlen(ubuf)`), other integer pointees (`int *` and `unsigned
  *`) and comparisons of such pointers; `?:` of them, pointers to
  pointers, arrays and functions, `_Generic` and composite types keep the
  C17 rules, as in GCC. A consumer that refuses warnings sees a new
  identifier; one that refuses `conv.incompatible-pointer` no longer sees
  it for these programs.

- **Block-scope declarations out of scope (#398, from lvcc; no format
  change, docs/AST.md, *Functions*).** A block-scope prototype stays out
  of later calls, which have the type visible where they are (#363, #369
  already typed them so; the program of #398 is accepted, as GCC 14
  accepts it): a test is added for each case, and the `--emit=c` output
  now calls a function through a cast to the call's type when it declares
  the function with another type (`((int (*)())f)(1, 2)` after `int f();`
  and `extern int f(int);` in a block, or after a later `int f(int);`),
  where it did not compile. With `-fpermissive`, an implicit declaration
  after such a declaration (`extern int h(char *);` in another block,
  then `h(1)`) declares that function, of type `int ()` where it is
  visible, as in GCC 14, or is `decl.conflicting-types` for an
  incompatible one (`double h(int)`); it was
  `unsupported.implicit-redeclaration`, which remains for GCC's built-in
  library functions (#413). A call `h(1)` of an object with linkage
  declared only in a block that has ended (`extern int (*h)(int);`) is a
  call through it, as GCC 14 compiles it without a diagnostic; it was
  `decl.implicit-function`. A parenthesised undeclared callee, `(g)(1)`,
  is `expr.undeclared`, as in GCC 14; with `-fpermissive` it was an
  implicit declaration. An implicit declaration now declares the name in
  its block only, as GCC 14 does (it was bound at file scope, so a
  block-scope prototype after it could leak into later calls, and `&h`
  after the block was accepted); a later call of `h` written alone
  declares it again there, without a warning, as GCC 14 does. In C23
  (`-fpermissive`), `--emit=c` calls a function without a prototype
  through the prototype of the promoted arguments' types.

- **Four initialiser and `--emit=c` fixes (#439, #440, #425, #444; no
  format change).** A GNU range initialiser in a block-scope `static`
  object's initialiser is a constant and no longer gets an automatic
  temporary, so `static int a[3] = { [0 ... 2] = 1 ? 7 : f() };` in a
  function is accepted, as GCC 14 accepts it (it was `init.not-constant`;
  a `constexpr` one still gets it, so `constexpr double` so is still
  refused, which GCC accepts). A string literal after `__extension__`, in any mix
  with parentheses, initialises a character array, as in GCC 14 (`char
  s[] = __extension__ "ab";` took the pointer path and was refused). In
  C23 with `-fpermissive`, `--emit=c` prints the type `int ()` without a
  prototype of an implicit declaration (and what `__typeof__` makes of it)
  as a typedef of the `__typeof__` of an implicit declaration that the
  output makes in a file-scope `sizeof`, `_Static_assert (sizeof (h ()),
  "...")`, since C23 has no declarator for it: it printed `int h();`,
  which is `int h(void)` in C23, so elaborating the output gave other
  declarations. Such output, like the original, needs `-fpermissive`.
  The implicitly declared function is one of the program's, compatible
  with `int ()`; when none can be (all have an `__asm__` label, internal
  linkage, or are GCC's built-in functions), the output declares one of
  its own, `__lcf_noproto_fn`, which elaborating it lists as one more
  declaration.
  A compound literal of array type stands for its list (GNU) when its
  type, completed by its own initialiser, is the object's but for
  qualifiers, those of the elements included, as in GCC 14: `(const
  int[2]){7, 8}` now initialises a static `int a[2]` member (it was
  refused), and `(int[]){7}` or `(const int[]){7}` no longer does (its
  type is `int[1]`; it was accepted, GCC refuses it). An array with
  automatic storage is not initialised from a compound literal at all
  (`init.array`, as in GCC 14; it was accepted), and a variably modified
  literal is not rewritten as its list (`expr.compound-literal-vla`).

- **Declarations and attributes as GCC 14 treats them (#389; in place in
  AST version 1, from the commit that makes it; docs/AST.md, *Builtins*,
  *Functions*, *Attributes*).** A library function a builtin call declared
  (`__builtin_strlen` before `size_t strlen(const char *);`, or a
  `libatomic` helper) and its later declaration are one `FunctionDecl`
  (they were two entities of one symbol and failed the checker); a later
  `asm` label renames it (the call calls the label, as in GCC), a later
  `static` declaration is `unsupported.builtin`, and an `asm` label on a
  `libatomic` helper's name is `unsupported.libatomic-name`. An old-style
  definition of one of GCC's built-in library functions as the first
  declaration (`int abs() { ... }`) warns as GCC does
  (`decl.builtin-mismatch`, new) and its parameters no longer bind the
  later prototypes (`int abs(int);` is accepted; the function keeps the
  definition's type). Programs GCC rejects are now rejected: C23
  attributes after a parenthesised declarator and in the other places GCC
  refuses (`int (g) [[gnu::unused]];`), and GNU attributes at the start of
  a block item not followed by `;`, which now begin a declaration
  (`__attribute__((unused(1))) f();`); x86-64-only attributes on a
  statement get the C23 argument checks on x86-64. `void f(...)` is
  accepted in the GNU dialects before C23 (and under `__extension__`), and
  `__builtin_va_start(ap, 0)` no longer warns.
- **A marker for a size expression `sizeof` drops, and the document's
  capabilities (#386; new in place in AST version 1, from the commit that
  makes it):** `sizeofType` and `alignofType` have a third field,
  `erasedVM : Bool` (in the AST and the typed source tree), set when the
  operand as written had a size expression of a variable length array
  declarator, or a `typeof` operand of variably modified type, that the
  AST does not keep: `sizeof(int (*)[++n])`, `sizeof(((int (*)[++n])0) ==
  0)`, `_Alignof(int (*)[++n])`, and an enclosing `sizeof` of a marked
  one (docs/AST.md, *Variably modified types*, *Size expressions the AST
  does not keep*, which also lists where a size expression is dropped
  with no node to mark and why C never evaluates it there). The value and
  meaning of the node are unchanged; `WellTyped` accepts either; code
  matching the constructors needs the extra argument. In JSON the node has
  `"erasedVM": true` when it is set (absent otherwise), and every
  `--emit=json` and `--emit=typed-json` document now has
  `"capabilities":["sizeof-erased-vm"]` after `"version":1`, so that a
  consumer can tell an unmarked node of a new document from one of an
  older document, which may have dropped a size expression. `formatVersion`
  stays 1; the decoder reads documents with and without the member.
  `--emit=c` does not keep the marker, and `--decode-json --emit=json`
  writes only the capabilities its input declared (`"capabilities":[]`
  for an older document).
- **`__alignof__` of an expression follows GCC 14 further** (#356; a change of
  meaning in place in AST version 1, from the commit that makes it;
  docs/AST.md, *Operators*, `alignofType`). The value of `__alignof__ e`,
  an `intConst` when it is not the alignment of `e`'s type, now looks
  through the indirections GCC folds: `__alignof__(*&a)` for `extern long
  a __attribute__((aligned(4)))` is 4, as `__alignof__(a)` is (it was 8),
  and through casts and pointer additions GCC strips (`*(char *)p` is 8
  for `long *p`; it was 1), and an indirection that does not fold has
  the alignment of what its pointer points to as GCC finds it. Function types and designators have GCC's
  function alignment, 4 on AArch64 (`Target.functionAlign`; it was 1), in
  `alignofType` nodes too, and the checker's `alignofValue` agrees. An
  rvalue has the alignment of an aligned type GCC gives its value: `(0,
  t)`, `-t`, `t = 1` and `t++` are 16 for `L16 t`, with `typedef long L16
  __attribute__((aligned(16)))` (they were 8), and so does a `va_arg` of
  an aligned type. A
  query whose value depends on GCC's folding in ways the AST does not
  record is rejected, `unsupported.alignof-expr`, and the new profile
  class `alignof-expr` (in `--reject=all`) gives those
  `profile.alignof-expr`; it rejects nothing else.
- **`FunctionDecl.noreturn` is the `noreturn` GCC applies** (#379; a
  change of meaning in place in AST version 1, from the commit that makes
  it; docs/AST.md, *Attributes*). It used to be set by every `_Noreturn`,
  `[[noreturn]]` and GNU `noreturn` the elaborator saw. A GNU `noreturn`
  that GCC 14 ignores no longer sets it: one after a conflicting attribute
  (`pure`, `const`, `returns_twice`, `warn_unused_result`, `malloc`,
  `alloc_size`, `alloc_align`) on the same or an earlier declaration, also
  the attribute GCC's built-in functions of 464 library names and 574
  `__builtin_` spellings carry (`abs`, `strlen`, `malloc`,
  `__builtin_abs`, ...: `Elab/BuiltinRivals.lean`), and one in a
  position where it appertains to a type (`int (__attribute__((noreturn))
  *f(void));`, `int f(void) [[gnu::noreturn]];`). One GCC honours and the
  frontend dropped now sets it (`int *__attribute__((noreturn)) f(void);`).
  A GNU `noreturn` on a built-in function first declared with a type whose
  matching with the built-in's GCC may or may not accept is
  `unsupported.attribute`. A consumer that refused these cases can rely on
  the flag. Wrong numbers of arguments of GNU attributes, which the
  frontend accepted (`noreturn(1)`), are now errors as in GCC 14
  (`attr.bad-argument`, #376), where GCC processes the attribute (not on
  a statement, nor among the specifiers of a declaration of only a tag,
  whose GNU attributes are now ignored silently, as GCC does), and so are
  the C23 attribute syntax errors GCC reports on any statement
  (`[[gnu::noreturn(1)]] return;`) and invalid `malloc` deallocators.
- **Qualified function types (#384; `FunctionDecl.typeQuals` is new):** a call
  through a pointer to a qualified function type (`typedef int FT(int);
  const FT *p; p(1)`, which C17 6.7.3p9 leaves undefined and GCC reads as
  `__attribute__((const))`, `volatile` as `noreturn`) used to fail the
  checker (`internal.check`); its callee is now converted
  (`pointerToPointer`) to the pointer to the unqualified function type,
  as `CallOK` requires, and the decay of a designator of such a type (`*p`,
  or a function declared `const FT f;`) is the decay to the unqualified
  type converted to the pointer to the qualified one. So a consumer sees
  qualified function types only as pointees, never in `CallOK`'s callee
  or a `functionDecay`. The conversions and typing follow GCC 14
  (docs/AST.md, *Qualified function types*): dropping the qualifiers is
  silent, adding them warns (`conv.qualified-function-pointer`), `?:`
  keeps the qualifiers both operands have, and `_Generic` and C23
  `typeof` drop them; `--emit=c` prints such a type as
  `const __typeof__(int (int))`. A function declared with a qualified
  function type (`extern const FT f; int f(int x) { ... }`), whose
  qualifiers the elaborator used to drop, records them, merged over its
  declarations, in the new field `FunctionDecl.typeQuals` (JSON
  `"typeQuals"`, optional, absent when none; `type` stays the unqualified
  function type), so that a consumer can refuse such a function. A
  consumer that ignores the field reads such a program as before.
- **Statement expressions that are lvalues (#392; the AST is unchanged):**
  `({ x; })`, `({ *p; })` and every other statement expression whose last
  expression statement is an lvalue used to fail the checker
  (`internal.check`). As in GCC 14, such a statement expression whose body
  is only that statement (null statements, pragmas and static assertions
  aside), whose lvalue (after GCC's folding of same-type casts, `+`,
  side-effect-free commas and constant conditions) is not of array or
  function type, not qualified or atomic (but for complex objects and
  `asm` operands) and has no compound literal or type declaration, is now
  that lvalue (`({ x; }) = 1`, `&({ x; })`, `({ s.f; }) = 1`): the AST has
  the lvalue itself, with no `stmtExpr` node. Every other's value is the
  lvalue's (decayed, unqualified, a volatile object read once, an atomic
  one loaded, a bit-field's value promoting as the field's), so a
  `stmtExpr` is always an rvalue, as `StmtExprValueOK` requires
  (docs/AST.md). The value of a statement expression whose last
  expression statement is followed by null statements, pragmas or static
  assertions (`({ x;; })`), which was `void`, is that statement's, as in
  GCC. A `void` one (`({ (void)f();; })`, as `--emit=c` writes a statement
  expression without a value) is an expression statement and the
  statement expression has no value, unless it may make a temporary (a
  structure or union rvalue), which then lives until the end of the
  enclosing full expression, as in GCC.
- **Breaking rename (#212):** the Lake package, the library, the module
  root and the namespace are now `LeanCFrontend`, and the test library is
  `LeanCFrontendTests`. Write `import LeanCFrontend`,
  `LeanCFrontend.elaborate` and so on. This undoes the clash with another
  library that also declares `namespace LeanCFrontend`. The repository, the
  CLI (`lean-cfront`), the `CFRONTEND_*` environment variables, the cache
  directories and the JSON format tag `cfrontend/ast` keep their names.
- **Erasing enumerated types (#374; new, the AST is unchanged):**
  `Ast.Program.eraseEnums` (`LeanCFrontend.Ast.EraseEnums`, light imports)
  replaces every complete enumerated type by its compatible integer type,
  everywhere a type occurs, for consumers without an enum table; an
  incomplete one stays, and so does one with underlying type `bool`
  (`_Bool` converts differently), and enumeration constants keep their values (with
  the compatible type where they had the enumerated type). `lean-cfront
  --emit=json --erase-enums` writes the erased program, checked. Proved:
  `Check.WellTyped.eraseEnums : WellTyped t p → EnumsErasable p →
  WellTyped t p.eraseEnums` (every complete enum's compatible type a valid
  integer kind), and that sizes and alignments are unchanged on every
  target. `--run --erase-enums` no longer reports undefined behaviour that
  only the identity of two enumerated types with the same compatible type
  shows, such as an incompatible call (docs/AST.md, *Erasing enumerated
  types*). `tests/eraseenums/run.sh` erases every
  program of the elaborator's and interpreter's corpora and checks that
  it is well typed, has the same static data and runs to the same report.
- **Static initialisers keep the condition of a folded conditional**
  (#367; a change of meaning in place in AST version 1, from the commit
  that makes it; docs/AST.md, *Static and thread storage*). A conditional
  with a constant condition in a static initialiser stays a conditional,
  `cond c sel null` (or `cond c null sel`): the selected arm, folded; the
  arm not evaluated (C17 6.5.15p4) a null pointer of its type, as before;
  and the condition, which used to be dropped (the selected arm alone when
  it had the conditional's type, otherwise with the condition `intConst 1`
  or `0`). A pointer condition is now kept as the pointer constant it is,
  its own conditions folded likewise (`static F p = &f ? f : 0;` keeps
  `&f`; so do `(void *)f`, `(F)1`, `(F)&obj` and `(F)(void *)0 ? 0 : f`, at
  file and block scope, in members and elements, under `toBool` and
  `pointerToInt`), so that a consumer walking the typed initialiser sees
  what the condition is built from and can refuse it; an arithmetic
  condition is `intConst 1` or `0` (`int`), its value. The one rule: a
  pointer constant the folding evaluates is kept where it is evaluated,
  and arithmetic it evaluates is replaced by its value wherever it is (an
  arithmetic scalar, a `ptrAdd` offset, an `intToPointer` operand, an
  arithmetic condition: the operands of `!`, `&&`, `||`, comparisons and
  casts there are not kept; the comma operator is refused in a static
  initialiser, as GCC refuses it). The expression as written, with what
  arithmetic was computed from, stays in the typed source tree's
  `Init.scalar` (`--emit=typed-json`). A kept condition on the address of
  a symbol only a later declaration makes an undefined weak one is
  `intConst 1` (its truth where the initialiser was, as for `_Bool`,
  `Elab.foldWeakInit`, repaired from the innermost condition out). A
  `nullptr_t` operand of `nullToPointer` is folded as a pointer constant,
  and one that is not constant (a `nullptr_t` object read, `(int *)n`) is
  `intConst 0` of type `nullptr_t` (which was an internal error before, also
  as a whole initialiser). An integer of pointer width computed from
  addresses whose value is an address (`pointerToInt` of the address
  written back, `Elab.addrSum`) keeps, around that address, the pointer
  conditions it was selected through (`long a = &x ? (long)&y : (long)&z;`
  is `pointerToInt` of `&x ? &y : (int *)0`), not its integer arithmetic.
  `--emit=c` prints a kept condition naming a weak symbol as its truth,
  `1` or `0`. `asm` immediates are unchanged (only the selected
  arm, as GCC places them by it). `--emit=c` prints the conditional (with
  one arm cast when both are null pointers, `(F)1 ? 0 : (F)0`). The JSON
  changes at these initialisers only (and the type table, with the
  condition's types); `flat`, the interpreter's results and the data GCC
  makes of `--emit=c` are unchanged. No `WellTyped` or checker change: the
  checker evaluates a pointer condition as it always has (`ptrVal`).
- **New light module `LeanCFrontend.Pinned.Types`** (#355; no change to
  any name, the manifest, the record or the outputs). It holds
  `Pinned.RootKind`, `Root`, `frontendRoot`, `Manifest` (with `root?`,
  `validName`, `validate`, its JSON form and `digest`), `Event` and
  `Record` (with their JSON forms and `firstDifference`), and
  `InternalCpp.FileQuery`, `unknownTimestamp`, `joinPath` and `dirOf`,
  and imports only `Target`, `Asm`, `Dialect`, `Profile`, the new
  `LeanCFrontend.MacroOption` (where `MacroOption` now is) and the JSON
  and SHA-256 utilities: no syntax tree, elaborator, lexer or
  preprocessor (`tests/LeanCFrontendTests/LightPinned.lean` checks the
  import closure). `LeanCFrontend.Pinned` and
  `Preprocess/Internal/State.lean` import it, and `LeanCFrontend.Options`
  imports `LeanCFrontend.MacroOption`, so existing imports keep working;
  a consumer that needs only these types can import
  `LeanCFrontend.Pinned.Types`. `InternalCpp.dirOf` is now defined by
  structural recursion over the path's characters (`dirOfGo`), with the
  same results, so `decide +kernel` evaluates it and `joinPath`.
- **More declarations are in scope in source order** (#347, the same
  family as #344; in place in version 1, from the commit that fixes it).
  The parts of a declarator (the attributes of its pointers, parentheses,
  name and function suffixes, and its array sizes) are typed in source
  order before its type is built, so `sizeof(char[sizeof(enum { N = 2
  })][N])` is 8, not 4, a pointer's `aligned` argument sees the constants
  declared before it and not a later size's, and the sizes after a
  function declarator's parameters keep their order. A run of attributes
  in declaration specifiers is processed where it ends
  (`__attribute__((aligned(N))) enum { N = 16 }` uses the outer `N`). An
  array of unknown size that a braced list completes (an object at file
  or block scope, automatic, static or constexpr, and a compound literal)
  is typed once, against an unbounded array, its length read from the
  result: the list is typed in source order (`{ sizeof(enum { N = 2 }),
  [N] = 9 }` has 3 elements, not 6), and not a second time (which was
  exponential in nested lists). The array is in scope in its own
  initialiser with its incomplete type (C11 6.2.1p7, 6.7.9p22), as in GCC
  (`static char a[] = { [sizeof a[0]] = 1 };` with an outer `int a[4]` has
  2 elements, not 5; `_Generic(&a, char (*)[3]: ...)` there selects the
  association), and with its declared alignment. So a reference to an
  automatic array in its own initialiser may have the array's incomplete
  type: `WellTyped`'s `varLocal` admits that view
  (`QualType.incompleteView`), as `varGlobal` already admitted any
  compatible type, and the checker and its soundness proof follow. A tag
  declared or defined in a `constexpr` object's initialiser is rejected
  (`decl.constexpr-tag-definition`), as GCC does. An `aligned` attribute
  on a typedef that lowers the alignment of a type stays unsupported
  (`unsupported.attribute`, #359), where GCC lowers it.
- **Block-scope `extern` of a hidden identifier** (#363, a regression
  from #184; no format change). A block-scope declaration with linkage of
  `x` where a local declaration hides the file-scope `x` (`int x = 5; int
  f(void) { int x = 3; { extern int x; return x; } }`) has external
  linkage (C17 6.2.2p4) and denotes the file-scope entity (6.2.2p2): its
  references are `VarRef.global "x"` with no `name`, as for a visible
  declaration, and it adds no entry to `globals`, `functions`,
  `sharedGlobals` or `sharedFunctions`. Such units failed with
  `internal.check` since #184. With the hidden declaration `static`, the
  unit is now rejected (`decl.linkage-conflict`, 6.2.2p7, as GCC does),
  and so is an `extern` declaration in the scope of a block-scope `static`
  object of the same name (6.7p3), which was accepted.
- **References have the type of the identifier in their scope** (#363
  review, #369; in place in version 1). The type of a reference to an
  object or function with linkage (`ExprNode.var (.global ..)`) is the
  identifier's type where it is made (C17 6.2.7p4): a block-scope
  `extern` declaration that completes an array or gives a prototype does
  so in its block only (`extern int a[]; void f(void) { { extern int
  a[4]; } sizeof a; }` is an error again, as in GCC), and one whose prior
  declaration is hidden or not visible has its own type. The entity's
  `type` stays the composite of all its declarations. Before, every
  reference after such a declaration had the composite type.
- **Declarations in `_Generic` and `__builtin_constant_p` stay in scope**
  (#344, a miscompile of defined C17; in place in version 1, from the
  commit that fixes it). A tag or an enumerator declared in an
  association that is not selected, in an association's type name, in the
  controlling expression or in the operand of `__builtin_constant_p` is in
  scope from its declaration on (C17 6.2.1p4, p7), as one in the operand
  of `sizeof` is: these used to be rolled back (`enum { N = 1 }; ...
  (void)_Generic(0, int: 0, default: sizeof(enum { N = 2 })); return N;`
  returned 1, not 2), and the association type names were typed before
  the controlling and selected expressions (`_Generic(0, int: N, enum { N
  = 2 }: 3)` was 2, not 1). Typing now goes in source order: the
  controlling expression, then each association, its type name and then
  its expression, selected or not (a `default` before an association with
  a type is typed as selected only when it is). So the composites,
  enumerations, functions and automatic objects those operands make are
  the program's, in the AST and its JSON (an automatic object as one in a
  `sizeof` operand is: listed in the function's `locals`, never
  initialised, with a generated name of typing's own, `y.s0`); their
  string literals and objects with static storage (compound literals,
  block-scope `static` and `extern` objects in statement expressions) stay
  in the typed source tree's `sourceOnly` storage, as before, and set no
  flag for code generation (a variable length array there does not make
  a computed `goto` unsupported; `Elab.State.discarding`), and the
  program's other generated names are unchanged; a second definition of such a tag
  in the same scope is now an error, as in GCC (`decl.redefinition`,
  `decl.redeclared`). Likewise, a compound literal that GCC takes as the
  braced list of an object's initialiser (`compoundAsList?`) keeps what its
  type name declares, in the same way (and when it declares nothing, it
  is rolled back as before). Lowering drops the unevaluated operands as before.
  No `WellTyped` or checker change.
- **The AST is no longer frozen** (decision 36, which replaces the freeze
  of #39 at 884c64b): every change, including new constructors and kinds
  and changes of meaning, is now made in place in version 1, and is
  listed here with the commit it starts at. Regenerate JSON documents
  with the commit you pin (docs/AST.md, *Versioning*).
- **New builtin node `Builtin.alloca` and profile class `alloca`** (#365;
  new in version 1, from the commit that adds them). `__builtin_alloca(n)`,
  `__builtin_alloca_with_align(n, a)` and
  `__builtin_alloca_with_align_and_max(n, a, m)` are the node `alloca align
  max` (`none none`, `some a` and `none`, `some a` and `some m`; `a` in
  bits, a power of two from 8 to 2^31, `m` in bytes, a hint), with the
  one operand `n` (`size_t`) and type `void *`; JSON
  `{"kind":"alloca"}`, then `"align":N` and `"max":N` when given. The
  object it allocates has indeterminate contents and lives until the
  enclosing **function** returns, not the block (docs/AST.md,
  *Builtins*). In the GNU dialects a call of `alloca` declared with
  external linkage with a type GCC 14 takes as its builtin's (`void
  *(size_t)`, glibc's declaration without its macro; one integer
  parameter as wide as `size_t` and a pointer result; or `void *()`), its
  callee through parentheses, `*` and `&`, is the same node with the
  spelling `alloca` (`--emit=c` prints `__builtin_alloca`), and so is a
  call of an implicitly declared `alloca` with `-fpermissive`; other uses
  of such a function, and a definition of one, are `unsupported.builtin`.
  A function `alloca` of another type (`int alloca(int)`) is an ordinary
  function, as in GCC. In the ISO dialects `alloca` stays an ordinary
  function. Before this commit the three builtins were
  `unsupported.builtin`, and a call of a declared `alloca` was an
  ordinary call of the external `alloca` in every dialect (which glibc
  does not define); in the GNU dialects such a call of a builtin-typed
  `alloca` is now the node, or `unsupported.builtin`. A `match` on
  `Builtin` or `ProfileFeature` needs the new case. `--reject=alloca`
  (in `--reject=all`) rejects every such call, and `__has_builtin` is 0
  for the three builtins under it (1 otherwise, so the feature-query table
  and the features header, and so pinned records' query digests, change).
- **New profile classes, `nested-tag-body` and `array-self-init`**
  (stopgaps for #347; new, from the commit that adds them). A consumer
  that cannot rely on the scope order of tag bodies in the positions the
  elaborator still gets wrong (adjacent array dimensions, `aligned`
  arguments, atomic builtins, C23's discarded `va_start` operand,
  initialisers of arrays of unknown size: docs/INTERFACE.md,
  *Elaboration profiles*) rejects them with `--reject=nested-tag-body`,
  and an array of unknown size whose designators name it with
  `--reject=array-self-init`. `--reject=all` now includes both, and a
  `match` on `ProfileFeature` needs the new cases. Nothing changes
  without the profiles.
  Since #347, `nested-tag-body` rejects only the atomic builtins' arguments
  and `va_start`'s later operands, and `array-self-init` rejects nothing
  (the class still parses).
- **`aligned` may lower an object's alignment, `mode` applies in type
  names, and `__builtin_types_compatible_p` ignores array element
  qualifiers** (#350, #351, #352; in place in AST version 1, from the
  commit that makes them; docs/AST.md, *Objects*, *Attributes*).
  An object's `align` (`GlobalVar`, `LocalVar`) may now be below its
  type's alignment, as GCC 14 gives it on x86-64 and AArch64: `long a
  __attribute__((aligned(4)));` has `align` 4 (before, 8), unless another
  declaration of it has no `aligned` attribute or the type was incomplete
  at the one that has it; `__alignof__ a` folds to that alignment, and the
  `--emit=c` output spells it. A `mode` attribute in a type name (casts,
  `sizeof`, `_Alignof`, compound literals, `_Generic` associations,
  `typeof`) now gives the type it gives in a declaration, applied to the
  type it annotates (a C23 `[[gnu::mode]]` after the specifiers to their
  type, also in declarations), so those nodes'
  types change (`sizeof(int __attribute__((mode(QI))))` is a
  `sizeofType` of `signed char`, value 1); `--reject=mode` rejects it
  there too. `__builtin_types_compatible_p` now compares its types
  without `_Atomic` and without the qualifiers of array elements at every
  level, so `typesCompatible` nodes may have the value 1 where they had 0
  (`const int[3]` against `int[3]`; `const int *` against `int *` stays
  0). The JSON format is unchanged; only these values and types change.
- **A null pointer constant converts by `nullToPointer` wherever it
  converts to another pointer type** (#327; in place in AST version 1,
  from the commit that makes it; docs/AST.md, *Conversions*). In a
  comparison with a pointer and as an arm of a conditional with a pointer
  arm, the constant converts to the other operand's type, and that operand
  is not converted; a cast of one to a pointer type is a `nullToPointer`
  cast; and so is the conversion as if by assignment to a differently
  qualified `void *`. Before, these were `pointerToPointer`, and
  `(void *)0 == p`, for a function pointer `p`, converted `p` to `void *`,
  a conversion C17 does not have. The JSON changes at these conversions'
  kinds only; diagnostics are unchanged.
- **The truth and comparisons of pointer constants in static
  initialisers, and integer folds of pointer values** (#332, #333, #334;
  a change of meaning in place in version 1,
  from the commit that makes it; docs/AST.md, *Static and thread
  storage*). One rule (`Elab.ptrTruthE`, `Elab.ptrCompare`) folds the
  truth of a pointer constant (`(_Bool)p`, `!p`, `&&`, `||`, `?:`) and
  the comparison of two, wherever a static initialiser has them: nested
  in arithmetic, in members, elements and bit-fields, in the condition of
  a pointer constant. It
  folds what the frontend knows, to GCC's values: an address in its
  object or just past its end, not of an undefined weak symbol, is not
  null; two addresses in one object compare as their offsets; the
  addresses of two objects at the same offset differ. Comparisons with a
  null pointer, of addresses in one object, of different objects
  (`static int x = (p == 0);` with `p` an address constant) were
  `init.not-constant` and are now folded, to an integer constant (#332).
  An address outside its object (`int x = (_Bool)(a - 1);`, which was
  folded to 1 unchecked, #333), an ordered comparison of pointers into
  different objects, two addresses that may be equal (one just past the
  end of an object and another's start, an alias, two string literals
  that may share storage) are `init.not-constant`. A `_Bool` object's own
  conversion (#68) is unchanged: it keeps its pointer, whose arithmetic is
  the consumer's to check (`_Bool b = (_Bool)(a - 1);` is still accepted,
  with GCC's value 1), and only an undefined weak symbol is refused. The
  pointer arithmetic on a folded pointer's path is
  checked at each step against the array it points into (a row of an
  array of arrays, an array member, an object as an array of one;
  `Elab.ptrEval`, 6.5.6p8), through integer round trips and in an integer
  bit-field's value too, and arithmetic on a
  null or integer-valued pointer must add nothing: `(int)((char *)0 + 5)`
  and `(int)((a - 1) ? (void *)1 : (void *)0)` are `init.not-constant`
  (#334), as are `int a[2][2]; int x = a[0] + 3 != 0;` and the ordered
  comparison of elements of two rows (`a[0] < a[1]`, 6.5.8p5). A pointer
  converted from an address converted to an integer at an offset from it
  (`(int *)((long)a + 4)`, not an address constant, 6.6p9) is kept in a
  pointer object, as before, but folds and a `_Bool` object's own
  conversion refuse it, as GCC does. An overflow of an integer on a pointer constant's path
  (`(int)(void *)(INT_MAX + 1)`) is now warned about (`const.overflow`),
  as in arithmetic. The checker is unchanged: what is newly folded is an
  integer constant.
- **Members have the range of their declaration** (decision 36; a new
  member in place in version 1, from the commit that adds it;
  docs/AST.md, *The composite table*). `Member.declRange : Option
  SrcRange` (in JSON, the optional `"declRange":[P,P]` of a member, after
  `gnuAligned`; absent means none) is the member declaration it comes
  from, from its first specifier to its `;`: the members of one
  declaration share it (`int a, b;`), and an anonymous structure or union
  member has its own. A structure, union or enum defined inside a member's
  declaration (`struct outer { struct inner *p; struct inner { int a; }
  in; };`) has its `defRange` inside that member's range, by `offset`
  within one translation unit (not by line and column, which a macro
  expansion can share, nor across linked units), so that a
  nested definition can be placed in the member list of the composite
  around it; a declaration that declares no member (`struct inner { int a;
  };` alone, which declares nothing) has no range. Typing sets it, from the
  tokens it has (`Elab.DeclSource`; none without them, as `scopeStart`, and in the structures the frontend
  declares itself, such as `__va_list_tag`);
  the typed source tree's composites are the AST's, so it is in
  `--emit=typed-json` too. Every program with a structure or union now
  has these members in its JSON; nothing else changes, and no diagnostic.
  No `WellTyped` or checker change (ranges are unconstrained);
  `Check.Member.same` compares it.
- **Typed source tree: initialisers as written** (milestone 18; in place
  in typed source tree version 1, from the commit that makes it;
  docs/AST.md, *The typed source tree*, *Lowering*). The AST and its JSON
  are unchanged. An initialiser of the tree, automatic (`compoundLit`,
  `initObject`) and static (`StaticObjInit.init`, now a
  `TypedSource.Init`) alike, is kept as written: a braced list is
  `Init.list`, its items in order, each with its designators as written
  (`member`, and `index` and `range` with their typed index expressions
  and values), the subobject typing resolved it to (`path`), its
  initialiser and what lowering makes of it (`InitItem.use`, an
  `ItemUse`: `live`; `overridden`, when later items override all of it;
  or `noop`, empty braces for a static object's flexible array member,
  which initialise and override nothing); the items later ones override
  are kept. Braces, a list's and empty ones, have their position and
  span (`Init.list items loc span`, `Init.empty key loc span`). A GNU
  compound literal as an object's initialiser (`T s = (T){ .x = 1 };`) is
  `Init.compound` (the literal's type name as written, its position and
  span, and its list). A static
  scalar is `Init.scalar` (the expression, the folded value and the
  pointer constant), unless overridden. Lowering resolves each
  initialiser (`TypedSource/Resolve.lean`), lowering no expression a
  later item overrides; a static one in one pass over its items when no
  part of it is initialised twice (`Init.lowerDirect`); typing still
  resolves it too and reports every diagnostic. Gone: the kinds `array`, `struct` and `union` of `Init`,
  and the `StaticInit` of `StaticObjInit` (`StaticInit` is now lowering's
  resolved form only, which `constexpr` folding also uses). In
  `--emit=typed-json`: the initialiser kinds `scalar` (`e`, `value`,
  `pointer` when present, `key`), `list` (`loc`, `span`, `items`, each
  with `designators`, `path`, `init`, and `overridden` or `noop` only
  when true) and `compound` (`type`, `loc`, `span`, `init`), `empty` has
  `loc` and `span` after `key`, and a
  `globalInits` entry's `init` is an initialiser object; the kinds
  `array`, `struct`, `union` and `zero` are gone. A block-scope `static`
  object without an initialiser has the initialiser `none` (it was
  `zero`).
- **Lowering ends `main` with `return 0`** (milestone 18; in place in
  typed source tree version 1, from the commit that makes it; docs/AST.md,
  *The typed source tree*, *Lowering*). The typed source tree no longer
  has the `return 0` that ends the body of `main` returning `int` (C11
  5.1.2.2.3), which the source does not write: lowering adds it. A
  function body has the new field `start` (in `--emit=typed-json`, the
  required member `start`, a position, after `body`), the position of the
  definition's first token, which is that `return`'s and its constant's.
  The AST and its JSON are unchanged. A function body also has `ret` (in
  `--emit=typed-json`, the required member `ret`, a type, after `start`),
  the return type as the definition declares it, which decides that
  `return`: `enum E main(void) {}` after `int main(void);` has none, as
  before. A declaration (`LocalDecl`) has `vmScope` (written only when
  true), set when it begins the scope of a variably modified object that
  is not a variable length array, which lowering marks `vmDecl`. One
  diagnostic change: an automatic `constexpr` object of variably modified
  type is an error, `decl.constexpr-variably-modified` (C23 6.7.1, as GCC
  rejects it), and a jump into its scope is `stmt.jump-into-vm-scope`
  (before, it was accepted, and a jump into its scope gave
  `internal.check`); and a `goto` after one in a statement expression is
  warned of at its own position.
- **No `expansion` lowering of a builtin call** (milestone 18; in place
  in typed source tree version 1, from the commit that makes it;
  docs/AST.md, *The typed source tree*). `BuiltinLowering` no longer has
  `expansion` (in `--emit=typed-json`, the `lowering` kind `expansion`,
  which the typed decoder now rejects): typing never made it, as
  `__builtin_expect`'s first argument converts to `long` as itself or
  through one conversion, which are `arg`. The AST and its JSON are
  unchanged.
- **Lowering frees variable length arrays and marks variably modified
  declarations** (milestone 18; in place in typed source tree version 1,
  from the commit that makes it; docs/AST.md, *The typed source tree*,
  *Lowering*). The typed source tree no longer has the statements
  `vlaFree`, `vlaExit` and `vmDecl` (in `--emit=typed-json`, the kinds
  `vlaFree`, `vlaExit` and `vmDecl`, which the typed decoder now
  rejects): lowering ends each body that allocates variable length arrays
  with their `vlaFree`, wraps each `goto`, `break`, `continue` and
  `return` that leaves their scope in its `vlaExit`, and makes a `vmDecl`
  of the `declare` of each declared automatic object of variably
  modified type that is not a variable length array. The AST and its
  JSON are unchanged. One diagnostic change: a `goto` that leaves the
  scope of variable length arrays is now checked for jumping past an
  initialisation (`stmt.jump-past-init`), and the warnings of the `goto`s
  after it in the function are at their own positions (before, typing
  checked the tree after it had wrapped such a `goto` in its `vlaExit`,
  so that it skipped it, and the later `goto`s took the positions of the
  ones before them; `tests/cli/jumps_vla.c`).
- **Typing gives the declarations their scopes and provenance** (#305,
  decision 71b; in place in version 1, from the commit that makes it;
  docs/AST.md, *The typed source tree*). `DeclLoc.scopeStart`,
  `scopeEnd` and `provenance` are now set by typing as it declares each
  declaration, from the tokens the tree was parsed from and the
  preprocessor's record (`Elab.DeclSource`, made by
  `Frontend.declSource`), instead of by passes over the finished tree
  that found each identifier's token again by its offset
  (`annotateScopes`, `annotateScopesTyped`, `annotateProvenance` and
  `annotateProvenanceTyped`, which are gone); `lower` copies them. The
  AST and its JSON are unchanged, byte for byte, but for a bug fix in one
  construct the passes missed: a declaration in a statement expression in
  an old-style definition's parameter declarations (`int f(a) int a[({
  static int s; 1; })]; { ... }`) wrongly had no `scopeStart` and
  `scopeEnd`, because the passes never read those declarations; it now
  has them (its declarator's last token, and the statement expression's
  `}`). The typed source tree's `sourceOnly` declarations, which the
  passes did not visit, now have them too (in `--emit=typed-json`).
  `Elab.typeFull`, `typeTranslationUnit`, `elaborateFull` and `elaborate`
  take an optional `DeclSource` (by default none, which gives no scopes
  or provenance, as before): code that called `Elab.elaborate` and then
  `annotateProvenance toks origins` passes `declSource toks origins`
  instead. No `WellTyped` change.
- **Initialiser values are evaluated at their own steps** (#233, #178,
  decision 56; a change of meaning in place in version 1, from the commit
  that makes it; no new constructor or member; docs/AST.md,
  *Initialisers*). The `__initv.N` temporaries are gone: a value after the
  first step of an automatic object's initialiser that names the object
  is no longer evaluated first, into a temporary with an `init` statement
  of its own before the object's, but stays in its step. Each step's
  value is evaluated at that step, after the steps before it, the steps
  being performed in array order (initialiser-list order) as before. So
  `int a[2] = { 1, a[0] };` leaves `a[1]` as 1 (the value used to be read
  before any store, an indeterminate read), and `int a[3] = { [0] = 1,
  [2] = (a[1] = 9, 2) };` leaves `a[1]` as 9 (was 0), as GCC 11 and 15 do
  at -O0 whenever the step order is layout order and the object is not
  volatile (GCC evaluates a volatile object's values before its stores).
  `--emit=c` prints the steps of an object with a `const` part as a
  braced initialiser, whose order GCC chooses: where a value reads or
  writes the object, the output can then behave otherwise (docs/AST.md,
  *Statements and automatic initialisers*). A GNU range's value that
  reads an object is now held in a `__range.N` temporary too, as one with
  side effects was, so that the range evaluates it once. A function's `locals`,
  its blocks' and a `for` statement's `ForInit.decl` objects no longer
  list the temporaries, and the temporaries typing names after one in
  the same translation unit (`__range.N`, `__stmt_expr_value.N`, ...) and
  the objects' indices are numbered without it. The typed source tree's
  `Stmt.initObject` loses `temps` (in the JSON, the optional member
  `temps`, which the typed decoder now rejects). The interpreter
  (docs/INTERP.md) evaluates the values of an automatic object's and a
  compound literal's steps in that one order, instead of exploring their
  orders: `int i = 0, a[2] = { i++, i++ };` gives `{ 0, 1 }` only. This is
  the one deliberate exception to milestone 18's byte-identical AST
  (PLAN.md); the staged oracle is re-recorded for the programs it changes.
- **Objects that could not be declared `register`** (#285, for
  lean-verified-c-compiler's c17-140; in place in version 1, from the
  commit that fixes #285; docs/AST.md, *Function bodies*). New:
  `LocalVar.notRegisterable : Bool` (default `false`), for parameters and
  locals, in the AST and the typed source tree alike (which share
  `LocalVar`). It is true when the source takes the object's address (`&`,
  or an array's decay, a subscript included, of the object or a part of
  it: through members, `__real__`/`__imag__`, generic selections and
  statement-expression results; a compound literal is its own object) in
  any operand, evaluated or not (`sizeof`, `_Alignof`, `typeof`,
  `__builtin_constant_p`, a generic selection's controlling expression and
  every association, integer constant expressions that fold away, a later
  parameter's declarator), or when its declaration has an alignment
  specifier, `_Alignas(0)` included. So C17 6.3.2.1p2's "could have been
  declared with the `register` storage class" is `!notRegisterable` for
  an object not declared `register`. JSON: the optional
  `"notRegisterable":true` on a local, last, omitted when false (the
  decoder rejects `false`), in both encodings and schemas, so older
  documents decode as before; the output of a program changes wherever
  the flag is set. A structure literal of `LocalVar` is unaffected.
  `WellTyped` change: an explicit register variable (`asmRegister`) is
  never `notRegisterable` (`regVarOKB`). Newly rejected, as GCC rejects
  them: `&` of a member of a `register` object (`&s.m`), `&` of a
  `register` parameter in a later parameter's declarator (prototype or
  K&R), both `expr.register-address`, and an alignment specifier on a
  `register` declaration (`decl.alignas-register`, new; C11 6.7.5p2).
  `--emit=c` does not print the flag (*Idempotence*).
- **`notRegisterable` from memory `asm` operands** (#312, for
  lean-verified-c-compiler's c17-148; docs/AST.md, *Function bodies*).
  An `asm` operand whose constraint allows memory only (`"m"` inputs,
  `"=m"` and `"+m"` outputs) sets `LocalVar.notRegisterable` of the
  object it designates (through members, `__real__`/`__imag__` and
  statement-expression results, as `&` does), in an `asm` evaluated or
  not: one in an unevaluated statement expression (under `sizeof`,
  `_Alignof`, `typeof`, `__builtin_constant_p`, a generic selection, or
  in an integer constant expression that folds away) set nothing before.
  A constraint that allows a register too (`"rm"`, `"=rm"`) does not set
  it by itself, as GCC accepts such an operand of a `register` object,
  but evaluating the operand still can (`"rm" (a)` of a local array `a`
  decays it, which sets it). Newly rejected, as GCC rejects it: a
  memory-only operand that is a part of a complex `register` object
  (`"=m" (__real__ z)`, `expr.register-address`). Still accepted, which
  GCC rejects (#319): a memory-only operand that is an element of a
  `register` array (`"=m" (a[0])`), and an `asm` operand that decays a
  `register` array (`"rm" (a)`).
- **The minimal `<math.h>`** (#296; docs/PREPROCESSING.md, *The
  frontend's headers*). New: the setting `minimalMath` (`Options` and
  `Env.minimalMath`, the environment's JSON member `"minimalMath"`, the
  manifest member `"minimalMath":true`, the CLI's `--minimal-math`)
  serves a minimal `<math.h>` in place of the frontend's (a header set of
  its own, `Headers.headersFor true`, in its own directory beside the full
  set's, whose name and bytes do not change; `lean-cfront-embed headers
  --minimal-math --out DIR` writes the pinned root's) and predefines
  `__LEAN_C_FRONTEND_MINIMAL_MATH__` (1): glibc's, with only `isnan` and
  `signbit` redefined, each a generic selection of a `static inline`
  function (`__lean_cfront_isnan{f,,l}`, `__lean_cfront_signbit{f,,l}`)
  that reads the argument's bits through a union, with no pragma, no
  builtin and no floating-point operation, correct for `float`, `double`
  and `long double` (binary64, x87 extended, binary128). Every other
  macro is glibc's: `fpclassify`, `isfinite`, `isinf`, `isnormal` call
  glibc's functions (external calls; the interpreter reports them as
  `unsupported external-call`), and the comparison macros are GCC
  builtins the frontend rejects (`unsupported.builtin`). In the
  interpreter `isnan` and `signbit` run on NaNs too: a NaN's payload
  bytes read as the NaN computed (#306, decision 68a). The setting is part of the manifest's
  canonical form and digest only when on (manifests without it keep their
  digests), and of its predefined-macro set, so a record says which
  `<math.h>` it used. `lean.h` with `-DNDEBUG` under lean-ffi-proofs'
  profile and the setting elaborates, and its frozen AST has no FENV
  pragma, no pragma in a function body and no `__builtin_inf*`
  (`tests/headers/minimal-math.sh`, `tests/embed/run.sh` section 11). The
  default `<math.h>` is unchanged.
- **The predefined-macro set of a manifest** (#279; the record has a new
  optional member, in place in version 1, from the commit that fixes
  #279; docs/INTERFACE.md, *The predefined macros*). New:
  `lake exe lean-cfront-embed predefines M.json` prints the macros that
  every unit of the manifest elaborates under, read from the built-in
  preprocessor's own table (target, dialect, `reject` and the manifest's
  `-D`/`-U` applied in order, before any `-include` file): one `#define`
  line each, sorted by name, then one `#undef` line for each standard
  macro name (and each `-U` name) that the set lacks, which a compiler
  may keep under `-undef`. From Lean, `Pinned.Manifest.predefines` and
  `Env.predefines` (and `…Digest`, the SHA-256 of the text). The text is
  checked to read back as the same set; one that does not (a trigraph in
  a `-D` of a dialect with trigraphs, a `-D` ending in `\`), or a
  malformed `-D`, gives no set, and the units of such a manifest are
  refused (`pinned.predefines`, or the preprocessor's error). A C
  compiler run with `-undef` and the set as an `-include` file starts from
  exactly the set's definitions (checked with the Lean toolchain's Clang),
  or a consumer compares the set with `clang -dM -E` at its own flags.
  Records now have `"predefines":H` after `main`
  (`Record.predefines : Option String`), the set's digest, so a frontend
  that predefines otherwise for the manifest is a `pinned.drift`, and
  `check`'s digest has the live set's digest (`check --text` prints what
  it hashes). Records written before it have no such member: they are
  read and accepted as before (compared without it), and `update` adds
  it; a frontend from before #279 refuses a record with it. The literals
  of `include_c` and `inline_c` change (the record in them has the field).
- **Labels as values** (#229, decision 57; in place in version 1, from
  the commit that fixes #229; docs/AST.md, *Labels as values*). New: the
  expression `ExprNode.labelAddr function label` (GNU `&&label`, of type
  `void *`; JSON `{"kind":"labelAddr",...,"function":S,"label":S}`), the
  statement `Stmt.computedGoto target` (`goto *e;`, `target` converted to
  `void *`; JSON `{"kind":"computedGoto","target":E}`) and the data item
  `DataItem.labelAddr function label` (pointer-sized; JSON
  `{"kind":"labelAddr","function":S,"label":S}`), in the AST and the typed
  source tree alike. `function` is the symbol of the function the label is
  in. A block-scope static whose initialiser takes a label's address has
  `GlobalVar.labelOwner` (JSON `"labelOwner":S`, omitted otherwise), the C
  name of the function definition that declares it. A consumer that matches the kinds exhaustively must handle them;
  programs that do not use the extension are unchanged. The interpreter
  makes label addresses allocations of their own (`docs/INTERP.md`,
  *Labels as values*), with the UB reasons `computed-goto-target` and
  `computed-goto-function`. Lua's `lvm.c` is now
  elaborated with its jump table (`tests/realcode/run.sh` no longer
  passes `-DLUA_USE_JUMPTABLE=0`).
- **Generated libatomic calls are flagged** (#228, decision 58; in place
  in version 1, from the commit that fixes #228; docs/AST.md, *Calls the
  lowering generates*). Breaking: `ExprNode.call` (and the typed source
  tree's `TypedSource.ExprNode.call`) has a new required last field
  `generated : Bool`, with no default, so every match on `.call` needs one
  more argument. It is true exactly for the calls of `__atomic_load`,
  `__atomic_store`, `__atomic_exchange` and `__atomic_compare_exchange`
  that the lowering of an atomic operation makes (`Ast.generatedHelpers`);
  a call the program writes, even of the same symbol through an `asm`
  label, is false. New: `Program.helperSites` (`Ast.HelperSite`: the
  function's symbol, the helper and the call's position; the bodies of
  `functions` and `sharedFunctions`). JSON: the
  optional `"generated":true` on a `call` node, in both encodings, omitted
  when false, so older documents decode as before and the output of a
  program without such calls is unchanged. `WellTyped` change: a generated
  call must be a direct call of one of the four helpers (or of one as the
  linker renames an internal symbol, `h@N`; through a pointer conversion
  only from a declaration without a prototype) with that helper's type
  (`ExprWT.call`'s new premise `GeneratedCallOK`); the condition is
  also the `Bool` `Check.generatedCallOK`. `--emit=c` erases the flag (and
  so does the normalisation of *Idempotence*). The interpreter treats a
  flagged call as any other.
- **The widths of `bits` integer kinds outside the type table are
  encoded** (#276; in place in version 1, from the commit that fixes #276;
  docs/AST.md, *Types* and *The tables*). New optional JSON members
  `EnumInfo`'s `"compatibleWidth":N` and `StringData`'s `"elemWidth":N`,
  after `compatible` and `elem`, written only when the kind is
  `IntKind.bits` (whose name the encoder writes as its carrier's, as in
  the type table's `width`). Before, such a kind decoded as its carrier
  (`.bits false 40` as `.ulong`), so two programs could have the same
  encoding, and `Pinned.sameProgram`, `sameElaborated` and
  `Pinned.checked` could accept an elaboration that differed only in such
  a width; they now report `pinned.equivalence`. `sameProgram` also
  compares the embedder builtins with `BEq`, as their encoding spells no
  `bits` type. `encodeChecked` (and `--emit=json`, as
  `internal.json-width`) refuses a `bits` kind of a width the decoder
  refuses, which a program built in Lean may have. Documents written
  before decode as before; no output
  changes for a program without such a kind. No `WellTyped` change.
- **Block-scope scope ends and per-member alignment specifiers** (#117;
  in place in version 1, from the commit that fixes #117; docs/AST.md,
  *Objects* and *The composite table*). New: `DeclLoc.scopeStart` and
  `DeclLoc.scopeEnd : Option SrcPos` (JSON `"scopeStart":P`,
  `"scopeEnd":P`, omitted when none): the last token of the declarator
  that declares the identifier, after which its scope begins (C11
  6.2.1p7), and, for a block-scope declaration, the last token of the
  innermost block containing it, where the scope ends (6.2.1p4): a
  reference with `loc.offset` above `scopeStart.offset` and at most
  `scopeEnd.offset` is in its scope, so after a block whose `extern`
  redeclares a file-scope object, a reference resolves to the file-scope
  declarations again. An implicit declaration of a function has neither
  (its binding is at file scope, as in GCC). The entry points set it from the tokens and the
  syntax tree (`annotateScopes`, after `annotateProvenance`; since the
  staged split, `annotateScopesTyped` on the typed source tree, at the end
  of typing; since #305, typing itself, as it declares each declaration); `lean-cfront`
  sets it for every output. None at file scope, and in a program from
  `Elab.elaborate` alone. New: `Member.alignas` and `Member.gnuAligned :
  Option Nat` (JSON `"alignas":N`, `"gnuAligned":N`, omitted when none),
  each member's own `_Alignas` and `aligned` specifiers, as `DeclLoc`'s
  for objects (#111), apart from `Member.align`; GNU `aligned` and
  `packed` written before an anonymous structure or union member are
  ignored, as GCC ignores them (they were applied to its layout before:
  a layout fix). The JSON decoder rejects a `scopeStart` or `scopeEnd`
  with line or column 0, on an implicit declaration or out of order, a
  `scopeEnd` at file scope, a member's specifier above its `align` or not
  a power of 2, an `alignas` below the alignment of the member's type
  (C11 6.7.5p4), and `alignas` on a bit-field. Documents written before decode as before. No `WellTyped`
  change.
- **A host crash under `--cpp=external` is `cpp.failed`, even after a
  located error** (#237; from the commit that fixes #237;
  docs/PREPROCESSING.md, *Diagnostics from the host*). When the host exits
  nonzero and its standard error has a crash notice (GCC's
  `FILE:LINE: confused by earlier errors, bailing out`, an `internal
  compiler error`, a pass killed by a signal, Clang's `PLEASE submit a bug
  report`, each where the rules for diagnostics place a severity word), or
  its status is that of a process killed by a signal (129 to 192), or GCC
  exits with status 4, a `cpp.failed` error (quoting the crash line, if
  any) now follows the source diagnostics. Before, a located source error
  hid the crash, and the run read as an ordinary rejection. No AST, JSON or
  `WellTyped` change.
- **Static initialisers for flexible array members** (#214; in place in
  version 1, from the commit that fixes #214; docs/AST.md, *Static and
  thread storage*). New: the field `GlobalInit.flexCount : Nat` (default
  0; JSON `"flexCount":N`, omitted when 0, so older documents decode as
  before). When it is nonzero the object is a structure whose flexible
  array member a GNU static initialiser gives `flexCount` elements:
  `typed`'s last member entry is an `array` or `string` of that length,
  and `flat` covers the extent, `sizeof` plus `flexCount` element sizes,
  as the symbol GCC emits does. A core must allocate the extent, not
  `sizeof`. `WellTyped` change: `GlobalWT.init` now requires
  `GlobalInitAgrees`, which is the old `InitAgrees` when `flexCount = 0`
  and the new `FlexInitAgrees` otherwise (with `flexMember?`), which also
  bounds the extent by the largest `ptrdiff_t` (the JSON decoder rejects a
  larger `flexCount` or extent); the checker (`globalInitAgreesB`, with
  `flexInitAgreesB` comparing contents without sorting) and its soundness
  proof follow. Empty braces after an initialiser of the member override
  nothing, as in GCC.
  `--emit=data` and the `--emit=summary` object line give the extent.
  New diagnostics: `init.flexible-member` (ISO dialects) and
  `init.flexible-nonstatic` (automatic objects); the nested forms are
  `unsupported.flexible-init`.
- **`return` of a void expression** (#231; from the commit that fixes
  #231; docs/AST.md, *Statements*). In a function returning `void`,
  `return e;` with `e` of type `void` is now accepted in the GNU dialects,
  in system headers and under `__extension__`, as `block [] [expr e, ret
  none]`; it is still `stmt.return-value` in the ISO dialects (as with
  GCC's `-pedantic-errors`; the frontend has no `-Wpedantic` warnings), and
  for a non-void `e` everywhere. No AST, JSON or `WellTyped` change.
- **`<math.h>` builtins with nodes** (#230; in place in version 1, from
  the commit that fixes #230; docs/AST.md, *Builtins*). New: the
  constructors `Builtin.toIntegral (op : IntegralOp)`, with `IntegralOp`
  (`floor`, `ceil`, `trunc`, `round`, `rint`), JSON
  `{"kind":"toIntegral","op":"floor"|"ceil"|"trunc"|"round"|"rint"}`, and
  `Builtin.copysign`, JSON `{"kind":"copysign"}` (the schema has both), for
  `__builtin_floor`, `__builtin_ceil`, `__builtin_trunc`,
  `__builtin_round`, `__builtin_rint` and `__builtin_copysign` and their
  `f` and `l` variants. Changed: `Builtin.fabs` is now of every real
  floating type, for `__builtin_fabsf` and `__builtin_fabsl` too (was
  `double` only). The operands and the result of each have the type of
  the spelling's suffix (`BuiltinOK`, a `WellTyped` change); the roundings
  are floating-point operations (`Builtin.floatingOp`), with the
  `fenvAccess` flag in the scope of `FENV_ACCESS ON`. They are nodes, not
  calls of libm, so that a backend may expand them inline (glibc's libm
  defines `floor` with `__builtin_floor`). `__has_builtin` is 1 for them
  (the `l` forms where `long double` values are accepted), with both
  preprocessors. `Ast.mathBuiltin?` and `Ast.mathBuiltinNames` give the
  spellings.
- **The primary source in the value** (#220; no change to the manifest or
  the record, whose digests stay valid; the literal of every `include_c`
  changes). `Embed.Included` has a fourth field, `source : ByteArray`: the
  primary source exactly as elaborated, for `include_c` the primary
  file's bytes (whose SHA-256 is the record's first read), for `inline_c`
  the unit's bytes as written in the Lean file. It is frozen as a byte
  array literal, which the kernel reduces. So a consumer that compiles the
  unit with a C compiler (a Lake facet) takes the bytes from the constant,
  without reading the file or the Lean source again. docs/INTERFACE.md,
  *`include_c`*.
- **`inline_c`** (#220; new, nothing else changes: no change to the
  manifest's or the record's format, and existing records and literals
  stay valid). `inline_c ⸨c| … ⸩ using "m.json"` (or with `r#"…"#`, any
  string literal) is `include_c` with the C source in the Lean file, and
  gives an `Embed.Included`. The choices (docs/INTERFACE.md,
  *`inline_c`*): the unit's logical name is `S.D.c` in the logical
  directory of the Lean file `S.lean` in a package root of the manifest,
  with `D` the declaration's name or `_LnCm` (line and column), so the
  manifest is at the package's root
  (`{"name":"Lib","package":"Lib","search":false}` gives
  `Lib/Foo.unit.c`); quoted includes search the Lean file's directory;
  the expected record is `M.inline-records/<logical name>.json` (a
  directory of its own; the manifest not a symbolic link, as for
  `include_c`), without an
  observation of the unit, replayed by the same `check`, and written only
  by `lake exe lean-cfront-embed update-inline F.lean` (which sets
  `CFRONTEND_INLINE_REPORT` for its own `lake lean` only, and writes
  nothing if Lean reports any other error; the elaborator never writes,
  and a build with that variable fails); the unit's bytes are those Lean
  reads, with LF line endings; its `__TIMESTAMP__` is the unknown
  timestamp; C diagnostics in the unit are reported at their place in the
  Lean file, unless it has a `#line` directive. The value carries the
  unit's bytes (`source`, below).
- **The manifest's locator in `include_c`'s value** (#247; no change to the
  manifest or the record, whose digests stay valid; the literal of every
  `include_c` changes). `Embed.Included` has a third field, `manifestPath :
  String`: the manifest's path relative to the root of the Lake package of
  the Lean file (`Embed.packageRoot`, `Embed.manifestLocator`; real paths,
  `/`-separated, normalized), so a consumer goes from the constant to the
  manifest, its records and its roots. New errors of `include_c`: a
  manifest outside the Lean file's package, a Lean file in no Lake
  package (no `lakefile.lean` or `lakefile.toml` above it), and a manifest
  file that is a symbolic link. `lean-cfront-embed check` hashes each
  manifest's locator too, so its digest (the lakefile pattern's trace)
  changes when a symbolic link above the manifest is retargeted; the
  digests of earlier commits' `check` differ.
  `Embed.includeIO` now takes the Lean file, the manifest as written
  after `using`, and the primary file. docs/INTERFACE.md, *`include_c`*.
- **The frontend root on the disk** (#248; no change to the manifest or
  the record). `lean-cfront-embed headers --out DIR` writes the files of
  the root `frontend` into an empty directory and prints their SHA-256s,
  which are those of a record's reads of `frontend/N`
  (`Pinned.frontendHeaders`, `Pinned.writeFrontendHeaders`), so a consumer
  materialises exactly those bytes, checks them against the record and
  runs a C compiler with `-nostdinc` against them, in the manifest's
  search order, with `CPATH` and `C_INCLUDE_PATH` unset. The directory is
  staged privately and published by one rename, which fails on a
  directory that another writer has filled; every file is flushed and
  read back before its digest is printed. docs/INTERFACE.md, *The
  frontend root on the disk*.
- **The frontend's header directory is exclusive** (#243; no AST, record
  or manifest change). The built-in preprocessor finds only the bundled
  headers in `Env.frontendIncludeDir`, by their names (`Env.frontendPath?`;
  `dir/./stddef.h` is the bundled `stddef.h`), and `elaborateIO`,
  `elaborateBytesIO` and the CLI's built-in route never read a file there
  from the disk (`Env.onDisk`, and `Env.onDiskIO`, which also refuses a
  path that reaches the directory through another spelling or a symbolic
  link, by its real path; `InternalCpp.ioHost` has a new argument,
  `onDisk : String → IO Bool`, default every path), so a file placed in
  the cache directory is never included. `Headers.materialiseIn` writes its temporary files in
  a sibling directory (`Headers.tmpDirOf`) and fails, naming them, when
  the directory has any entry other than the headers as regular files
  (`Headers.strangers`): the probe, and so every compile through
  `lean-cfront`, then fails with `cpp.probe` until they are removed; each
  run of the external preprocessor checks the directory again before and
  after the host compiler runs (`Headers.validate`,
  `ExternalCpp.frontendHeadersCheck`), with the new diagnostic
  `cpp.frontend-headers`, so a reused `CheckedEnv` never searches a file
  added after its probe. The temporary directory of a directory spelled
  with a trailing slash is its sibling (`Headers.tmpDirOf`). A
  stale `host/` from an older layout is such an entry. A header that is a
  symbolic link is replaced by the file. docs/PREPROCESSING.md, *The
  frontend's headers*.
- **Kernel reduction of frozen programs** (#253; in place in version 1,
  from the commit that fixes #253). `decide +kernel` now decides
  properties of a literal of `include_c` (or `Embed.freezeLit`), with no
  `native_decide` and no axiom beyond the standard ones, and
  `Check.wellTyped_of_isOk (by decide +kernel) : WellTyped t p` proves a
  frozen program well typed through the checker. Changes:
  the literal's arrays are `Array.mk` of a balanced tree of `List.append`s
  of list literals (was `Array.append`s of `List.toArray`s, which the
  kernel reduces in quadratic time: `functions.size` of a program of 1500
  functions took 48 s and 8.7 GB, now 0.8 s and 1.8 GB), so literals
  differ from those of earlier commits; the `BEq` of `CType`, `QualType`
  and `FunType` is the structural `beqS` (was derived and `partial`, which
  the kernel cannot unfold; same results), and `CType.beqS` and its
  companions moved from `Check.WellTyped` to `Ast.Types`; the checker's
  context keeps its symbol, variable and label indexes in `KMap` and
  `KSet` (`LeanCFrontend/Util/KMap.lean`: a quotient of a trie, which the
  kernel builds and reduces, and a `Std.HashMap`, which the compiled code
  builds, never building a trie: `KMap.empty` is `emptyFast` through
  `@[csimp]`) instead of `Std.HashMap` and `Std.HashSet`, and `Check.insertFresh` and `Check.checkGlobal` take
  `KSet`s; the type memos' lookups (`Check.tyOKQ`, `tyOKP`, `isVMTyQ`,
  `isVMTyP`, `askTy`) and `Check.rangesDisjointB` are defined as what they
  decide, the compiled code using the memos and the sort through
  `@[csimp]` (`tyOKQFast` and so on); `Check.contents` (the bytes of a
  static initialiser's writes, which the checker compares when bit-fields
  share a byte) sorts by insertion (`insSort`; was `List.mergeSort`,
  which the kernel cannot unfold), the compiled code using
  `contentsFast` (the merge sort) through `@[csimp]`; and the walks over static
  initialisers and `Check.bitFieldRead?` recurse on a `Nat` measure. The
  derived `BEq` of `Expr`, `Stmt`, `StaticInit` and the types that contain
  them is still `partial`, so `==` on whole programs and functions does
  not reduce; compare their parts. Kernel time grows faster than linearly
  with the program for the checker (measured, x86_64: the two programs of
  `tests/LeanCFrontendTests/Kernel.lean` in under 0.6 s and 1.1 s; 100
  one-line functions over 100 structures 6.1 s and 2.1 GB, 300 of them 22 s
  and 6.0 GB); simple properties are linear. A false property gives the
  kernel's "application type mismatch" or `decide`'s "failed to reduce",
  as a stuck one does: check it with `#eval` first.
- **The interpreter's unsequenced-access rule is lean-verified-c-compiler's**
  (#156, decision 61; no AST change; from the commit that fixes #156).
  `--run` now reports `ub unsequenced` only for two unsequenced accesses
  to the same scalar object, one a store, as the compiler's semantics
  decides it (`Touch.Same` at the compiler's commit `ddef91282`: its PRs
  #192, #167 and #217), not for any two overlapping accesses. Newly
  defined: distinct overlapping members of a union
  (`((g.i = 2) != 0) + g.c`, `g.i = (g.c = 1)`, an `int` member with a
  `short` one), a bit-field with an overlapping scalar member, and a
  bit-field store with a character read of its byte. Still undefined: a
  one-byte access through a pointer into a wider object
  (`*(unsigned char *)&g.i`; also, an imprecision shared with the
  compiler, through a pointer to a byte member), members of the same size
  at the same offset, a structure store with a read of one of its
  members, and a part of a complex object with the whole. Where a leaf of
  an unsequenced operand list touches a union member or a bit-field and
  one has an effect, both orders are explored, so `--run` may report
  more observations than before. In two places the interpreter is
  stricter than the compiler's semantics, reporting undefined behaviour
  it misses: zeroing a member holding a bit-field (compound literals),
  and a part of a complex object reached through a stored pointer.
  docs/INTERP.md, *The same scalar object* (with *Stricter than the
  compiler*) and *Unspecified orders* (with the two gaps that remain);
  `tests/interp/touch_rule.py` compares the rule with a later compiler
  commit.
- **Kernel proofs of large programs** (#269; from the commit that fixes
  #269; `WellTyped` and the AST are unchanged). `Check.wellTyped_of_isOk
  (by decide +kernel)` on a unit that includes `<lean/lean.h>` (1534
  functions, 650 with bodies) now takes 40 s and 7.5 GB (was 149 s and
  23.6 GB), and `Check.wellTyped_of_parts` (new, in
  `LeanCFrontend.Check.Parts`, imported by `LeanCFrontend`) assembles
  `WellTyped` from per-part `decide +kernel`s: `checkProgramFacts`,
  `checkGlobalsFrom` and `checkFunctionsFrom` over chunks (and the
  `shared` forms; the compiled code builds the program's context once
  for a chunk, through `checkGlobalsIn` and `checkFunctionsIn`), whose
  largest part for that unit, in chunks of 64
  functions, takes 7.0 s and 1.8 GB (docs/INTERFACE.md, *Proofs by
  reduction*; `tests/perf/kernel-wt.sh` measures both). Changes a
  consumer may see: `KMap` and `KSet` compare names by `strKey`
  (`LeanCFrontend/Util/KString.lean`: the UTF-8 bytes as one natural
  number, which the kernel compares in one step) and hash them by
  `strHashK` (`strKey` modulo a prime; for names over 32 bytes reduced
  at each byte), and their
  kernel representation is a digital search tree on the hash's bits, at
  most 33 levels deep whatever the order of insertion (was a trie of
  FNV-1a digits; `fnv1a32` is gone, `HTrie` is now `HTree` and
  `KRep.trie` is `KRep.search`), with a third representation, a
  `Std.TreeMap`, for `KMap.emptyTree` and `KSet.emptyTree`;
  `Check.Ctx.scope` is a `KSet` (was a `Std.TreeSet String compare`), and
  `Check.insertFreshT` and `Check.forAllA` are gone (`insertFresh` and
  `forAllL` do their work); `Check.checkWellTyped` is
  `checkProgramPre`, the objects and functions in the context
  `programCtx`, `checkSharedNames` and `checkProgramPost`, with the same
  results; and the checker decides `String` equality by `decEqK` (a local
  instance, the same decision).
- **Units that share a header** (#273; new, from the commit that fixes
  #273; `WellTyped` and the AST are unchanged). `LeanCFrontend.Check.Extends`
  (imported by `LeanCFrontend`): `p ≤ q` (`Check.Extends`: equal type
  tables, `p`'s symbol tables prefixes of `q`'s, nothing thread-local or
  weak undefined added) makes the judgements monotone
  (`FunctionWT.extend`; `GlobalWT.extend`, with `ConstsExtend p q`),
  `checkExtends` and `checkConstsExtend` decide the two by reduction,
  and `wellTyped_of_extends` assembles `WellTyped` of a unit from the
  parts of a header program, proved once, and the unit's own parts.
  `LeanCFrontend.Check.Same` (imported by `LeanCFrontend`) has the
  structural equalities `same` (with `same_sound`) of expressions,
  statements, static initialisers and declarations, which the kernel
  reduces, and `DecidableEq` instances for `OuterBound`, `StringData` and
  `EnumInfo` (arrays compared through their lists), and the type
  equalities `qtSame` and `ftSame` (compiled as `TypeMemo.typeEqDag`,
  `@[csimp]`). A unit extends the header program when the elaborated
  programs have equal type tables and the header's declarations
  unchanged as prefixes of the unit's, recorded positions included,
  whose offsets count bytes of the preprocessed unit: one way is the
  header before any declaration, from a primary file whose name has the
  same length. docs/INTERFACE.md,
  *Proofs by reduction*, has the use and the conditions, and the times
  on `<lean/lean.h>` (`checkExtends` 12.5 s and 2.5 GB; the unit with
  it about 18 s, against 94 s for all its parts);
  `tests/LeanCFrontendTests/KernelExtends.lean` is a kernel-checked
  example with two units.
- **The exact floating operations are never free** (#127; a change of
  meaning in place in version 1, from the commit that fixes #127; no AST,
  JSON or `WellTyped` change). `FloatBits.isFree exact ops rs` is now
  `!exact && (ops.any isSNaN || rs.any isNaN)` (was `ops.any isSNaN ||
  (!exact && rs.any isNaN)`), as in `lean-hardware-float`'s C view since
  its #62: `-x`, `fabs`, `copysign`, `conj` and a conversion to the
  operand's own type have one permitted result for every operand,
  signalling NaNs included. So `GlobalInit.freeFloat` (JSON `freeFloat`)
  and the interpreter's `floating:` line (`Interp.Result.freeFloat`) no
  longer report these operations on a signalling-NaN operand (`double r
  = -sNaN;` is now `floating: forced`). `Float.isFree_false` has the
  new form, `Float.isFree_exact` is new, and `neg32_forced`,
  `neg64_forced`, `fabs32_forced`, `fabs64_forced`, `convertSelf_forced`
  and `unOp_exact_forced` lost their `isFree` or not-signalling
  hypotheses (docs/INTERP.md, *Free floating results*).
- **The host's floating-point environment** (#128; no AST, JSON or
  `WellTyped` change, and no change of results in a process started
  normally). New module `LeanCFrontend.Float.Host` (imported by
  `LeanCFrontend.Float.CView`): its `@[csimp]` lemmas make the binary32 and
  binary64 operations of the C views (`X86Float.C.Double.add` … and
  `AArch64Float.C.Double.add` …) run `lean-hardware-float`'s integer
  implementation instead of the host's `Float` in every module that
  imports it, so a process whose rounding mode or flush-to-zero controls
  were changed gets the model's results (docs/INTERP.md, *The host's
  floating-point environment*). The unit-test runner takes
  `--suite NAME` to run one suite.
- **Tokens and CST nodes carry source spans** (milestone 17, first slice;
  the CST and `Syntax.Token` are not stable interfaces, but the changes
  are listed here). The AST and its JSON are unchanged: `--emit=json`,
  diagnostics and every other output are byte-identical on the corpus.
  `Syntax.Token` has `stop`, the end offset of its text (`pos.offset` is
  the start), and `pp`, 1 + its index in the built-in preprocessor's
  provenance (0 with `--cpp=external`, and for a token
  that the lexer reads differently from the preprocessor: the provenance
  is joined by the token's offset and length in the text).
  `FrontendResult.tokens` and `origins` (`Frontend.parseFileWithOrigins`)
  give the stream; `TokenOrigins.spelling?` gives a token's range in the
  original file (`SpellRange`: file, start, stop, and a `SpellKind`:
  `spelled`, or for tokens without a spelling `pasted` (the `a ## b`
  operation), `stringised` (`# x`), `predefined` (the macro name's
  range) or `embedded`), and `TokenOrigins.exp` its expansion record.
  With `--cpp=external` the only ranges are those in the preprocessed
  text. In `LeanCFrontend.Syntax`, `Loc` has `first` and `last`, the indices
  of a node's first and last token in `parseFull`'s token array (the
  stream as given, lifted pragmas in place), and every node has `.loc`
  (`.loc?` for declarators and `ForInit`); a declaration or member after
  `__extension__` starts at it. `DirectDecl.suffix?`, `arrayStar?` and
  `ellipsis?` give the brackets of an array size or parameter list, the
  `*` of `[*]` and the `...` of a variadic list. Parentheses are kept: the new
  `Expr.paren loc e`, and `DirectDecl.paren` takes a `Loc` first;
  `Expr.unparen` removes them, and `TranslationUnit.eraseParens` (in
  `RoundTrip`) removes them throughout, as the structural round trip
  does.
- **Clang's elementwise builtins** (#195; in place in version 1, from the
  commit that fixes #195; docs/AST.md, *Builtins*). New: the constructor
  `Builtin.elementwise (op : MinMaxOp)`, with `MinMaxOp` (`minimum`,
  `maximum`, `minimumNumber`, `maximumNumber`), JSON
  `{"kind":"elementwise","op":"minimum"|"maximum"|"minimumNumber"|"maximumNumber"}`
  (the schema has it); its operands are two values of the same type,
  `float` or `double`, which is its type (`BuiltinOK`), and it has the
  `fenvAccess` flag in the scope of `FENV_ACCESS ON`
  (`Builtin.floatingOp`, true of it and `sqrt`). It occurs only in
  programs elaborated with the new setting `elementwiseBuiltins`
  (`Options`, `Env` with its JSON member `elementwiseBuiltins`,
  `Pinned.Manifest`, the CLI's `--elementwise-builtins`, the built-in
  preprocessor's `Config`; `Headers.acceptedBuiltinsFor`,
  `InternalCpp.supportedBuiltins` and `InternalCpp.hasBuiltin` take it).
  `Link.Remap` has a new field, `rewrite` (default: none), which may
  replace any mapped expression. The external preprocessor's command now
  always ends its feature macros with `-D` or `-U` of
  `__lean_cfront_no_libc_builtins` and `__lean_cfront_elementwise_builtins`,
  so a user's `-D` of either no longer changes `__has_builtin`. No new
  diagnostics.
- **New library `LeanCFrontendEmbed` and new entry points** (#191, #192; no
  AST change): `elaborateBytes` and `elaborateBytesIO` (and
  `elaborateBytesWith`) take the source as bytes; `elaborate` and
  `elaborateIO` are now those on the text's UTF-8 bytes, with the same
  results. `LeanCFrontend.Pinned` (pinned environments) is in `LeanCFrontend`;
  `LeanCFrontendEmbed` (`include_c`; the `Freeze` class and `derive_freeze`,
  with instances for every AST type; derived `ToExpr` for the AST types
  without types inside, and in its scope a `ToExpr (Array α)` instance of
  its own) imports `Lean`, and `LeanCFrontend` still does not. The built-in
  preprocessor's `Host` has a new field, `onQuery` (default: nothing),
  told of each file query with its answer (`InternalCpp.FileQuery`), and
  the JSON encoder's `EncState` two (`recordEntries`, `entries`, off by
  default), which the freeze reads. `lean-cfront-embed check` takes
  `--sysroot DIR`, which it needs for a manifest with a toolchain root;
  the lakefile pattern passes Lake's and runs it in the package's
  directory. New diagnostics: `pinned.path`,
  `pinned.record-missing`, `pinned.drift`, `pinned.equivalence`.
- **Machine roots of a dependency's manifest** (#252; no change to the
  manifest, the record or the binding file format): a machine root is
  also bound by a roots file `cfrontend-roots.local.json` in the manifest's
  real directory or one above it, up to the Lake workspace's root (`W` for
  a manifest under `W/.lake/packages/P`, else the nearest directory with a
  lakefile), and by the roots file that the new environment variable
  `CFRONTEND_ROOTS` names (`Pinned.rootsFileName`, `Pinned.rootsEnvVar`,
  `Pinned.bindingScope`, `Pinned.bindingFiles`, `Pinned.machineBinding`,
  and `Pinned.loadWith`, which takes that variable's value). So the root
  package of a Lake workspace binds its dependencies' machine roots with
  one file in its own directory. `M.local.json` next to the manifest still
  binds as before. Changes: binding files that bind a root to different
  real directories are an error (an ambiguous binding), as is a bound
  directory that does not resolve; the error for an unbound root names the
  files looked at; a binding file must be a regular file of at most 1 MiB;
  every root's directory is used through its real path for lookups
  (`Loaded.dirs`), not its lexical normal form. docs/INTERFACE.md, *Pinned
  environments*.
- **Declaration provenance** (#194; in place in version 1, from the commit
  that fixes #194; docs/AST.md, *Objects*, *Declaration provenance*). New:
  `DeclLoc.provenance : Option DeclProvenance`, with `DeclProvenance`
  (`system : Bool`, `origin : SysOrigin`, `include` or `marker`, and
  `sha256 : Option String`), an optional JSON member of a declaration,
  `"provenance":{"system":B,"origin":"include"|"marker","sha256":S}`
  (omitted when none, `sha256` omitted when none; the schema has it; a
  document written before it decodes as declarations without it). It is
  set by `elaborate`, `elaborateBytes` (and the `IO` and `With` forms),
  `elaborateFile`, `include_c` and `lean-cfront --emit=json`, from the
  identifier's token (the new `Frontend.annotateProvenance`; since #305,
  typing, from `Elab.DeclSource`), and is none after `Elab.elaborate`
  alone. `system` is the expansion site's
  system-header context: unlike `Token.sysHeader` it does not follow a
  token's spelling, and unlike the profiles' rule (`Syntax.systemFiles`)
  it counts the rest of a file after `#pragma GCC system_header` on the
  built-in route. `sha256` is the SHA-256 of the raw bytes of the file the
  preprocessor read there, whatever `#line` says; none with
  `--cpp=external` and for the standard input. The built-in
  preprocessor's `Provenance` has two new fields, `sites` and `sources`
  (`Provenance.site?`), and its `Tok` one, `site`. `LeanCFrontend.Sha256` is about four times faster,
  with the same digests (now tested against known answers).
- **Typedef names are a stable field** (#193; in place in version 1, from
  the commit that fixes #193). `QualType.written` is no longer "used only
  in diagnostics": it is the outermost typedef name the type was written
  with, documented in docs/AST.md (*Types*, *Typedef names*), and still
  never part of type identity (`QualType.same`). Two changes of meaning:
  a parameter's adjusted type now keeps the name written before the
  adjustment (after `typedef int A[4]; void f(A a);` the parameter is `int
  *` written `A`, in the function type and on the definition's `Param`;
  before, the name was dropped), so a typedef name on a pointer type can
  name an array or function type; and an object's or function's merged
  type takes the outermost names of its definition, or else of its first
  declaration (before, the first declaration that had one, at each
  position; so after `extern int x; extern T x;` the object's type now has
  none). New: `DeclLoc.spelling` (`Ast.Spelling`: `type`, `ret`, `params`),
  each declaration's own typedef names, an optional JSON member of a
  declaration (omitted when it has none; the schema has it). Linking is
  unchanged: a lint that compares declarations across units reads the
  unlinked units. `--emit=summary` shows the merged names (so
  `tests/elab/ok/typedef-aligned.summary` changed), and diagnostics still
  print an adjusted parameter as a pointer.
- **Invocation ranges, pragma ranges and source pieces** (milestone 17,
  second slice; the AST, its JSON, diagnostics and every other output are
  unchanged, byte for byte). In `InternalCpp`: `ExpRec` has the physical
  range of its invocation (`ofile`, `obeg`, `oend`: from the macro name
  through the closing `)` when both are spelled where it is used; the
  outermost record is extended when the arguments of a macro named in its
  replacement run on past it, as in `#define F G` and `F(1)`) and, for an
  argument record, `inv`, its invocation's record; `Tok.brec` and
  `Provenance.direct` give a record to a token computed by a predefined
  macro (`__LINE__`) or made by `_Pragma` outside every invocation, apart
  from `exp`, so that diagnostics get no new expansion note;
  `Provenance.dirs` lists where the directives start. `SpellKind` has
  `pragma` (`_Pragma ( ... )`'s range). Pragma tokens now have a `Token.pp`
  and a spelling range: a `#pragma` line's is the directive, from the `#`
  to its last token (`spelled`). In `LeanCFrontend` (`Frontend.lean`):
  `TokenOrigins.record`, `invocations` (the chain, innermost first, each an
  `Invocation` with its range), `outermost?`, `unit?`, and the source text
  of a node, `TokenOrigins.pieces toks first last` (`SourcePiece`s in
  order: a range for each run of tokens spelled consecutively in a file
  outside every invocation, one for each outermost invocation and each
  `#embed`; `PieceKind`) and `TokenOrigins.exact?` (PLAN.md, *Source
  fidelity*). The reconstruction test is `Reconstruct.checkBuiltin` and
  `checkExternal`, `--emit=reconstruct` (a test aid) and
  `tests/reconstruct/run.sh`; it uses `Syntax.parseLogged` (the context of
  each token: `ParseLog`, `Context`), `Syntax.reparse` (an `Entry`),
  `Syntax.TranslationUnit.nodes` and `InternalCpp.preprocessFragment`,
  with `InternalCpp.Config.history` (`History`: the macro table's changes
  and the files read). `Attribute.wrapper?` and `Attribute.args?` give the
  `__attribute__((` ... `))` or `[[` ... `]]` around an attribute and the
  parentheses of its arguments.
  After the review of this slice: a `SourcePiece` has `inclusion`, the
  reading of its file (`Provenance.incls`; each `#include` of a file is a
  reading of its own), so pieces are in order in each reading; an
  `#embed` directive's tokens, `prefix` and `suffix` too, are one `embed`
  piece, the directive (`Provenance.embeds`); a `#pragma` line between a
  macro's arguments is in that invocation's piece; `__has_builtin(x)` and
  the other operators' ranges are through their `)`, and `_Pragma(... R`
  with `#define R )` through `R`. `Provenance.direct` (and `Tok.brec`) now
  also has computed tokens in replacement lists and arguments, so
  `invocations` of `ID(__LINE__)` is `__LINE__` then `ID`. `ExpRec.root`
  is the outermost record (`outermostRec`, which no longer stops after
  4096 links). `History.macroLog` counts a change read while looking for
  the `(` after a name as after that name. `Syntax.reparse` returns a
  `Diagnostic` on failure, and `Entry.blockItem` re-parses a statement
  that is a block item (`NodeRef.item`); `Names.base` holds read-only
  bindings; `ParseLog.specifiers` lists every attribute specifier, empty
  ones too; `TranslationUnit.nodes` also has each `declarator` and
  `initializer item`; `Attribute.args?` and `wrapper?` skip pragmas.
  `Reconstruct.check` requires the provenance and history with
  `--cpp=internal`, `Report.diagnostics` gives `internal.reconstruct`, and
  `--emit=reconstruct --time-phases` reports `preprocess`, `lex`, `parse`
  and `reconstruct` (the perf shapes `reconstruct-*`; `scaling.py
  --shape=NAME` measures one shape).
- **Staged elaboration: the typed source tree, `typeSource` and `lower`**
  (milestone 18, complete; PLAN.md, *Staged elaboration*; docs/AST.md,
  *The typed source tree*; docs/INTERFACE.md, *Staged elaboration*). The
  AST, its JSON, diagnostics and every other output are unchanged, byte for
  byte, on the corpus and real code, but for decision 56's deliberate
  change (*Initialiser values are evaluated at their own steps*, above)
  and decision 77d's renaming of the generated names (#405, *Notes for
  consumers*, *Generated names are numbered within their owner and role*;
  `tests/staged/bijection.py` checks that the renaming keeps every
  reference bound to its definition, inside types too); the oracle's
  other re-recordings are for changes of output made since the split,
  each named in its note;
  `Elaborated`, `elaborate` and its
  forms keep their signatures. New public API: `TypedSource.Program`
  (with `Expr`, `ExprNode`, `InitStep`, `Stmt`, `Span`, `FunctionBody`,
  `FunctionDecl`), `TypedSource.lower` and `LowerError`, `Typed`,
  `typeSource`, `typeSourceBytes`, `typeSourceIO`, `typeSourceBytesIO`,
  `typeSourceBytesWith`, `typePreprocessed` and `finishTyped`, with the
  theorems `elaborate_lower`, `elaborateBytes_lower`,
  `elaboratePreprocessed_lower` and `elaborateOpts_lower` (each
  elaboration's program is `lower` of its typing's tree, with its
  diagnostics), `elaborateBytesWith_lower`, `elaborateBytesIO_lower` and
  `elaborateIO_lower` (the same of a run of an IO form, with the run of
  its typing form from the same state, whose tree is the pure
  `typePreprocessed` of the preprocessor's output, and that run's
  preprocessing, digests and recorded files: `TypedRun`, `RecordedRun`),
  `elaborateFile_lower`, `Elab.elaborate_lower`,
  `Elab.elaborateFull_lower` and `Elab.lowerOrReport_lower` (a failure
  carries an error; the `_ok` corollaries), `Pinned.runFrom_lower`,
  `Pinned.checked_lower` (about the result's own typing run, besides the
  replay), `Pinned.runInline_checkRun_lower` and
  `Pinned.checkRun_lower` (the replay check, which relates the replayed
  elaboration to the returned one by `sameElaborated`, not proved to be
  equality; the exact statements for `include_c` and `inline_c` are
  `checked_lower` and `runInline_checkRun_lower`), the outcomes of
  `finishTyped`
  (`finishTyped_error`, `finishTyped_lowerError`, `finishTyped_checkError`,
  `finishTyped_checked`, `finishTyped_ok`) and the defining equations
  `elaborate_eq` and the rest. `lower` reaches no `partial def` or
  `opaque` of the repository, so a proof can unfold it (the layout and
  static data functions of `TypedSource/StaticData.lean` and the maps of
  `Link.fixAtomics` are defined by well-founded recursion on the size of
  their argument); `tests/LeanCFrontendTests/LowerTotal.lean` checks it
  when it is compiled.
  `TypedSource.JsonCodec` and `--emit=typed-json` (`--emit=typed-json-roundtrip`)
  write the tree in the format `cfrontend/typed-source`
  (docs/typed-source.schema.json). New diagnostics: `internal.lower` and
  `internal.typed-json-roundtrip` (frontend bugs). The tree keeps
  parentheses (`paren`, a call's designator included), spans and
  `sizeof` operands (`sizeofExpr`, and `vlaSizeofExpr` with whether the
  operand is evaluated), and static initialisers typed as written
  (`globalInits`, `sharedGlobalInits`), and the integer constant
  expressions whose values the AST holds folded (`constExprs`, #487,
  *Notes for consumers*), besides the typedef names, compound assignments
  and statement expressions that the AST already kept. `encodeChecked`
  refuses a tree whose target is not the built-in one of its name.
  `elaborateFile` is `typeFile` then `finishFile` (`elaborateFile_eq`,
  `finishFile_lower`). `tests/staged/run.sh` checks
  the AST JSON, diagnostics and exit status on the corpus, for both
  targets, and with `--realcode` on the real code, against hashes
  recorded from main before the split (tests/staged/oracle.txt,
  oracle-aarch64.txt and oracle-realcode.txt; each later change of
  output re-recorded with a note naming what differs), each file with
  the dialect and the frontend flags its own suite gives it, read as the
  suite reads them (`STAGED_FLAG_TABLE` in run.sh: `-fpermissive`,
  `-mlong-double-64`, `--elementwise-builtins`, `-fcommon`,
  `--minimal-math`, `--no-check` and `--reject=all`; #488, #491; the
  embed fixture with its manifest's dialect and include roots, #502), and
  with `--realcode` the projects' excluded files too, c-testsuite's
  included (#502). A file that a suite or Lean test elaborates in several
  configurations is run in each of them, as its own entry (`PATH@OPTS`,
  `tests/staged/configs.py`; #501).
  Moved to lowering since: initialisers, automatic and static, are kept
  as written (`TypedSource.Init`, in `compoundLit`, the statement
  `initObject` and `globalInits`: designators, braces and overridden
  items included), and lowering resolves them and makes their steps and
  static data; variably
  modified declarators are kept as written (a variable length array
  object as the statement `vlaObject`, whose size lowering computes, and
  the bounds of a type name with its expression, `vmTypeName`, which
  lowering makes `vlaBoundExpr`s); the evaluated operand of a `typeof`
  of variably modified type is kept as written (`typeofOperand`), and
  every other operand of `typeof`, not evaluated, is kept typed in the
  `typeofOperands` of its function body or of the program;
  `__builtin_offsetof` and `__builtin_types_compatible_p` are the nodes
  `offsetof` (the type, the designators resolved, the index expressions
  and the offset) and `typesCompatible` (the two types and the result); a
  `_Generic` selection is a `generic` node with its controlling
  expression and every association, typed; a block-scope typedef
  declaration is the statement `typedef`, which lowering removes; a
  call of a builtin that the AST has as another node (`__builtin_expect`,
  `__builtin_constant_p`, the constants, the library builtins) is a
  `builtinCall` node with its name, arguments (each stored once) and what
  typing chose that it lowers to (the argument or its conversion, a
  constant, the library function called), from which lowering builds the
  AST; a
  compound assignment, increment or decrement of an atomic object is an
  `atomicCompound` node with the operator, its operands and the
  read-modify-write typing made of it; an atomic builtin call is a
  `builtinCall` node with its name and typing's expansion. What typing
  makes for the expressions it checks but does not evaluate and whose
  effects it does not keep (the payload string of `__builtin_nan`, and the
  string literals of a generic selection's other associations and of the
  operand of `__builtin_constant_p`, whose other effects are the
  program's since #344) is kept in the tree's source-only storage
  (`Program.sourceOnly`, composite and enumeration ids from 2^32, names of
  typing's own), so the tree is self-contained and its JSON round-trips
  while the AST is unchanged; a split GNU range's value is stored once.
  The atomic operations (the atomic builtin calls, compound assignment,
  increment and decrement of an atomic object, and the read and the
  assignment of one that is not lock-free) are the atomic operation typing
  resolved (`TypedSource.AtomicLowering`, in `builtinCall`'s `atomic`
  lowering, `atomicCompound` and the node `atomicOp`: native or through
  `libatomic`, with the functions declared, the operands converted, the
  sizes, the orders constant or computed at run time and the temporaries
  reserved), and lowering makes the expansions (`TypedSource/LowerAtomic.lean`:
  the `libatomic` calls with their temporaries, the compare-exchange
  loops and the unsequenced operands). The automatic objects are
  declarations where typing made them (`TypedSource.LocalDecl`, below),
  from which lowering builds the AST's lists of objects. The temporaries
  that only lowering's expansions need (the hidden bounds `__vla_bound.N`,
  `__stmt_expr_value.N`, `__va_list.N`, `__range.N`, `__atomic_tmp.N` and
  `__atomic_val.N`) lowering makes and names (`TypedSource/Temps.lean`,
  #404): the tree refers to each by an opaque id (`TypedSource.TempId`,
  in its declaration, its references and, for a hidden bound, the types
  that hold it, which lowering renames keeping their sharing), and typing
  reserved its place in the counter of generated names, so that the AST
  was unchanged (#405 has since numbered every generated name within its
  owner and role, *Notes for consumers*). A statement expression's value temporary and a `va_list`
  copy are the nodes `stmtExprValue` and `vaListCopy`. Inside
  the library, `Elab.elaborateFull` is now `Elab.typeFull` then
  `Elab.lowerOrReport`; `Elab.AExpr` is `TypedSource.Expr` (the
  elaborator's state holds typed bodies), and the `elaborate` phase of
  `--time-phases` covers typing and lowering.
- **Typed source tree: declarations instead of lists of objects**
  (milestone 18; in place, from the commit that adds `LocalDecl`; the
  AST is unchanged; docs/AST.md, *The typed source tree*). The tree no
  longer has lists of automatic objects: `TypedSource.FunctionBody.locals`,
  and the `locals` of the statement `block` and of the expression
  `stmtExpr`, are gone (in the JSON too; `SourceOnly.locals` stays). Each
  automatic object is a declaration, `TypedSource.LocalDecl` (`var`, the
  `LocalVar`; `index`, its place in the order typing made the function's
  objects, which the AST's lists keep; `inBlock`, false for an object
  only the function's list has: a variable length array object, and an
  object of a scope in code typing drops, `int a[sizeof ({ int x; x;
  })];`), where typing made it: the new statement
  `declare`, and fields of the nodes that make temporaries
  (`compoundLit` and `vlaBound` have `decl : Option LocalDecl`;
  `Init.rangeValue`'s temporary and the temporaries of `AtomicLowering`
  are `LocalDecl`s, not names). A
  declaration may occur more than once (a value a split range copies): it
  is one object. An object made in code typing drops (`int a[sizeof
  (int){1}];`, an overridden initialiser) is declared by a `declare`
  statement at the end of its scope, or of the body when its scope is
  dropped too. `block` and `stmtExpr` have `scope`, the number of their
  scope in the function, instead of `locals`. New: the
  statement `seq` (statements in sequence in the enclosing scope, such as
  a `#pragma` before a statement, which lowering makes a block without
  objects; the tree's `block` is now always a scope) and
  `FunctionBody.addressTaken` (the objects lowering marks
  `notRegisterable`). Lowering builds every list in one traversal
  (`TypedSource/Locals.lean`, `collectBody`), each in the order of
  `index`. A test aid checks that typing declares every object it
  makes, each in its scope, so that none is left out of the AST's lists
  (an object is in no scope's list only when the body no longer has its
  scope):
  `--emit=locals-check` (`Options.checkLocals`, `TypedSource.checkDecls`;
  a mismatch is `internal.locals`, a frontend bug), which the elaborator
  suite runs over the corpus (each file with its suite's flags; the files
  rejected, all in fail/ directories, counted apart) and a unit test over
  each kind of code typing drops. Elaboration does not run it otherwise.
- **Addresses in bit-fields of static initialisers, and integers computed
  from addresses** (milestone 18; fixes: typing built a tree that
  lowering refused, `internal.lower`, and refused what GCC folds). An
  address converted to an integer initialising a bit-field of an integer
  type of pointer size, as wide as a pointer and aligned as one, is
  stored as GCC stores it, with a relocation (`DataItem.addr` at the
  bit-field's byte; the checker's `bitFieldInit` accepts one starting at
  any byte); in a narrower bit-field or one not aligned as a pointer it is
  `init.not-constant`, as GCC refuses it. An integer-valued pointer
  converted to an integer (`(unsigned long)(void *)5`) initialises a
  bit-field with its value, as GCC does. The elaborator folds integers
  computed from addresses converted to integers of pointer width as GCC
  does (`Elab.addrSum`, docs/AST.md, *Static and thread storage*):
  `(long)(unsigned long)&x`, `(unsigned long)&x + 3`, `(unsigned long)&a[3]
  - (unsigned long)a`, `&a[2] - &a[0]`, `(int *)((unsigned long)&x + 4)`,
  the truth of an address and comparisons of addresses, which were
  `init.not-constant`. GCC folds a few more that the frontend still
  refuses: a round trip through `__int128` (and an address in a 64-bit
  bit-field of type `__int128`), a remainder or mask that only
  the object's alignment decides (`(unsigned long)&x % 2`), a shift by
  the width, and `&x + &t - &t` for a thread-local `t`
  (tests/staticdata/bitfield-addresses.c, address-arithmetic.c and
  bitfield-pointer-values.c, also on aarch64-linux).
- **Typed source tree: static initialisers are lowered** (milestone 18;
  in place, from the commit that adds `StaticObjInit`; the AST is
  unchanged; docs/AST.md, *The typed source tree*). The tree's objects
  with static storage no longer have their evaluated initialiser
  (`Ast.GlobalVar.init` is `none` in the tree): lowering makes each
  object's `Ast.GlobalInit` from its typed initialiser
  (`TypedSource/StaticData.lean`, `StaticObjInit.lower`: the dense
  `typed` form and the bytes, `flat`, with the program's layout facts,
  `StaticCtx`). `Program.globalInits`, `sharedGlobalInits` and
  `SourceOnly.globalInits` hold a `TypedSource.StaticObjInit` (`init`,
  `freeFloat`, `flexCount`; in the JSON, an object with those members)
  instead of a `StaticInit`, and a `StaticInit.scalar` has, besides the
  expression as written, the value typing folded it to (`value`, an AST
  expression) and the pointer constant the bytes hold (`pointer`,
  `TypedSource.PtrConst`, optional in the JSON, and required there for a
  value that is not an arithmetic constant). Lowering refuses an
  initialiser that does not fit its object's type (`StaticInit.check`),
  and the decoder an object of the tree whose `init` is not `null`. A
  block-scope `static`
  object without an initialiser has the initialiser `zero`. Typing
  still folds each scalar, once, and reports what folding finds.
- **Initialisation steps are in initialiser-list order** (#166; a change
  of meaning in place in version 1, from the commit that fixes #166; no
  new constructor or member). The steps of a `Stmt.init` and of a
  `compoundLit` used to be in layout order; they are now in the order C17
  6.7.9p19 requires, the order of the initialiser list, and are performed
  in array order as before. An explicit step (`store`, `string`) is placed
  where its initialiser is in the list, nested lists and brace elision
  flattened; the elements of a GNU range are consecutive, in layout order,
  where the range is; a `zero` step comes immediately after the explicit
  step that precedes it in layout (first, if none does). So `int a[2] = {
  [1] = (a[0] = 9, 2), [0] = 1 };` has the steps `store [1]`, `store [0]`
  and leaves `a[0]` as 1, and `volatile int v[2] = { [1] = 1, [0] = 2 };`
  writes `v[1]` first. A designator-free list without overrides gives the
  same steps as before. The set and contents of the steps are unchanged,
  as is the first-store rule of a range temporary (the first store in the
  array that reads it assigns it, now in list order). Static initialisers
  (`GlobalInit`) are not affected: they have no observable order. A
  consumer that sorted the steps, or relied on layout order, must take
  them as they are (docs/AST.md, *Initialisers*). Explicit empty braces
  (`{}`, C23) give a `zero` step at their place in the list. A value
  after the first step that names the object being initialised is now
  evaluated first, into a temporary `__initv.N` initialised by its own
  `init` statement just before the object's (in a `for` statement's first
  clause, one of the `ForInit.decl` objects), so that performing the steps
  one by one, each value at its store, gives the results of evaluating
  all the values before the stores. (Undone by decision 56, above:
  *Initialiser values are evaluated at their own steps*.)
- **`sizeof *p` reads `p`** (#219, decision 55; a change of meaning in
  place in version 1, from the commit that fixes #219; no new constructor
  or member). The operand of `sizeof` of variably modified type is now
  evaluated whenever it is not a named object or a designator through
  null pointers only (C11 6.5.3.4p2), so `*p` and `(*p)[0]` for a named
  pointer `p` that is not volatile now give `vlaSizeof` with
  `((void) *p, size)`, which reads `p`, where they used to give the size
  alone. Programs that use the idiom `int (*p)[n] = malloc(sizeof *p);`
  now read `p` before its initialisation, which the interpreter reports
  as `ub indeterminate-read` (docs/INTERP.md); `sizeof (int[n])` reads
  nothing. `--emit=c` now prints every dimension of a parameter through
  a null pointer, `sizeof (*(0 ? a_in : 0)) / sizeof (*(*(0 ? a_in :
  0)))` (was `sizeof (*a_in) / sizeof (*a_in)[0]` for a pointer that is
  not atomic), so its output adds no reads, and an element or a dimension
  through an array as `*D`, not `D[0]` (whose subscript, evaluated when
  `D[0]` is a variable length array, was arithmetic on a null pointer);
  it is still a fixed point (docs/AST.md, *Variably modified types* and
  *The C output*).
- **A `typeof` operand designated through null pointers is not
  evaluated** (#164; in place in version 1, from the commit that fixes
  #164's review; no new constructor or member). An operand of
  `__typeof__` of variably modified type that designates an lvalue
  through null pointer constants only, `*(0 ? p : 0)`, `(*(0 ? p :
  0))[0]` (`VLA.nullDesignator`), no longer gives a `(void)` statement
  evaluating it: like the same operand of `sizeof`, it reads nothing. It
  is how `--emit=c` prints a bound that a later parameter shares with an
  earlier one (`__typeof__ (*p) *q`), which it used to print as the
  earlier size expression again (evaluating `n++` twice in `int
  (*p)[n++], __typeof__ (*p) *q`).
- **The other names of a symbol are kept** (#153, decision 39; in place in
  version 1): when `__asm__` labels make several C identifiers share a
  symbol, `globals` and `functions` still have one entry per symbol (the
  entity that defines it, else the first declared), but the other names
  are no longer dropped: they are the new `Program.sharedGlobals` and
  `Program.sharedFunctions` (optional JSON members, omitted when empty),
  each a `GlobalVar` or `FunctionDecl` with the entry's `symbol` and its
  own type, `isInline`, `noreturn`, `attrs`, declarations, and, for an
  inline definition of one name beside an external definition of another,
  its body. So `int main(void) __asm__("foo"); _Noreturn int main(void);`
  keeps `main` and its `_Noreturn`, and `int g(void) __asm__("f");` beside
  `inline int f(void) { ... }` keeps `g`, not inline. The entry's `attrs`
  are now the symbol's as GCC gives them (changed meaning): a weak
  declaration of another name makes the symbol weak only when that name
  is referenced (`extern int wx __asm__("x") __attribute__((weak)); int x =
  1;` is a strong definition, as in GCC), and the `section`, visibility
  and `used` of another name no longer apply to a definition; before, the
  attributes of all the names were merged. When they differ from the
  entry's own, those are the new optional member `ownAttrs` (of
  `GlobalVar` and `FunctionDecl`). The checker checks the shared entries
  (their types, and the bodies of inline definitions) as it checks the
  entries. A reference through another name still names the entry
  (through `*(T *)&x` when the types are incompatible); `--emit=c`
  declares the other names, with their labels, after the entries, and
  `--emit=summary` lists them as `shared object` and `shared function`
  (and now shows `weak`). `Link.link` drops them, and turns a reference
  through one into one to the symbol's entry, `*(T *)&x`. A weak other
  name read only in the body of an `always_inline` inline definition makes
  the symbol weak when that function is called (GCC inlines it at `-O0`).
  `--emit=c` keeps `inline` on another name that is a declaration only,
  and `--emit=decls` now lists `inline` for every function.
- **References record the C name they were made through** (#153,
  decision 39; in place in version 1; changes the `WellTyped`
  judgement). `VarRef.global` has a second field, `name : Option String`
  (default `none`): `none` for a reference through the entry's own name,
  `some n` through another name `n` of the symbol (`sharedGlobals`,
  `sharedFunctions`), with the type it was made with, compatible with
  `n`'s own. Before, such a reference named the entry, through `*(T *)&x`
  when the types were incompatible; that cast is no longer made. A
  `match` on `VarRef` needs the field: the pattern `.global s` now means
  `.global s none` only. JSON: the optional member `"name":S` of a global
  variable reference. `WellTyped` gains `ExprWT.varSharedGlobal` and
  `ExprWT.varSharedFunction` (the symbol is an entry's, and the type is
  compatible with that name's), and requires the other names to be
  distinct and well typed (`sharedNames`, `sharedGlobals`,
  `sharedFunctions`), and each to be of a symbol of an entry of its kind,
  to define nothing itself (an object's a declaration only, a function's a
  declaration only or an inline definition), and to be named unlike the
  entries (`sharedGlobalsOK`, `sharedFunctionsOK`); `programVMStatics`
  also counts the bodies of the other names' inline definitions. The
  checker and its soundness proof follow. A call
  through `g` after `int g(void) __asm__("f");` can now be told from one
  through `f`, so a consumer can call the external definition of `f` for
  it even when `f` is an inline definition. `--emit=c` prints such a
  reference as that name and each entry with its own attributes, so the
  output elaborates to the same program, `ownAttrs` included.

- **CI has two tiers** (decision 32): per-push CI runs the build, the
  audit and `scripts/test.sh --quick`; the nightly workflow runs the full
  `scripts/test.sh` (the aarch64 target under qemu, the corpora, real
  code, performance and scaling, and the wide random ranges). A red
  nightly run on main counts as a red main.
- **Superseded by decision 36, above:** AST JSON version 1 was declared stable (#39; decisions 22 and 28;
  `docs/AST.md`, *Versioning*), from the commit that adds this note on
  `main`, after the consumer requests that change the shape had landed:
  #60, #68, #111, #114, and #100, #104 and #110 (#121, whose `Builtin`
  constructors `overflowP`, `objectSize`, `vaArgPack` and `vaArgPackLen`,
  below, are the last new constructors of version 1). From now on, within
  version 1 only new optional object members are added: members an
  encoder may omit, whose absence has the old meaning. Decoders must
  ignore members they do not know, at every level; `decode` now does
  (before, it refused them), and still refuses unknown kinds,
  constructors and enumeration strings, wrong JSON types, missing
  required members and a key repeated in an object (also an ignored
  member's). A new constructor or kind, or a change in the meaning of an
  existing member, raises the version to 2;
  the encoder then writes version 2, and `decode` reads every version it
  supports. Every change is still announced here. `docs/ast.schema.json`
  stays strict (`additionalProperties: false`): it describes what its own
  commit's encoder writes, so a later version 1 document may have members
  an earlier schema refuses; do not validate input against an older
  schema. Documents written before this commit also say version 1 but may
  have the older shapes listed below: regenerate them. Until release tags
  exist, pin a commit of `main` at or after this one.
- Outermost parameter bounds (#148's follow-up, decision 37; JSON stays
  at version 1, but documents with `"staticMin"` must be regenerated):
  `Ast.Param.staticMin : Option Nat` is replaced by `outerBound : Option
  OuterBound` (default `none`), with `OuterBound` a new structure of `len
  : ArrayLen` and `static : Bool`. A definition's parameter declared as an
  array with a length (`T a[n]`, `T a[static n]`, `T a[3][m]`) keeps the
  outermost bound the adjustment drops: `fixed n` for a constant, and
  otherwise `variable b`, where `b` is a hidden bound that the body's
  entry now always sets with `vlaBound b n`, also when `n` has no side
  effects (before, only an `n` with side effects was evaluated, as
  `(void)n;`). So calling `void f(int n, int a[n]) {}` as `f(0, p)` is
  now undefined (`ub vla-size`, 6.7.6.2p5), as is `int main(int argc,
  char *argv[argc - 1])` run with no arguments; and a `[static n]`
  precondition is checked for a variable `n` too (`ub static-array`). In
  JSON, the parameter's optional member `"outerBound":{"len":A}` (`A` an
  array length as in the type table), with `"static":true` when it has
  `static`; `"staticMin":N` is gone (it is `"outerBound":{"len":{"kind":
  "fixed","n":N},"static":true}`). The checker (`outerBoundOK`, which
  replaces `staticMinOK`) requires a parameter with an outer bound to
  have a pointer type (possibly atomic) to a type that can be an array
  element, the length to be `fixed` or `variable`, and a variable bound
  to be set by the body's entry, in parameter scope (`bodyEntryBounds`,
  docs/AST.md *Function bodies*; this also admits a bound the body's
  first declaration sets from parameters, when no other statement comes
  before it). A typeof operand's own bound counts
  (`__typeof__ (*(int (*)[n++])p) a`); not set: a bound whose outer array
  type is another parameter's (`__typeof__ (*p) a`). `--emit=c` prints
  the array declarator, a variable bound as its size expression (`int
  a[static (n)]`) when that keeps every evaluation and their order, and
  otherwise the adjusted pointer and the entry's assignment to a reserved
  `__vla_bound_paramK` (`_static`), which the elaborator reads back as
  the link (docs/AST.md, `--emit=c`).
- `[static n]` parameters (#148; a new optional member, JSON stays at
  version 1; replaced by `outerBound`, above): `Ast.Param` has a new last field `staticMin : Option Nat`
  (default `none`), the `n` of a parameter declared `T a[static n]` with
  `n` an integer constant expression (C17 6.7.6.3p7): a call is undefined
  unless the argument points to the first element of an array of at least
  `n` elements. In JSON, the parameter's optional member `"staticMin":N`,
  absent when `none`. The checker requires the parameter's type to be a
  pointer to a type that can be an array element (`staticMinOK`). The
  interpreter checks the precondition on entry (`ub static-array`). A
  consumer that ignores it is more defined than C, as before. `--emit=c`
  prints the array declarator again. An array length above `PTRDIFF_MAX`
  is now rejected also with a variable length array element
  (`decl.array-too-large`, as by GCC).
- Variably modified types (#142, #161; three new `ExprNode`
  constructors, in place in version 1 under decision 36; `docs/AST.md`,
  *Variably modified types*). A `match` on `ExprNode` needs three new
  cases:
  - `vmPtrCompoundAssign lhs idx elemSize subtract` and `vmPtrIncDec pre
    inc lhs elemSize`: `p += n`, `p -= n`, `++` and `--` on a pointer to a
    variable length array, as `ptrCompoundAssign` and `ptrIncDec` but
    scaled by the run-time `elemSize` expression (as `vmPtrAdd`): one
    read-modify-write of `lhs`, a single evaluation with respect to an
    indeterminately sequenced call (C17 6.5.2.4p2, 6.5.16.2p3). Before,
    they were an assignment of a `vmPtrAdd` (`p = p + n`, and for an
    lvalue other than a named object `((void)(T **){&lv}, *t = *t +
    n)`), whose read and store a call could separate. JSON kinds
    `vmPtrCompoundAssign` (`lhs`, `idx`, `elemSize`, `subtract`) and
    `vmPtrIncDec` (`pre`, `inc`, `lhs`, `elemSize`), with `elemSize` an
    expression.
  - `vlaBoundExpr bound size rest`: the bound of a variable length array in
    a type name inside an expression (`sizeof (int[e])`, a cast, a compound
    literal or `va_arg` type): `size` is stored in the hidden `bound`, as
    by a `vlaBound` statement, then `rest` gives the value. It is an
    ordinary subexpression of the enclosing expression (C17 6.5p2, p3): in
    `sizeof (int[i++]) + i` the increment and the read of `i` are
    unsequenced (the interpreter now reports `ub unsequenced`). Before,
    the bounds were set by a synthesised statement expression,
    `(({ __vla_bound.N = e; }), rest)`, which a consumer could not tell
    from one the program wrote. The evaluation of a `typeof` operand of
    variably modified type in such a type name is still
    `(({ (void) y; })), rest`. JSON kind `vlaBoundExpr` (`bound`, `size`,
    `rest`).

  `WellTyped` has a rule for each (`ExprWT.vmPtrCompoundAssign`,
  `vmPtrIncDec`, `vlaBoundExpr`), and the checker and its soundness proof
  cover them. `--emit=c` prints the first two as the operators, and a
  `vlaBoundExpr` as `((__vla_bound_N = e), rest)`, which elaborates to it
  again (a comma whose left operand assigns a `size_t` local named
  `__vla_bound...`, in the reserved name space, sets that bound); with the
  `vla` profile, none of the three appears.
- Variably modified types (#141, #150; no AST change): `sizeof *p` (and
  `sizeof (*p)[0]`) of a variable length array now evaluates its operand
  when the pointer `p` is volatile, since reading it is a side effect, as
  GCC does; and a jump into the scope of a typedef of variably modified
  type that sets no bound of its own (`typedef Row Alias;`) is now rejected
  (`stmt.jump-into-vm-scope`), as is one into any other variably modified
  identifier's. Such a typedef still has no statement in the AST.
- Atomic buffer forms (#154; decision 36, the AST modified in place in
  version 1): `atomicLoad`, `atomicStore`, `atomicExchange` and
  `atomicCompareExchange` have a new last field `buffer : Bool`, in JSON
  the optional member `"buffer": true` (absent means `false`). It marks
  the forms of GCC's generic builtins (`__atomic_load`, `__atomic_store`,
  `__atomic_exchange`, `__atomic_compare_exchange`), which copy bytes:
  indeterminate bytes, and a `_Bool`'s bytes other than 0 and 1, are
  copied, not read as values (`docs/AST.md`, *Atomic operations*). With
  `buffer`, the value operand (`val`, `desired`) is the lvalue conversion
  of the buffer, which `WellTyped` now requires. A backend may implement a
  buffer form as a typed access of an object only where the bytes are a
  value of the type; the interpreter copies the bytes, and `--emit=c`
  prints the generic builtin. Documents written before have no `buffer`
  members, so they decode as typed accesses, their meaning then:
  regenerate them.
- Write-back compare-exchange (#163; the AST modified in place in version
  1; changes the `WellTyped` judgement): `atomicCompareExchange` has a new
  last field `writeBack : Bool`, in JSON the optional member
  `"writeBack": true` (absent means `false`). With it, the object's old
  value is written to `expected` when the exchange happens too, not only
  when it fails, so that `expected` holds the value read from the object,
  with its own provenance (`docs/AST.md`, *Atomic operations*).
  `__sync_val_compare_and_swap` on a lock-free object sets it: its result,
  the compound literal's value, is now the object's old value on success
  too, not the `expected` operand, which may be a pointer with the same
  address but another provenance. `WellTyped` (`AtomicCmpxchgOK`) requires
  `writeBack` to be on an integer or pointer object, with `seqCst`
  orders, without `buffer`.
  Documents written before have no `writeBack` members: regenerate them.
- `__sync_val_compare_and_swap` on an object that is not lock-free (#163;
  no new constructor or member, no `WellTyped` change): such as a pointer
  member of a packed structure. It was a call of the generic
  `__atomic_compare_exchange` followed by the value of a compound literal
  holding the expected operand, which the call does not write on success,
  so the result was the expected operand. It is now the operands bound
  to `__atomic_tmp.N` temporaries, then (a comma expression) a statement
  expression: a call of `__atomic_load` into a temporary `v`, then
  `while (v == e && !__atomic_compare_exchange(n, p, &v, &d, 5, 5));`,
  with value `v`, the
  value read from the object, with its own provenance (`docs/AST.md`,
  *Builtins*). `__sync_bool_compare_and_swap` is unchanged.
- Volatile `atomic_flag` accesses (#177; no new constructor or member):
  the byte that `__atomic_test_and_set` and `__atomic_clear` access, and
  so `atomic_flag_test_and_set` and `atomic_flag_clear` (and their
  `_explicit` forms), which GCC's `<stdatomic.h>` maps to them, is now a
  `volatile unsigned char` lvalue also when the argument points to an
  `atomic_flag` that is not volatile, or is a `void *`, as the standard
  operations' `volatile atomic_flag *` parameter makes it (C17 7.17.8).
  Before, it was volatile only when the argument's pointee was. The GNU
  builtin on a `_Bool` or character object that is not volatile still
  accesses it through a non-volatile lvalue.
- Declaration points (#60; no new constructor, JSON stays at version 1):
  every automatic object declared without an initialiser now has a
  `Stmt.init name #[]` statement where it is declared (C17 6.8p3). Before,
  there was none. Reaching it, also again by a backward `goto`, makes the
  object's value indeterminate (6.7.9p10). The interpreter now reports
  `ub indeterminate-read` for a read after such a second pass. A backend
  that runs `init` by performing its steps does nothing for it, which is
  more defined than C but still correct for every defined program. An
  initialiser always has at least one step now, so `init x #[]` only ever
  means "no initialiser". A variable length array still has only its
  `vlaAlloc`, and a block-scope `static` object no statement. A variably
  modified object, such as a pointer to a VLA, without an initialiser has
  its `vmDecl` and then the `init`. `--emit=c` prints such a declaration
  where it was, not at the start of its block. `ForInit.decl` blocks for
  `for (int i; ...)` now hold that `init` before the loop.
- Pointer-to-`_Bool` conversions in static initialisers (#68): the typed
  form of a `_Bool` object, `_Bool` element or `_Bool` bit-field
  initialised from a pointer constant (`static _Bool b = &a[3];`) is now
  `scalar (conv toBool p)`, with `p` the pointer constant as for a pointer
  object (its conditions folded). Before, it was `intConst 0` or `1`.
  `flat` still holds the value, 0 or 1. The elaborator and the checker
  (`scalarWrites`, `bitFieldInit`, through `WellTyped.ptrTruth`) apply the
  pointer-object rules to `p`: an address constant (6.6p9), not of a
  thread-local object nor of an undefined weak symbol, built by
  `ptrAdd` (6.5.6p8) as for a pointer initialiser. So a consumer can check
  the address arithmetic itself. A `_Bool` initialiser that is not a
  pointer conversion is still folded (`!!&a[3]` is `intConst 1`). A
  symbol that a later declaration makes weak gives `intConst 1`, GCC's
  value. In every static pointer initialiser (pointer, `pointerToInt` and
  `toBool` operands), a conditional with a constant condition now keeps
  only its selected arm, so a dead arm naming an automatic object
  (`1 ? &g : p`) no longer fails the checker. The checker now rejects a
  static initialiser that names a thread-local object anywhere, a
  condition included (`WellTyped.scalarAddrsOK`). It also requires an
  `init` to name a local of its innermost block or statement expression,
  never a parameter (`Env.blockLocals`).
- Builtins for fortification and overflow (#100, #104, #110; additive
  within version 1 of the AST and its JSON; `docs/AST.md`, *Builtins*). A
  `match` on `Builtin` needs four new cases:
  - `overflowP op signed width`: `__builtin_{add,sub,mul}_overflow_p(a,
    b, c)`, true when the exact `a op b` is outside the range of a signed
    or unsigned `width`-bit integer (`c`'s type, or its bit-field's
    width). `a` and `b` are evaluated, and nothing is stored. **`c` is not
    evaluated when it has no side effect** (`Expr.effectFree`), and
    otherwise only for its side effects. When `a` and `b` are constant and
    `c` has no side effect, the call is an integer constant expression
    (`Check.iceVal`), folded where one is required; the node stays. JSON
    `{"kind":"overflowP","op":O,"signed":B,"width":N}`.
  - `objectSize type dynamic`: `__builtin_object_size(p, type)` and
    `__builtin_dynamic_object_size`, of type `size_t`. **The operand `p`
    is not evaluated.** A core may always give the unknown answer,
    `(size_t)-1` for types 0 and 1 and 0 for types 2 and 3 (as the
    interpreter does), or any correct bound. The operand has exactly type
    `const void *`. JSON
    `{"kind":"objectSize","type":N}`, with `"dynamic":true` when set.
  - `vaArgPack` (`__builtin_va_arg_pack()`, type `void`, no operands): the
    last argument of a call, at or after the callee's `...`, in a variadic
    function that is an inline definition only (`definition =
    .inlineOnly`); it passes the variadic arguments of the enclosing
    call. `vaArgPackLen` (`int`) is their number. A core that never
    inlines inline-only definitions never meets either (a call may use
    the external definition, C11 6.7.4p7). JSON `{"kind":"vaArgPack"}`,
    `{"kind":"vaArgPackLen"}`. `Expr.passedArgs` gives a call's arguments
    without a trailing pack.
  - The typed overflow builtins (`__builtin_sadd_overflow`,
    `__builtin_umulll_overflow`, ...) are `overflow op` nodes with operands
    converted to GCC's fixed types; the name tells them apart, and the
    checker requires a typed name to match the node's operation and types.
  - `__builtin___memcpy_chk` and the other checking builtins
    (`Ast.chkBuiltinNames`) are plain `call` nodes of glibc's `__memcpy_chk`
    and the rest, with GCC's prototypes, like the libc builtins. The libc
    of the core must provide them (glibc does). `--reject=libc-builtin`
    (#114) rejects them too, and `__has_builtin` is then 0 for them.
  - `bswap`, `clz`, `ctz` and `popcount` of a constant are now integer
    constant expressions, folded wherever one is required (`case` labels,
    array sizes, static initialisers), except `clz` and `ctz` of 0. The
    `WellTyped` constant-expression specification (`iceVal`, `iceForm`) and
    the constant-folding proofs cover them.
  - `-U_FORTIFY_SOURCE` stays the default of the external preprocessor,
    but `-D_FORTIFY_SOURCE=N -D__OPTIMIZE__` now enables glibc's
    fortification wrappers, which elaborate (`docs/PREPROCESSING.md`,
    *Fortification*).
- Alignment specifiers per declaration (#111): `DeclLoc` has two new
  fields, `alignas : Option Nat` and `gnuAligned : Option Nat` (JSON
  `"alignas":N` and `"gnuAligned":N`, optional members after `implicit`,
  absent when none; a document without them decodes as before, with no
  specifiers). `alignas` is the largest `_Alignas`/`alignas` of that
  declaration (`_Alignas(0)` alone gives none), `gnuAligned` the largest
  `aligned` attribute on the declared entity; a declaration with both
  records both. `GlobalVar.align` (effective) and `explicitAlign` (the
  largest over all declarations) are unchanged. To check C11 6.7.5p7
  across units, compare the `alignas` of the declarations with the
  definition's, and treat `gnuAligned` as a minimum. The decoder rejects
  alignments that are not powers of 2, `alignas` on a function's
  declaration, and a declaration's alignment above its object's
  `explicitAlign`. A structure literal of `DeclLoc` is unaffected (the
  fields have defaults); a `match` on its fields by position is not.
- Three new profile classes (#114), in `--reject=all`: `mode`,
  `machine-constraint` and `libc-builtin` (`ProfileFeature.modeAttr`,
  `machineConstraint`, `libcBuiltin`; `docs/INTERFACE.md`, *Elaboration
  profiles*). A program that elaborated under `--reject=all` and uses a
  `mode` attribute that changes a type outside system headers, an `asm`
  constraint letter other than `r`, `m`, `i`, `n` and the matching
  digits, or a libc builtin (`__builtin_strlen`, `__builtin_memset`, ...;
  so also glibc's `CPU_ZERO`) is now rejected, with `profile.CLASS`; under
  `mode` the unknown modes (`XF`, vector modes) are `profile.mode` rather
  than `unsupported.attribute`, and on AArch64 under `machine-constraint`
  `N` is `profile.machine-constraint` rather than
  `unsupported.asm-constraint`. Under `libc-builtin`, `__has_builtin` is 0
  for the libc builtins with both preprocessors, and
  `__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__` is predefined (1). A `match` on
  `ProfileFeature` needs the new cases. The features header's text
  changed, so its cache directory (`Headers.dirName`) is a new one.
- `asm` constraints as written (#114): `AsmOutput` and `AsmInput` have a
  new last field, `written : Option String` (JSON `"written":S`, optional,
  absent when none), the constraint as written when it is not the
  rendering of `constraint`: x86-64's `N` resolved (`"Nd"` recorded as
  `"nd"` or `"d"`) or an immediate dropped from an output (`"=ri"` as
  `"=r"`). The decoder rejects a `written` equal to the rendering.
- Four new profile classes (#102), in `--reject=all`: `asm-label`,
  `register-variable`, `nonscalar-cast` and `bit-field-type`
  (`ProfileFeature.asmLabel`, `registerVariable`, `nonscalarCast`,
  `bitFieldType`; `docs/INTERFACE.md`, *Elaboration profiles*). A program
  that elaborated under `--reject=all` and uses one of these extensions is
  now rejected, with `profile.CLASS`; under `register-variable` and
  `nonscalar-cast` the never-supported global register variables and casts
  to a union are reported as `profile.register-variable` and
  `profile.nonscalar-cast` rather than `unsupported.global-register` and
  `expr.cast`. A `match` on `ProfileFeature` needs the new cases.
- A system header is now a file whose include context is one: the line
  marker that entered it (or returned to it) has flag 3, wherever the
  macros its tokens come from are defined (`Token.sysFile`). Before, a
  program's own file that expanded a system header's macro (`NULL`,
  `EOF`) counted as one, so in it warnings were not reported, GNU extensions were accepted in the ISO dialects, the
  `long double` of declarations was not rejected by `--reject=long-double`,
  and only the first use of each rejected class was reported
  (`Syntax.systemFiles`). `#pragma GCC system_header` in a header found
  outside the system directories no longer makes it a system header for
  these purposes (GCC treats the rest of the file as one).
- `#pragma STDC FENV_ACCESS` (ledger 26; `docs/AST.md`, *The
  floating-point environment*): `ExprNode.conv`, `arith`, `cmp`,
  `compoundAssign`, `incDec` and `builtin` have a new last argument
  `fenvAccess : Bool` (a `match` on them needs one more `_`): true on the
  floating-point operations in the scope of `#pragma STDC FENV_ACCESS ON`,
  which round in the dynamic rounding mode, raise their exception flags,
  and must not be folded or moved across one another or across calls. A
  program without the pragma has no flag set. In JSON, an optional member
  `"fenvAccess":true` on those six kinds, written only when true; JSON
  stays at version 1. `ON` used to be rejected (`unsupported.pragma`); a
  misplaced or malformed `FENV_ACCESS` pragma is now
  `pragma.fenv-access-placement` or `pragma.stdc-malformed`. The pragma
  itself is kept as any other (`Stmt.pragma`, `Program.pragmas`); `--emit=c`
  prints it from the flags rather than where it was written
  (`Pragma.EmitKind.fromFlags`).
- Decision 26 (four features no longer rejected; JSON stays at version 1):
  - `GlobalVar` has a new field `common : Bool := false` (JSON: the
    optional member `"common":true`, after `explicitAlign`, absent when
    false): the object is a common symbol (GCC's `common` attribute on its
    last tentative definition; `docs/AST.md`, *Objects*). Only an
    external, tentative, non-thread-local, non-weak object outside a named
    section is one (`GlobalWT.common`, checked). A core emits it as a
    common symbol and links common symbols as the ELF linker does
    (`docs/INTERFACE.md`, *Tentative definitions*); every other tentative
    definition stays an ordinary definition. `nocommon` is the default.
  - `__builtin_memset`, `__builtin_strlen` and the other libc string and
    memory builtins (`Ast.libcBuiltinNames`) are plain `call` nodes of the
    libc functions, with GCC's prototypes: no new `Builtin` constructor.
    The callee is the program's declaration of the function's name, if it
    has one (under its assembler name), and a call through an old-style
    declaration goes through a pointer to the prototype.
  - x86-64's asm constraint `N` (an unsigned 8-bit immediate) is resolved
    by the elaborator to `n` or dropped, so `AsmPlace` is unchanged; it is
    `unsupported.asm-constraint` on AArch64.
  - `mode(SF)` and `mode(DF)` (and `__SF__`, `__DF__`) give `float` and
    `double`; `mode(TI)` was already supported. A floating mode on another
    type, or an integer mode on a floating type, is the new error
    `attr.mode-type`.
- Source facts (#70, #101), additive within version 1 of the AST and its
  JSON, each omitted from the JSON at its default:
  - **Clobber spelling.** `AsmInfo.percentClobbers : Array Nat` (default
    empty; JSON `percentClobbers`, last, optional): the indices into
    `clobbers` of the clobbers written with a leading `%` (`"%rax"`),
    which `clobbers` lists without it. `--emit=c` prints them with it.
  - **Subscripts.** `ExprNode.deref` has a second field, `subscript :
    Bool` (JSON `subscript`, written only when true): true for `E1[E2]`
    (whose operand is the `ptrAdd` or `vmPtrAdd` of the pointer and the
    index, `i[p]` too), false for an explicit `*`, `->` and the frontend's
    own. The checker checks the operand of a subscript (`DerefOK`). A
    subscript of a pointer to function, which GCC rejects, is now rejected
    (`expr.subscript`). `--emit=c` prints subscripts as `p[i]`.
  - **`for` first clauses.** `Stmt.for` has a fourth field, `init :
    ForInit` (`none`, `expr`, or `decl objects`; JSON `init`, omitted for
    `none`), which says what the first clause of the loop is. The clause
    stays where it was, in the loop's own block before the loop, so the
    statement means what it did: a backend can ignore the field. A `for`
    with an expression clause, which used to be a block only when the
    clause made objects, is now always one, `block [] [expr e, for ...]`.
    The checker checks the placement and the clause's statements
    (`forInitsS`). A `for` declaration of only a tag, which GCC rejects,
    is now rejected (`stmt.for-decl`). `--emit=c` prints the clause in the
    header when it can (`for (int i = 0; ...)`).
  - **`__func__`.** `StringData.func : Bool` (default false; JSON `func`,
    written only when true) marks the array of a function's `__func__`
    (and `__FUNCTION__`, `__PRETTY_FUNCTION__`); every `stringLit` of its
    symbol is a use.
  - **Pragmas.** `Ast.Pragma` (`text`, the tokens after `pragma`, and
    `loc`). Pragmas outside function bodies, unknown ones included, are
    in `Program.pragmas` (JSON `pragmas`, optional), placed among the
    declarations by position; those inside bodies are a new statement,
    `Stmt.pragma directive` (JSON `{"kind":"pragma","directive":...}`),
    which does nothing; a pragma before a sub-statement and the statement
    become a `block` without objects. Rejected pragmas still leave no
    program, and the accepted ones that the frontend interprets keep
    their effect (`docs/AST.md`, *Pragmas*). `#pragma
    scalar_storage_order` is now rejected (`unsupported.pragma`), and the
    loop pragmas (`GCC unroll`, `ivdep`, `novector`) are accepted without
    a warning. `--emit=c` prints them in place in bodies and among the
    function definitions at file scope, as written only the `STDC`
    pragmas and loop pragmas directly before their loops; every other
    one is inert, `#pragma lean_cfront inert T`, which GCC ignores and the
    frontend accepts silently (`docs/INTERFACE.md`, *Who supplies
    what*).

- Transparent unions (GCC's `transparent_union`, which glibc's
  `<sys/socket.h>` uses with `_GNU_SOURCE`; `docs/AST.md`, *Transparent
  unions*; ledger 25) are accepted. `Composite.transparentUnion` marks
  one, whose first member has integer or pointer type and the union's
  size, and none of whose members is a structure, union or array; and
  `ConvKind.toTransparentUnion` is the conversion of a fixed argument of a
  prototyped call into it, which occurs nowhere else (`WellTyped` checks
  it as part of the call): its operand has the type of the values of a
  member (for a bit-field, GCC's type of them; for an atomic member, its
  non-atomic type; the first such member is the one set), the union's
  other bytes are indeterminate, and the argument is passed with the ABI
  of the first member. In JSON, the composite's optional
  `"transparentUnion":true` and the conversion kind
  `"toTransparentUnion"`; JSON stays at version 1. `--emit=c` prints the
  argument as written and the attribute on the definition. Linking does
  not compare transparency. GCC's compatibility of a function type with a
  transparent union parameter with one taking a member's type is not
  supported (`unsupported.transparent-union`).
- `long double` values (milestone 15), the AST and JSON shape (additive;
  format version 1): `FloatBits` has two new constructors, `x87Extended
  (bits : BitVec 80)` (the x87 80-bit extended format of `long double` on
  `x86_64-linux`) and `binary128 (bits : BitVec 128)` (`aarch64-linux`), and
  a `long double` constant is in the target's `long double` format (JSON:
  20 and 32 hexadecimal digits; the decoder takes the format from the
  program's `target`). `ArithKind` and `CmpKind` have a new constructor
  `longDouble` (JSON `{"kind":"longDouble"}`), arithmetic and comparison
  in that format. `DataItem` has `float80 bits` (16 bytes: the 10 of the x87
  pattern, little-endian, then 6 zero bytes of padding, which are part of
  the item) and `float128 bits` (16 bytes). On `x86_64-linux-ldbl64`
  nothing changes (binary64 patterns, `float64` items, the kind `double`).
  `FloatBits.ofNat`, `zero`, `signedZero`, `inf`, `qNaN`, `ofInt` and
  `convert` now take a `FloatFormat` instead of a `FloatKind` (the target's
  format for the kind: `Target.floatFormat`), and `FloatBits.format` gives
  a pattern's. See `docs/AST.md`, *Floating constants*.
- `long double` values on `aarch64-linux` (milestone 15): programs that
  compute with `long double` there, rejected before
  (`unsupported.long-double`), now elaborate, with the shapes above
  (`binary128` constants, `float128` items, the kinds `longDouble`); a core
  for AArch64 must implement binary128 arithmetic as GCC's run-time library
  does. `Target.floatSupported .longDouble` is true there
  (`Target.longDoubleValues`), `__has_builtin(__builtin_infl)` (and
  `huge_vall`, `nanl`) is 1, and `<math.h>`'s classification and comparison
  macros on a `long double` call functions of the frontend's header
  instead of glibc's `__fpclassifyl` and the like. `printf`'s `L` is
  interpreted there. `x86_64-linux` and `x86_64-linux-ldbl64` are
  unchanged.
- `long double` values on `x86_64-linux` (milestone 15): programs that
  compute with `long double` there, rejected before
  (`unsupported.long-double`), now elaborate, with the shapes above
  (`x87Extended` constants, `float80` items, the kinds `longDouble`).
  This is not an AST shape change: the constructors were added with the
  binary128 ones and JSON stays at version 1. A core for x86-64 must
  implement `long double` arithmetic as the x87 does at precision control
  64 (`lean-hardware-float`'s `X86Float.X87`). `Target.floatSupported
  .longDouble` is now true on every target (`Target.x87Values` is gone),
  `__has_builtin(__builtin_infl)` (and `huge_vall`, `nanl`) is 1, and
  `<math.h>`'s classification and comparison macros on a `long double`
  call functions of the frontend's header there too. `printf`'s `L` is
  interpreted (`%La` as glibc prints x87 values). `long double _Complex`
  stays rejected; `--reject=long-double` is unchanged.
- Bit-field values have GCC's types (`docs/AST.md`, *Types* and *The
  composite table*). A new integer kind `IntKind.bits (signed : Bool)
  (width : Nat)`, for widths below 128 other than 8, 16, 32 and 64, is
  GCC's integer type of exactly that width: the type of the value of a
  bit-field narrower than its declared type (`unsigned long f : 40`, `int
  g : 5`), stored as the standard type of the next width (its carrier).
  Above 32 bits it does not promote, so arithmetic on such a field is done
  and wraps at its width, with `ArithKind`/`CmpKind` at that width
  (`unsigned 40`); below, it promotes to `int`. It is also the type of
  objects declared with `typeof`, `typeof_unqual` or `__auto_type` of such
  a value, as in GCC, and may appear in any type (member, parameter,
  pointer target); the checker rejects a `bits` kind of another width. In
  JSON it is its carrier kind with an optional member `width`
  (`{"kind":"int","k":"ulong","width":40,...}`); JSON stays at version 1.
  A 64-bit field of a 128-bit type promotes to `long` or `unsigned long`.
  The values of assignments, compound assignments, increments and
  decrements of bit-fields, and comma and statement expressions ending in
  one, now promote by the field's width too (an `intPromotion` conversion,
  so `(0, s.f) - 4` is `-1` for an `unsigned f : 5` holding 3, as in GCC),
  and `_Generic`, `sizeof`, `__alignof__`, `typeof` and `__auto_type` see
  GCC's type of the field (an `unsigned long f : 8` is an `unsigned char`,
  an `int g : 5` a `bits true 5` of size 1). A `++` or `--` of a field
  with a promotion by width must compute at that width (`IncDecOK` no
  longer accepts the declared type). A default argument promotion of a
  value of a `bits` kind converts it to its carrier. `typeof` of a
  bit-field is now an error (`expr.typeof-bitfield`). The read of a
  `constexpr` bit-field member is now an `intConst` of GCC's type of the
  field, so the constant-folding theorem covers it. `--emit=c` spells a
  `bits` kind through a generated structure `__lcf_bits`
  (`__typeof__((0, ((struct __lcf_bits *)0)->__u40))`), and prints a
  128-bit constant in the range of `long long` as a cast of one. The
  interpreter reports an object of a `bits` type holding a value outside
  its range (`ub invalid-bits`).

- Variadic embedder builtins (#77): `Ast.BuiltinDecl` has a new field
  `variadic : Bool` (default false; JSON `variadic`, optional, written only
  when true, in the environment's JSON and the AST's `builtins`): a call
  may pass any number of further arguments after the parameters, each
  given the default argument promotions as for the `...` of a prototype,
  so `builtin .embedder args name` can have more arguments than the
  declaration has parameters. JSON stays at version 1.
- Explicit object alignment (#77): `GlobalVar` and `LocalVar` have a new
  field `explicitAlign : Option Nat` (JSON `explicitAlign`, optional,
  omitted when none), the alignment the declarations give the object with
  `_Alignas` or an `aligned` attribute on the object (the largest), even
  when it equals the alignment it has anyway, so `_Alignas(16) char
  g[16];` (16 is the x86-64 array minimum) is told from `char g[16];`.
  `_Alignas(0)` and aligned typedefs do not count. With one, the ABI's
  array minimum does not apply, block-scope statics included (they used to
  get it: `static _Alignas(4) char a[16];` in a function is now aligned to
  4, as in GCC); a redeclaration in an unselected `_Generic` association
  counts. `--emit=c` declares such objects with `aligned(N)` of their
  alignment, so the output's explicit alignment is the alignment (the same
  as the original's when the request was the alignment). JSON stays at
  version 1.
- Linkage facts of declarations (#77): the entries of `declLocs` (on
  `GlobalVar` and `FunctionDecl`) are now records, `Array DeclLoc` instead
  of `Array SrcPos`: each has the position `loc`, the `scope` (`file` or
  `block`), its own `status` (`definition`, `tentative` (6.9.2) or
  `declaration`; the entity's `status` combines them) and the
  storage-class specifier as written, `storage` (`extern`, `static` or
  `none`), and `implicit` (JSON only when true) for an implicit function
  declaration (at block scope, or at file scope in a type there). The
  decoder rejects facts impossible for the entity. In JSON each entry is
  `{"loc":P,"scope":...,"status":...,"storage":...}` where it was `P`; a
  consumer of the positions reads `loc`. A record rather than a parallel
  array keeps each declaration's facts with its position, and leaves room
  for optional members. JSON stays at version 1.
- Cast expressions (#77): `ExprNode.conv` has a third field, `fromCast :
  Bool` (JSON `fromCast`, optional, written only when true), set on the
  one conversion node of each cast expression (C11 6.5.4) and on no other,
  so that `(char *)vp` and the implicit conversion of `char *q = vp;`
  (both `pointerToPointer`) can be told apart. A `match` needs the extra
  pattern. The identity casts of #44 are `conv cast` nodes with the flag;
  a `conv cast` without it is a conversion the frontend inserts, between
  arithmetic types. The checker rejects the flag on a kind a cast does not
  perform (`ConvKind.castable`: not `lvalue`, the decays, the promotions,
  `usualArith` or `assign`) and an identity `cast` without it; a floating
  constant in an integer constant expression must be the operand of a
  flagged conversion (6.6p6), in the checker and the elaborator. `--emit=c`
  prints every flagged conversion as a cast, and makes most implicit
  conversions casts too, so the flag survives the round trip but may be
  gained (`docs/AST.md`, *Conversions* and *--emit=c*). JSON stays at
  version 1.
- Explicit register variables: `LocalVar` has a new optional last field
  `asmRegister : Option String` (JSON `asmRegister`, a string, omitted when
  none; version 1), the canonical register (`r10`, `rax` for `"eax"`, `x0`
  for `"w0"`, `v0` for `"d0"`) of a local declared `register T x
  __asm__("reg")`. Such a local is an ordinary automatic object, never a
  parameter, never address-taken, never `volatile` or `const`, and of its
  type's own alignment, without `explicitAlign`; an `asm` operand is never an expression of one
  other than the variable itself; when it is itself an operand of an
  extended `asm` (an output that is the variable, or an input that is its
  lvalue conversion) and the constraint allows its register, a backend must
  put the operand in that register (`docs/AST.md`, *Explicit register
  variables*, which also says why keeping the value as an ordinary object
  refines GCC, whose register may be clobbered between the assignment and
  the `asm`). AArch64's `r0`–`r30` and `wsp` are now `unsupported.asm-clobber`
  (GCC accepts them) instead of `asm.clobber`. New diagnostic identifiers
  `asm.register-name`, `asm.register-clobber`, `asm.register-conflict`,
  `unsupported.asm-register`, `unsupported.asm-register-operand` and
  `unsupported.global-register`; an `asm` label on a block-scope `register`
  object is no longer `unsupported.asm-label`, and one on a K&R parameter
  declaration, which was ignored (as GCC ignores it), now is.
- `--reject=long-double` (#79) now also rejects `long double` in type
  positions that are not values (declarations, prototypes, members,
  casts, `sizeof`/`_Alignof` operands, compound literals, `_Generic`
  associations), on every target, except in system headers; a program
  that declares but never computes a `long double` and elaborated under
  `--reject=all` before is now rejected with `profile.long-double`. The
  class's message says "rejects long double" (was "long double values").
- 64-bit `long double` (#48): a new built-in target `x86_64-linux-ldbl64`
  (`Target.all` has three entries), and `Target` has a new field
  `ccFlags` (the host compiler's options for the target, compared by
  `Target.sameFacts`). On that target the AST has values of type `long
  double`: `floatConst` of type `long double` holds a `binary64` pattern
  (JSON as for `double`; the decoder accepts it), its static data is a
  `float64` item, and its `arith`, `cmp`, conversion and other nodes use
  the kind `double`. On the other targets nothing changes.
- Free floating results (#51): `GlobalInit` has a new optional field
  `freeFloat` (JSON `freeFloat`, a position, absent when none; version 1),
  the first floating operation of the initialiser whose result C does not
  determine. The `--run` report has a new second line, `floating: forced`
  or `floating: free FILE:LINE:COL` (`docs/INTERP.md`, *The report*):
  tools that parse the report must skip it. `Interp.Result` and
  `Observation` have a new field `freeFloat`.
- Declaration and definition positions (#47): `GlobalVar` and
  `FunctionDecl` have a new field `declLocs : Array SrcPos` (JSON
  `declLocs`, optional, omitted when empty), the positions of all the
  entity's declarations in source order, block-scope `extern`
  declarations, tentative definitions, the definition and redeclarations
  in unselected `_Generic` associations included (so `loc` is among them,
  and `outputLoc` too except when it is the enclosing function's position
  for a block-scope thread-local or `section` object). `Composite` and `EnumInfo` have
  `defRange : Option SrcRange` (JSON `defRange`, `[start, stop]`,
  optional), the definition from its keyword to the closing brace, whose
  `stop` is where the type is completed (a nested definition's comes
  first). In the CST, `StructSpec.mk` and `EnumSpec.mk` have a last field
  `close`, the closing brace's location, or the keyword's for a
  specifier without a body (a `match` needs the extra pattern). JSON stays at version 1.
- Type queries and identity casts (#44): new expression kinds
  `sizeofType operand value` and `alignofType operand value` (JSON
  `sizeofType`/`alignofType` with `operand` and `value`), the constant
  `sizeof` and `_Alignof`, which used to be `intConst`s, and `vlaSizeof
  operand size` (JSON `vlaSizeof` with `operand` and `size`), the
  `sizeof` of a variable length array, wrapping the size expression that
  used to stand alone; all `size_t` rvalues. For `sizeof expr` the operand
  is the expression's type (the expression itself, which is not
  evaluated, is not kept); a variably modified operand type that is not a
  VLA has `[*]` bounds. `__alignof__` of an object declared with another
  alignment stays an `intConst`. Both constant forms are integer constant
  expressions wherever one is required, and static data hold their values.
  An explicit cast that needs no conversion (to a structure, union or
  pointer type that is the operand's, typedefs included) is now a `conv
  cast` (it used to vanish); `(void *)(void *)0` is still a null pointer
  constant. A consumer that matched `intConst` for `sizeof`, or the bare
  size expression of a VLA `sizeof`, needs the new cases; one that folds
  should take `value`, and one that evaluates `vlaSizeof` its `size`.
  JSON stays at version 1.
- Embedder builtins and builtin spellings (#46): `ExprNode.builtin` has a
  third field, `name`, the callee as written (`__builtin_clzl` or
  `__builtin_clzll`, both `clz 64` on LP64; JSON `name`, always written,
  optional on reading); a `match` needs the extra pattern. `Env` and
  `Options` have a new field `builtins : Array Ast.BuiltinDecl` (default
  none): builtins the embedder declares, with `typed`, `scalar` or
  `common` parameters and a `typed` or `common` result, the common type
  being the usual arithmetic conversions or the composite pointer type of
  the `common` arguments (`docs/INTERFACE.md`, *Embedder builtins*). A call
  of one is `builtin .embedder args name` (new `Builtin.embedder`), and
  `Program.builtins` records the declarations (JSON `builtins`, optional,
  omitted when empty); the environment's JSON has an optional `builtins`
  member, always written. A `BuiltinType.pointer` carries
  `BuiltinQuals` (`const`, `volatile`, `restrict`), not `Quals`, so a
  pointee alignment is not representable. The interpreter does not run them
  (`embedder-builtin`); the linker merges them by name. JSON stays at
  version 1.
- `Quals` has a new field, `align : Nat` (default 0; #45): the alignment
  of an aligned typedef or pointer declarator (`docs/AST.md`, *Types*:
  aligned types). It takes part in `Quals` equality and `QualType.same`
  but not in compatibility; `Quals.isNone` still means no C qualifier, and
  `Quals.cvr` drops the alignment. Objects, members and composites already
  record the alignments it gives, so a consumer that reads those needs
  nothing new; one that computes the alignment of a type itself must take
  the larger of the type's and `quals.align` (also for array elements).
  The JSON encoding stays at version 1: `quals` has an optional `align`
  member. `Standard` has a new first constructor, `c99` (a `match` needs
  the case), and `-fpermissive` now also downgrades `init.string-too-long`.
- `-fpermissive` also downgrades `conv.pointer-to-int` and
  `const.escape-out-of-range` (#78): a program accepted under it may have
  a `pointerToInt` conversion where the source has no cast, and character
  constants and strings whose out-of-range escapes were truncated. A
  static integer initialiser `(int)(void *)0` (an integer-valued pointer
  constant converted to an integer narrower than a pointer), which used
  to be rejected, is now its integer constant.
- AST additions (#91), for `x += p` on an integer and a pointer under
  `-fpermissive`: the expression node `intPtrAddAssign lhs ptr elemSize
  fromCompute` (JSON `intPtrAddAssign` with `lhs`, `ptr`, `elemSize` and
  `fromCompute`) and the read-modify-write operation `AtomicRMWOp.intPtrAdd
  elemSize fromCompute` (JSON `intPtrAdd`). A `match` on `ExprNode` or
  `AtomicRMWOp` needs the new case; JSON stays at version 1.
- A new profile class, `annex-f` (`ProfileFeature.annexF`; #50): a core
  whose floating-point semantics are not Annex F's (an out-of-range
  floating-to-integer conversion is undefined, C11 6.3.1.4p1) selects it
  so that no Annex F conformance macro is predefined. It is the only class
  with no `profile.*` diagnostic, and `--reject=all` now includes it, so
  under `all` `__STDC_IEC_559__` is no longer defined. A `match` on
  `ProfileFeature` needs the new case.
- `#pragma STDC FENV_ROUND` other than `FE_TONEAREST` or `FE_DYNAMIC` is
  now an error (`unsupported.pragma`; #49), where it used to be ignored.
  (`#pragma STDC FENV_ACCESS ON`, rejected for a while, is now supported:
  see the first note.)
- The library entry point is `LeanCFrontend.elaborate : Env → String →
  (file : String := "<input>") → Except (Array Diagnostic) Elaborated`
  (#38; PLAN.md, *Outputs*, since #43), replacing the earlier
  `Options → String → Except (Array Diagnostic) Program`: an `Env` carries the
  search list and the header files as well as the options, and
  `Elaborated` carries the warnings with the program. The closest pure form
  of PLAN.md's signature is `LeanCFrontend.elaborateOpts : Options → String →
  Except (Array Diagnostic) Ast.Program` (the built-in preprocessor and
  the frontend's own headers only; options that select the external
  preprocessor fail with `cpp.external-unavailable`). `Env.toJson` and
  `Env.render` return `Except String _`: they fail for a target that is
  not built in. `FileEntry` has a `readable` field (default `true`). It is pure (it reads
  only `Env.files` and the frontend's own headers, from memory);
  `elaborateIO` reads the disk. Changes for code that uses the
  preprocessor's internals: `InternalCpp.PPM` takes the state token `ω`
  (`PPM ω`; `PPM IO.RealWorld` is the old monad), files are read through
  `InternalCpp.Host ω` (`St ω` has a `host` field), `Config` has no
  `queries` field (a `QueryMode` is passed to `preprocessTokens` and
  `runEnvIO`, and becomes `Host.query?`), and `InternalCpp.configFor` is
  replaced by `Env.config` and `InternalCpp.envOf`. `InternalCpp.runWith`,
  `run` and `preprocessTokens` keep their signatures.
- Elaboration profiles (#40): `Options` and `Env` have a `profile` field
  (default: rejects nothing, so nothing changes without it), and
  `predefinedMacros` an optional profile argument. New diagnostic
  identifiers `profile.stmt-expr`, `profile.switch`, `profile.vla`,
  `profile.atomics`, `profile.thread-local`, `profile.complex`,
  `profile.int128`, `profile.long-double`, `profile.bitint` and
  `profile.memcpy`; under a profile that rejects `long-double` or `bitint`
  they replace `unsupported.long-double` and `unsupported.bitint`. Rejecting
  thread-local storage does not define `__STDC_NO_THREADS__`, which C11
  ties to `<threads.h>`, not to `_Thread_local`. `_BitInt(N)` now parses
  (and is rejected by the elaborator) instead of being a parse error.

- Milestone 13 additions: `AsmInfo` and `FileAsm` have a new optional
  field `bytes` (JSON `templateHex`, lowercase hexadecimal, absent when the
  template is UTF-8; version 1), the template's exact bytes when they are
  not UTF-8, and `template` is then their lossy decoding: a backend must
  emit `bytes` when present. `AsmTarget` has new fields `punctuation`,
  `unsupportedPunctuation` and `symbolicImm`. An `i` input on x86-64 may be
  a pointer constant or one converted to an integer of pointer size (not
  only an `intConst`), and an input with an immediate place whose
  registers the clobbers all take is an `intConst`. An immediate among an
  output's places is dropped (`"=ri"` is recorded as `"=r"`). A write-only
  output whose constraint allows a register may be an aggregate in memory
  (`"=rm"` of a 24-byte structure). Templates may contain the target's
  punctuation operands (`%;` and others on x86-64). `GlobalVar` and
  `FunctionDecl` have a new optional field `outputLoc` (JSON `outputLoc`,
  a position, absent when none; version 1): where GCC at `-O0` outputs the
  object or defined function among the file-scope `asm` and the other
  definitions, when that is not `loc` (an object's first definition,
  tentative or not, or first declaration that is thread-local or has a
  `section`; a function's earlier declaration with a `section`;
  `docs/AST.md`, *Objects* and *Functions*). A consumer that orders
  file-scope `asm` among the objects uses `outputLoc` when present, else
  `loc`.
- Milestone 10 completion: a new statement `vmStatic symbol type` (JSON
  kind `vmStatic` with `symbol` and `type`, version 1) marks where the
  declaration of a lifted block-scope `static` of variably modified type is
  reached, with its type as declared. Such a global (linkage none) may now
  have a variably modified type with `[*]` bounds (`int (*)[*][*]`), so a
  consumer that assumed globals never have variably modified types must
  treat these as the pointers they are (their layout does not depend on
  the bounds). Atomic arithmetic on a pointer to a VLA is an `atomicRMW`
  with `ptrAdd 1 subtract` of a run-time byte offset. `va_arg` of a VLA
  type is now `expr.va-arg-type`, and of any other array type
  `unsupported.va-arg-array` (it used to fail in the checker). In a static
  initialiser, a cast to a variably modified type evaluates no bounds and
  is a cast to the type with its VLAs incomplete or its bounds `[*]`, so an
  expression may now have a type with `[*]` there. `--emit=decls` numbers
  same-named lifted statics of variably modified type separately (`x#v0`).
  The checker now requires exactly one `vmStatic` per global of variably
  modified type, and checks a file-scope `asm`'s `bytes` as a statement's.
  Such a cast is accepted in a file-scope static initialiser too, and
  `_Atomic` pointers to VLAs may be lifted statics (and parameter types
  erase their bounds through `_Atomic`). A conditional on the address of a
  weak symbol the unit does not define is no longer constant (in a static
  initialiser or an `i` operand). A symbolic immediate reads no object
  (its named constants are folded, and the checker rejects a load), and
  may be an `i` input whose registers the clobbers take when it has no
  pointer arithmetic (`"ai"(&g)` with `eax`).
- Release tags (README, *Releases*; #35): none yet. Tags start once
  PLAN.md's *Definition of done* is met apart from items blocked
  upstream, one per Lean stable release and release candidate. Until
  then, pin a commit of `main`.
- Floating constants (#41): `floatConst` holds a `FloatBits` (`binary32
  (b : BitVec 32)` for `float`, `binary64 (b : BitVec 64)` for `double`)
  instead of a `Nat`, and so do both parts of `complexConst`; the data
  items `float32` and `float64` hold a `BitVec 32` and a `BitVec 64`.
  `WellTyped` requires the constructor to match the node's type. The JSON
  encoding is unchanged (version 1); its decoder now refuses a floating
  constant whose type is not `float`, `double` or their complex types, or
  whose pattern does not fit the format. `long double` values remain
  unsupported (`docs/AST.md`, *Floating constants*, for the planned
  representation). `lean-c-frontend` now depends on `lean-hardware-float`
  (Lake requirement `hardwarefloat`, pinned to a commit of its `main`), which
  every floating computation goes through. The constant-folding theorem
  `constFold` no longer has the hypothesis `StdFloat` (`float` and `double`
  are binary32 and binary64).
- Milestone 14 (complex arithmetic): a new type constructor `CType.complex
  k` (layout `Target.complexLayout`: two parts, aligned as the part), the
  arithmetic and comparison kinds `complexFloat` and `complexDouble`, the
  nodes `complexConst re im` and `complexPart imag e`, and the builtin
  `complex`. A real operand of a complex `+ - * /` keeps its real type
  (the mixed operations of Annex G), and a complex compound assignment's
  result has the complex type whatever its `computeType`; `WellTyped`
  requires an operand of complex arithmetic not to be an implicit
  (`usualArith`) conversion from a real type, and a complex compound
  assignment's `toC` and `fromC` to be `usualArith` and `assign` (or
  `toBool`). A complex object's static data is two `float32` or `float64` items. See
  `docs/AST.md` (*Complex types*, *Complex arithmetic*) and
  `docs/INTERP.md` (*Complex multiplication and division*); the JSON
  encoding (still version 1) has the type kind `complex`, the kinds
  `complexFloat` and `complexDouble`, the builtin `complex` and the nodes
  `complexConst` and `complexPart`.

- Milestone 10 (variably modified types): new `ArrayLen`s `variable bound`
  (the length is held by a hidden `size_t` local) and `unspecified` (`[*]`,
  in function types' parameters only), new expression nodes `vmPtrAdd` and
  `vmPtrDiff` (pointer arithmetic scaled by a size expression) and new
  statements `vlaBound`, `vlaAlloc`, `vlaFree` and `vlaExit`; the JSON
  encoding stays at version 1 with these kinds added. VLA objects are in
  `FunctionBody.locals` but in no block's `locals`: the core allocates them
  at `vlaAlloc` and needs a dynamic stack area for that (`docs/INTERFACE.md`,
  *Variable length arrays*). Identifiers beginning with `__vla_bound` are
  reserved: the elaborator reads them back as bounds (`docs/AST.md`,
  `--emit=c`). A statement `vmDecl name` begins the scope of an automatic
  object of variably modified type that is not a VLA (a pointer to one);
  it does nothing at run time. Declaration statements (`vlaBound`,
  `vlaAlloc`, `vmDecl`) are direct statements of a body, never under a
  label. A block-scope `static` object of variably modified type is a
  global of linkage none whose type has its VLAs incomplete (`int (*)[]`)
  or, when that is not a type, its bounds `[*]` (`int (*)[*][*]`), referred to in the function as
  `*(int (**)[n])&g`, and its declaration is a `vmStatic` statement; an
  old-style parameter of variably modified type has an incoming type with
  its bounds, and `--emit=c` prints it as a pointer to an incomplete
  array, or `void *`.
- Milestone 13 (inline assembly): a new statement `Stmt.asm info outputs
  inputs` (`AsmInfo`, `AsmOutput`, `AsmInput`, and `AsmConstraint`,
  `AsmPlace`, `AsmReg` and `AsmOutputMode` in `LeanCFrontend/Asm.lean`), a new
  program field `fileAsms`, and a new `Target` field `asm` (`AsmTarget`:
  register classes with their registers, and clobber names). The JSON
  encoding gains a statement kind `asm` and an optional top-level member
  `fileAsms` (absent means none; it is omitted when empty, so a program
  without file-scope `asm` is encoded as before, and a document without it
  decodes); it stays at version 1. With file-scope `asm`, `--emit=c`
  prints the function definitions in definition order with the `asm`
  among them (by `loc.offset`). `--emit=summary` lists each function's
  `asm` statements and the file-scope `asm` text. `--emit=c` prints the
  `va_list` structure typedef for AArch64 too (`typedef __builtin_va_list
  __lcf_va_tag;`), which the AArch64 asm round trip needs.

- Milestone 9 (threads and atomics): a new type
  constructor `CType.atomic base size align` (the `_Atomic` qualifier is not
  in `Quals`), new expression nodes `atomicLoad`, `atomicStore`,
  `atomicExchange`, `atomicRMW`, `atomicCompareExchange`, `atomicFence` and
  `atomicSignalFence` with `MemOrder`s, and `GlobalVar.threadLocal` now set
  (with `tlsModel` only on thread-local objects). Every read or write of an
  atomic object is one of these nodes, never a `conv lvalue` or `assign`;
  objects that are not lock-free are accessed through calls of the generic
  `libatomic` functions, which appear in `functions`. `__STDC_NO_ATOMICS__`
  and `__STDC_NO_THREADS__` are no longer defined, and
  `__has_extension(c_atomic)` is 1. `--emit=summary` lists
  each function's atomic operations and marks thread-local objects;
  `--emit=data` gives thread-local objects the kinds `tls-data` and
  `tls-zero`. See `docs/AST.md` (*Atomic types*, *Atomic operations*).
  The JSON encoding, the interpreter and `--emit=c` cover them too.
- The milestone-9 and milestone-14 follow-ups (JSON still version 1; no
  new node, type or field):
  - Read-modify-writes of objects that are not lock-free (`x++` and `x op=
    v` on an `_Atomic unsigned __int128`, and the `__atomic_fetch_OP`,
    `__atomic_OP_fetch`, `__sync_*` and `__c11_atomic_fetch_OP` builtins
    on such objects, or on packed members) are a compare-exchange loop in
    a `stmtExpr`, with `__atomic_tmp.N` temporaries, through calls of the
    generic `__atomic_load` and `__atomic_compare_exchange` (docs/AST.md,
    *Atomic operations*: the exact shape); the `__sync` compare-and-swap,
    lock-test-and-set and lock-release builtins on such objects call
    `__atomic_compare_exchange`, `__atomic_exchange` and `__atomic_store`.
    So `atomicRMW` still only applies to lock-free objects. A run-time
    order of the fetch builtins is passed to `libatomic` in the loop (the
    loads and failures without its release part, computed once). The GCC
    builtins on a pointer add to its address, `(T)((size_t)p + n)`, not
    by pointer arithmetic. The expected value of the `__sync`
    compare-and-swap builtins is a compound literal (`__atomic_val.N`),
    an operand like the others.
    `unsupported.atomic-rmw` and `unsupported.atomic-object` are gone.
  - A memory order (or a compare-exchange's `weak` argument) with side
    effects, on a read-modify-write, flag or compare-exchange operation,
    is evaluated unsequenced with the other operands, as a call's
    arguments are: they are stored in `__atomic_tmp.N` temporaries in a
    sum (whose operands are unsequenced), `comma (conv toVoid (L1 + ...
    + Ln)) op`, and the operation, sequentially consistent (strong) on a
    lock-free object, reads them (docs/AST.md, *Atomic operations*). The
    leaves are in GCC's order of evaluation of a builtin's operands on the
    target (from the last on x86-64, from the first on AArch64), so that
    the `--emit=c` output keeps it. A fence's order is evaluated before
    it. GCC does not evaluate the `weak` argument of
    `__atomic_compare_exchange` on an object of a size other than 1, 2,
    4, 8 and 16, and neither does the frontend. `va_arg` counts as a side
    effect. `unsupported.atomic-order` remains only for a constant order
    outside 0 to 5 on a fence.
    `__atomic_always_lock_free` and a constant `__atomic_is_lock_free` no
    longer reject a pointer operand with side effects: as in GCC, it is not
    evaluated.
  - `_Atomic` of a structure or union that is still incomplete is
    accepted. Such a type is `atomic base 0 0` while the base is
    incomplete; at the end of the translation unit (in `Link.fixAtomics`,
    and in `Link.link` across units) it gets the base's own size and
    alignment, which GCC gives it. As GCC, the frontend keeps one atomic
    type of a structure or union per set of `const` and `volatile`
    qualifiers and typedef name, laid out when first formed (so `volatile
    _Atomic struct S` formed after the completion has the atomic
    alignment even when `_Atomic struct S` was formed before); two with
    the same qualifiers and different layouts are
    `unsupported.atomic-variant`; atomic types of one base with
    different alignments are compatible, as in GCC (see the next entry)
    (docs/AST.md, *Atomic types*). So the
    recorded alignment of an atomic structure or union may now be the
    base's even where `Target.atomicAlign` is larger, and an atomic type
    whose base is never completed records size and alignment 0;
    `WellTyped`'s `sizeOfTy` and `tyOK` (through the new `atomicTyOK`)
    accept both, and `alignOfTy` has no alignment for the 0 one, so the
    checker rejects `_Alignof` of such a type. `--emit=c` prints such a
    type, when its alignment differs from the usual atomic one, as a
    typedef with its `const` and `volatile` qualifiers
    (`__lcf_atomic_TAG`, `_c`, `_v`, `_c_v`) declared before the
    composite's definition. `_Atomic` of an incomplete
    enumeration stays `unsupported.atomic-incomplete`.
  - Atomic complex types (`_Atomic float _Complex`, 8 bytes and 8-aligned,
    lock-free; `_Atomic double _Complex`, 16 and 16, through `libatomic`)
    are accepted: `isAtomicBase` allows complex bases, and their loads,
    stores, exchanges and compare-exchanges are the usual nodes or calls.
    A complex compound assignment to an atomic object, complex or real
    (`_Atomic double x; x += 2.0i;`), is an `atomicRMW` whose `arith` has
    a complex `kind`, with the fields of the corresponding
    `compoundAssign` (`RMWOpOK` has the complex rule of
    `CompoundAssignOK`). `__real__` and `__imag__` of an atomic complex
    object, and `++`/`--` on one, are `unsupported.complex`.
  - A static complex product or quotient one of whose parts adds
    infinities of opposite signs while the other is not a NaN
    (`(-∞ + 3i)(∞ + i)`, which GCC folds to `-∞ - ∞i`) folds as GCC folds
    it (docs/AST.md, *Static and thread storage*), and
    `unsupported.complex-constant` is gone.
- Before AST v1 freezes (JSON still version 1; no new node or type):
  - `AtomicRMWOp.ptrAdd` has a new optional field, `address` (JSON key
    `"address"`, written only when true; absent, false). With it, the
    fetch builtins on a pointer (GCC's `__atomic` and `__sync` ones,
    `elemSize` 1, which `atomic_fetch_add` and the like of GCC's
    `<stdatomic.h>` are; Clang's scaled `__c11_atomic_fetch_add` and
    `_sub`) compute on the address, as GCC does: `(T)((uintptr_t)x ±
    (uintptr_t)val * elemSize)`, wrapping, never undefined (from a null
    pointer, or out of the object's array), the result designating an
    object when the address lies in one, as an integer converted to a
    pointer does; so does their compare-exchange loop for an object that
    is not lock-free. Without it (`+=`, `-=`, `++` and `--` on an
    `_Atomic` pointer, C11 6.5.16.2p3) it stays pointer arithmetic,
    undefined out of the object or subarray, in the node and in the loop.
    Before, every `ptrAdd` was pointer arithmetic. `--emit=c` prints a
    scaled builtin's operand multiplied out in `size_t`.
  - `Check.Compatible` (and `compatB`, and the elaborator's
    compatibility) no longer compares the alignments of atomic types:
    atomic versions of compatible types of the same size are compatible,
    so the atomic versions of a structure laid out before and after its
    completion (alignments 4 and 8 for `struct S { int a, b; }`) are, as in
    GCC. `CType.same` now compares the size and alignment of atomic types,
    so a pointer to one such version converts to a pointer to the other by
    `pointerToPointer`; the composite type of `?:` on two such pointers
    points to GCC's variant for the union of the qualifiers, without a
    typedef name, an existing one reused (docs/AST.md, *Atomic types*).
    The interpreter's compatibility of calls (`Interp.compatT`) has the
    same atomic rule.
- The built-in preprocessor is the default (milestone 11). With it,
  `__has_attribute` and `__has_c_attribute` describe this frontend, not the
  host compiler (with `--cpp=external` they describe the host), so code
  that tests an attribute the frontend ignores takes its portable path: of
  the real code, only SQLite's `__has_attribute(fallthrough)` is affected,
  and it elaborates to the same program either way. Columns in diagnostics
  and AST locations are exact (with `--cpp=external` they are columns in the
  preprocessed text), and diagnostics at tokens produced by macro
  replacement have "in expansion of macro" notes.
  `Frontend.preprocessFull` and `Frontend.lexPreprocessed` give library
  callers the same provenance.

- The program's `target` may now be `aarch64-linux`. A core that targets
  x86-64 only must refuse such a program (`docs/INTERFACE.md`).
- A bit-field's storage unit (which a volatile access reads and writes)
  is its declared type's only when the composite's alignment is at least
  that type's; in a packed composite it is otherwise the bytes that hold
  the field, as GCC accesses them. On AArch64 a `va_list` operand that is
  an rvalue is the address of a fresh automatic object (a `compoundLit`)
  holding it (`docs/AST.md`, *Builtins*).
- The elaborated AST covers types, composites, enums, globals, functions
  with their bodies, and static data (`docs/AST.md`). Its JSON encoding
  is stable at version 1 (above). `docs/INTERFACE.md` states who supplies what across
  the frontend/core interface.
- Since the milestone-4 review: references to globals and functions name
  their final symbol, after any later `__asm__` label; a GNU range
  initialiser is evaluated once, through a temporary (`docs/AST.md`,
  *Initialisers*); an initialised array of more than 2^24 elements is
  rejected (`unsupported.init-size`); `--emit=data` gives each object's
  defined-bit mask (an initialised object of more than 2^24 bytes, whose
  mask it does not build, is refused: `unsupported.data-size`, #262); a statement expression that is only an lvalue is an
  lvalue (as GCC 14 decides, since #392). A typedef with `aligned` that shares its anonymous structure with
  other declarators is rejected (`unsupported.attribute`; accepted since
  #45).
- `tests/perf` measures the preprocessing phase (the built-in
  preprocessor's) and has two preprocessor shapes, `macro-chain` and
  `macro-argument`.
- Since the review of the checker (PR #12): each C name with linkage is
  its own entity, even when `__asm__` labels give two of them one symbol.
  Entities sharing a symbol are merged at the end of the translation unit
  into one owner (the definition, else the first declaration), whose
  attributes are merged; references through the others name the owner,
  through `*(T *)&x` when their types are incompatible. Two definitions of
  one symbol are `decl.redefinition`, an object and a function sharing one
  `decl.redeclared`. New diagnostics: `expr.void-argument` (a `void`
  argument to a variadic or unprototyped function), and
  `expr.pointer-arith` for subtracting pointers to an incomplete type on
  either side. Reads of C23 named constants of integer and `nullptr_t`
  type are `intConst` nodes. The `WellTyped` judgement now also requires:
  typedefs that resolve, composites that do not contain themselves by
  value, locals and labels bound once across the whole function, string
  initialisers only for character (and `wchar_t`, `char16_t`, `char32_t`)
  element kinds, no access to zero-width bit-fields, and parameter types
  of a definition compatible (not identical) with the prototype's.
- Performance (the CI performance group failed from milestone 12 on):
  the baselines were estimates from a development host, and the
  calibration workload (hashing and sorting in a small working set) varied
  between CI runners independently of the frontend's phases, which vary
  together. The calibration is now shaped like the frontend's work (a large
  working set of small heap objects), and `tests/perf/baseline.json` holds
  CI's measurements only (`scaling.py --from-logs`, the largest value of
  each phase over several runs); it is empty until the first CI run of
  this change is measured. Slowdowns found on the way and fixed: the
  elaborator copied the function context's block stack at every block
  (milestone 10; 45% of the elaboration of deeply nested blocks), and
  rebuilt every function body when renaming symbols at the end of the
  translation unit (milestone 4; 20% of elaboration). The checker's time
  grew by about 20% with milestones 10 and 14 (the variably modified and
  complex forms it decides), and the summary output's by a walk of every
  body (atomic operations, milestone 9); these are the cost of the
  features. The built-in preprocessor takes about twice the lexer's time,
  which is most of the growth of the SQLite time since milestone 11.
  SQLite's time (PLAN.md's 2 s budget; 1.99 s on one CI runner) also fell
  by about 12% from three changes: the process no longer frees what the
  phases built before exiting (a tenth of the run), the host-compiler
  probe starts its nine runs at once, and the JSON encoder counts the
  nesting depth as it writes instead of scanning its 48 MB output again,
  and finds types by their table entry (the JSON run, about 15% faster,
  has a budget of its own, 3 s: ours, not PLAN.md's). The rest of
  SQLite's time, on a development host: preprocessing 35%, lexing 16%,
  parsing 14%, elaboration 19%, checking 11%, the summary 2%, the probe
  and start-up 5%.
- Performance, the real code (milestone 7): the CI failures of the
  baseline comparison after #31 (`jumps`: elaboration 1.28 and checking
  1.38 times the baseline) came from a new runner type, AMD EPYC 9V45,
  where both phases take that much longer relative to the calibration than
  on the Intel Xeon 6975P-C and AMD EPYC 9V74 runners the baseline was
  taken on; the work did not change: the user-space instructions of every
  scaling shape at its largest size are within 3% of those at #31
  (`perf stat`). `tests/perf/baseline.json` now has one baseline per
  processor model (the `model name` of /proc/cpuinfo), each the largest
  value of each phase over that model's CI runs (`scaling.py --from-logs`,
  seven runs on the three models), so the 25% guard holds per runner type;
  a model without a baseline is compared with the largest of them
  (`default`; `tests/perf/scaling.py` documents the format). Found on the way in `--emit=c` and fixed:
  stripping the parentheses of the left operand of an operator chain went
  through a list of characters, quadratic in the chain's length (64
  chains of 1000 terms: 3.06 s to print, now 84 ms); two traversals for
  the strings and objects a body refers to ran a whole traversal at every
  node (quadratic in the depth of expressions); and the scan of the output
  for the identifiers the prelude renames built a list per identifier. On
  `sqlite3.c`, `--emit=c` executes 8.7% fewer instructions (the printer
  34% fewer); printing is now about a sixth of the run (the JSON
  encoder's share), checking a tenth. The `--emit=c` output of
  `sqlite3.c` takes 25% more instructions to elaborate and check than the
  original (16.0 against 12.8 billion), the largest difference in parsing
  (its explicit casts and parentheses).
- A shape of `OPT_IN` in `tests/perf/scaling.py` is measured only when
  named (`--shape=NAME`): a reproducer of a known superlinear cost,
  without a baseline until its fix. None is now: `constant-p-splits`
  was, until #411 fixed #397 (2.72 to 2.00 elaborate instructions per
  doubling), and is measured in every run, with a baseline in "default"
  from a development host until CI's are added from its logs.
- The `measured:` line, and so the baseline, records every phase, also
  those under the 40 ms floor; the floor applies to the current
  measurement only. A shape without a baseline fails the performance
  check (in CI) when it has a phase over the floor; a phase missing from
  its shape's baseline is not compared.
- The scaling check measures each phase's growth at each pair of
  adjacent sizes long enough to measure, and fails a phase only if every
  pair exceeds 2.5 per doubling (decision 75; before, it took the
  geometric mean over each window of two doublings). A step where the
  program outgrows the caches affects one pair (on some CI runners two:
  hence the sizes of `qualified-array-typedefs`, `typedef-pointers`,
  `array-typedefs`, `late-definition` and the `emit-c-`/`decls-` shapes
  of `typedef-pointers` and `pointer-function-chain`); every shape has at least three sizes, and
  the phases a shape is for (`COVERED`) must be measurable at three
  (perf-baselines run 50488425876 resized 18 shapes for this, each with
  exactly twice the instructions per doubling). The checker on
  `declarations` executes exactly twice the instructions for
  twice the input, but between 4000 and 32000 declarations its time grows
  by 2.1 to 2.8 per doubling on AMD Zen 4 (2.66 from 8000 to 16000 on one
  CI runner type; 2.0 to 2.1 per doubling from 32000 to 128000 on a
  development host): its passes over the program are bound by memory
  latency while the program outgrows the caches. Removing half of the
  passes does not change the growth. The `declarations` shape is
  therefore measured at 16000, 32000 and 64000 declarations; from 32000
  to 64000 every phase
  (the JSON encoder included) grows by 1.7 to 2.2 per doubling on a
  development host; a run there takes 3 to 10 s and at most 1.1 GB.
- Open follow-up from the review of the checker: named pointer
  initialisers (C23 `constexpr int *q2 = q1;` chains) are re-evaluated at
  each use, and `constInit` scans the global table for each lookup, so a
  chain of n such declarations costs about n^3 steps to check (31 s at
  4000). Indexing the globals and memoizing verified values means
  threading a lookup table through the specification's evaluators
  (`ptrVal`, `scalarWrites`, `typedWrites`, `InitAgrees`) or a parallel
  checker evaluator with an equivalence proof; deferred as a redesign.
  Such chains do not occur in the real-code corpus.
- Types that share components (`typedef T0 (*T1)(T0); typedef T1
  (*T2)(T1); ...`, exponentially larger as trees than in memory; issue
  #19): the checker decides `tyOK` once per distinct function type
  (`tyOKFast`, through `@[csimp]`) and once per distinct object type, so
  objects of such types are checked in linear time (the `typedef-chain`
  scaling shape now measures every phase). Both caches (`TyCache`) are
  indexed by a hash of a type's first levels and keep at most 8 types per
  hash, so that types agreeing in their first levels cost a bounded
  number of comparisons each (the `pointer-arrays` and `callback-params`
  shapes); the types beyond the bound are walked again, in time
  proportional to their size. Expressions of such types take time
  proportional to the types' size in memory too (issue #19, closed; the
  `typedef-exprs` and `composite-chains` scaling shapes). Types are
  compared with a pointer-equality shortcut at every level (`withPtrEq`,
  through `Ast.ptrEqOr`), and otherwise with one structural step, so no part
  of a type is compared twice: `CType.same`, and in the checker `eqEraseC`
  and `eqEraseQ`, run compiled as `CType.sameP` (`@[csimp]`; `eqEraseC`
  and `eqEraseQ` are proved equal to `CType.same` and `QualType.same`),
  which returns its result with the proof that it is
  the structural comparison's, so the shortcut needs only that comparison's
  reflexivity, and no proof about the checker changes. The checker's
  `scalarWrites` (static initialisers of pointers to such a type),
  `isDefaultPromoted` (variadic and unprototyped arguments) and `qtyOK`
  (the conditions of `sizeof` and `_Alignof`) run compiled as forms that
  compare in place and use `tyOKFast` (`@[csimp]`). In the elaborator,
  compatibility is now total and structural (`compatSpecC`, reflexive:
  `compatSpecC_refl`) and walked the same way (`compatCP`), qualifiers
  first; the composite type is computed together with whether the two
  types are equal (`compCM`), so the composite of two
  equal types is the first, shared as it was (with an unprototyped
  function type without parameters, as the elaborator builds every one).
  Types built separately share nothing, though: two chains of typedefs of
  the same function types, `T{k}` and `U{k}`, took time exponential in k
  wherever they met (issue #329: a cast `(U27)g` of a `T26 g(T26)`, 2.7 s
  to elaborate and 5.4 s to check; conditionals, assignments, calls,
  equalities, `_Generic`, redeclarations, `--emit=decls` and the JSON and
  C output too; the interpreter's case was issue #328). Now these
  comparisons (`CType.same`, the elaborator's compatibility and composite
  type, the checker's `compatB`, and `TypeNames.sameNoAlign`) compare the
  components of function types through a memo of the pairs of nodes
  compared so far, by address (`Ast.PairMemo`), so each pair is compared
  once, proved equal to the structural specifications as before (the
  checker's `compatB` is compiled as `compatBP`, `@[csimp]`, and the
  elaborator's `compatibleType`, `compositeType` and the printer's
  `sameNoAlign` are their structural specifications, compiled as the
  walks), one memo for each function type whose components are not all
  flat, so that parameters repeating a pair of nodes compare it once; a
  composite whose components are the first type's own, flat ones included,
  is the first type's node (`Ast.preferOld`), so the checker's memos of
  types find it. Measured
  (ms, elaborate and check): a conditional between the chains at k = 16
  and 18, before 39.5 and 30.6, 209 and 198; now, every use and
  redeclaration at k = 128, 1.9 and 0.75. The `separate-chains` scaling
  shape (500 to 2000 deep, from `TI *` and `UI *`, with function types of
  as many parameters, 64 functions of uses) and the unit tests of
  `SeparateChains.lean` (64 deep) test them; sqlite3.c and the
  `declarations` and `functions` shapes execute at most 0.09% more
  user-space instructions.
  A parameter's type in a function type is no longer copied along its
  pointers and return types unless it is variably modified (a copy
  defeated the shortcut, and made the checker's `tyOK` on the k-th such
  typedef take time quadratic in k, so checking the k typedefs cubic).
  Measured (elaboration and checking, ms): six expressions on globals of
  the k-th typedef, before k = 16: 99 and 147, k = 18: 380 and 691; now
  k = 22: 0.4 and 0.4. One variadic and one unprototyped call with an
  argument of `T22`: checking 31 s on the first version of this fix, now
  0.2. `__builtin_types_compatible_p` of a pointer to `T25` and a pointer
  to `const T25` of an identically spelled chain declared in a block:
  elaboration 3.2 s on the first version, now 0.4 (0.4 before).
  `typedef-exprs` at 4000 statements executes 1.3 billion user-space
  instructions, against 77.2 billion before; `composite-chains` (pointers
  8000 deep to an enum and to its compatible integer type, 200
  conditionals) takes 331 and 125 ms, against 240 and 265 before, and 4.6
  billion instructions against 5.3 (the composite walk carries a `Thunk`
  per level); every other shape executes the same instructions within
  0.5% (fewer, where they differ). With `scalarWrites` compared by building the erased
  types again, `typedef-exprs` fails the scaling check (checking 3.8 to
  4.0 times per doubling). The two shapes' baselines (the same for every
  processor model) were measured on a development host (AMD EPYC 9R14),
  until CI's measurement replaced them (PR #93, below).
- The JSON encoder's type table (issue #81, closed). A type
  occurrence was looked up in a cache indexed by a hash of the type's
  first three levels, keeping the first 8 types per hash; a type not found
  had its table entry written out as text and looked up in a hash map of
  every entry so far, its components first, in the same way. Pointer
  types deeper than the cache's hash were therefore found again by
  writing out every level's entry, at each occurrence: `composite-chains`
  (pointer chains 8000 deep, 200 conditionals) took 16 s to encode. On
  `pointer-arrays` (distinct `int (****)[N]`), every type was new and
  kept its 100-byte entry text as a hash map key; the encoder executes
  linear instructions there, but its time grew by 2.68 and 2.74 per
  doubling from 8000 to 16000 objects on one CI runner type (the step
  of the hash map outgrowing the caches). Now (`JsonCodec.lookupIdx`):
  the cache is indexed by a bounded hash (the first three levels, and the
  qualifiers and array lengths of the first 12 levels of pointers and
  arrays) and keeps the 8 most recent types per hash; a type is compared
  with each first by pointer, then one level of pointer or array with
  its components by pointer (types that share their components), and
  only then by the length of its chain of pointer and array types and a
  hash of the chain's end, computed when first needed and passed down the
  chain (`QInfo`), before structurally; every level is looked up, but the
  pointers and arrays below the type asked for are not added (which would
  push the types asked for out); and the entry of a pointer, enumeration,
  structure or array type of fixed or no length without alignment or
  typedef name is found by a scalar key (`packedKey`, its bits mixed for
  hashing), its text written only when it is new, directly into the
  table. The output is byte for byte the same (every program of the
  corpus, both targets, `--emit=json` and `--emit=c`; `sqlite3.c`). The
  encoder's user-space instructions (the `--emit=json` run's less the
  `--emit=summary` run's): `pointer-arrays` at 4000 and 16000 objects 237
  and 958 million before, 169 and 684 million now; `composite-chains` at
  1000 levels 28.4 billion before, 0.29 billion now (2.0 billion at
  8000); `sqlite3.c` 1.1% more for the whole `--emit=json` run (its
  serialise time within 2%). The review of the first version of this
  change (PR #83) found three cases it made quadratic, now scaling shapes
  measured with `--emit=json` only: `typedef-pointers` (each typedef a
  pointer to the one before, an object of each), `deep-typedef` (one
  typedef n deep, n objects of it) and `array-lengths` (arrays whose
  length is 16 times their element's index, which collided in the hash
  map's buckets). The elaborator and the checker took time quadratic in
  n on the first two (fixed since, issue #88, below).
  `composite-chains` has a [json] variant again. Its baseline and those of
  the three new shapes were measured on a development host (AMD EPYC
  9R14) until CI's replaced them (PR #93, below).
- Chains of typedefs (issue #88, closed): on `typedef-pointers` (each
  typedef a pointer to the one before, an object of each) and
  `deep-typedef` (one typedef n deep, n objects of it) the elaborator and
  the checker took time quadratic in n (at 32000: elaboration 8 and 15 s,
  checking 31 s), because each declaration asked whether its type is
  variably modified (`CType.isVM` in the elaborator, `isVMTy` in the
  checker), which walks the type down its pointers, and the checker's
  `tyOK` of each typedef and of each object of a new type walked its
  pointers too. Now a property of types decided node by node
  (`TypeMemo.DagProp`) is decided through a memo of the nodes decided so
  far, keyed by their address in memory (`withPtrAddr`), so that every node
  of a program's types is decided once, and nodes are never compared
  structurally (`TypeMemo.query`, proved equal to the property whatever the
  memo holds: `query_eq`); the walk is iterative, with an explicit stack.
  The elaborator decides `isVM` directly for types of at most 16 levels,
  and otherwise through such a memo (`isVMM`, `State.nonVM`); the checker
  builds two once per program, over the types of the typedefs and objects
  (`globalTypes`, for `tyOK`) and of the objects (`nonVMTypes`, for
  `isVMTy`), which `checkGlobal`, `vmStaticsOK` and the typedef check
  consult (`tyOKQ`, `isVMTyQ`). A first version (PR #93, as reviewed)
  memoised types by a hash of their first levels and compared them with
  `TypeIntern.typeEq`, which is exponential on equal types built
  separately (sibling blocks each building the same chain of function
  pointer typedefs: now the scaling shapes `block-chains`, for the
  elaborator, and `block-statics`, for the checker), let distinct types
  fill a hash's bucket (`callback-globals`), and used a native stack frame
  per level of a chain met first at its deepest typedef (now a
  robustness input, `typedef-chain-stack-32000`, with a 1 MB stack).
  Measured at 32000 on a loaded development host (ms; elaboration and
  checking): `typedef-pointers` 8000 and 31000 before, about 300 and 250
  now; `deep-typedef` 15000 and 31000 before, about 130 and 120 now; the
  32000-typedef chain met at its deepest typedef, checked in 7600 ms on
  main, in 26 now. A type of at most 16 nodes is decided directly, without
  the memo (`TypeMemo.ask`), so that many small distinct types cost no more
  than on main (`pointer-arrays`). The scaling shapes `typedef-pointers` and
  `deep-typedef` measure every phase, `typedef-pointers` at 32000 and
  64000 as `declarations` is, `deep-typedef` at 128000, 256000 and 512000
  and `callback-globals` at 64000, 128000 and 256000. Below those sizes
  their elaboration (`deep-typedef`) and checking (`callback-globals`)
  grow by 2.5 to 2.85 per doubling on AMD EPYC CI runners (9V74 and
  9V45), for exactly twice the user-space instructions at every doubling
  from 16000 or 32000 to 512000 (`perf stat`): the step of the program
  outgrowing the caches, which measuring again does not clear. The memo
  is keyed by the node's address divided by 8 (`TypeMemo.key`), so that
  nodes allocated together fall in neighbouring buckets of its hash map:
  checking `callback-globals` at 256000 misses the caches 21 million
  times instead of 36 million (1.7 s instead of 2.9 on a loaded host).
  The phases each shape is for must be
  measurable at two sizes at least (`COVERED` in `scaling.py`, so that a
  phase too short to measure is not silently left unchecked). On a loaded
  development host, elaboration and checking there still grow by 2.2 to
  3.4 per doubling for exactly twice the user-space instructions and
  cache misses (other shapes, `declarations` and `pointer-arrays [json]`
  among them, fail there too); the old code grows by 4 to 5.5 per
  doubling. `block-chains` and `block-statics` have no [json] variant: the
  JSON encoder's type table compares the types of different blocks
  structurally too, in time exponential in the depth of the chain (as on
  main; open). Output is byte for byte the same (every program of the
  corpus, `--emit=json`, `--emit=c` and the summary). `sqlite3.c` executes 0.13% more
  user-space instructions, its phase times within noise (the best of 10
  runs on a loaded host).
- The performance gate's noise (PR #93). Main's CI failed the baseline
  comparison on every run from #81 to #96 (10 runs), on shapes nobody
  changed: `typedef-exprs` on every runner type, by 1.25 to 1.42 in every
  phase, preprocessing and parsing too; `array-lengths [json]` by 1.26 to
  1.47; `functions` and `emit-c-functions` by 1.27 to 1.33 on AMD EPYC
  7763 runners. These were not noise but baselines that did not fit:
  those of `typedef-exprs`, `composite-chains`, `float-chains` and
  `array-lengths [json]` were the same for every processor model
  (measured on a development host), and the 7763 and Intel Xeon Platinum
  8573C runners had no baseline and were compared with the largest value
  over the other models (`default`), which the 7763 is slower than. The
  thresholds are unchanged (PLAN.md, Testing 11); now:
  - `tests/perf/baseline.json` is CI's measurements on five runner types
    (AMD EPYC 9V74, 9V45 and 7763, Intel Xeon 6975P-C and Platinum
    8573C), the largest value of each phase over main's CI runs from #81
    to #96 and PR #93's runs (`scaling.py --from-logs`, every shape but
    PR #93's, from all 14 logs; `typedef-pointers`, `block-chains` and
    `block-statics` from PR #93's 4). `deep-typedef` and
    `callback-globals` moved to larger sizes, and their baselines are
    those CI measured at their previous largest sizes times 2.3 per
    doubling (their phases grow by 2.1 to 2.4 per doubling there), on
    the 9V74, 9V45 and 6975P-C runners, until CI's next run replaces
    them.
  - A shape not in the runner type's own baseline (a new runner type, or
    a new shape not yet measured on it) is compared with `default` and
    its slowdowns are reported, not enforced; a shape with no baseline at
    all still fails.
  - A failing shape is measured again up to 3 times (`REMEASURE`), the
    largest size only, with the calibration, for the baseline, and every
    size for the scaling check, keeping the faster time of each phase,
    and fails only if it still fails (it was measured again once).
  - The calibration is measured alternately with the runs of each
    shape's largest size, as before (its minimum varies by up to 6% over
    one run of the suite on a CI runner).
  The method is documented at the top of `tests/perf/scaling.py`. A
  runner type not yet seen prints its `machine:` line, and its baseline
  is added from the CI log the same way. The larger `deep-typedef` and
  `callback-globals` should add about a minute to CI's performance group
  (5 to 6 minutes before), and measuring a shape again its own time.
- The performance gate on main (after #113). Main's CI failed
  `tests/perf/run.sh` on almost every run from #109 on. Measured in
  user-space instructions (`perf stat -e instructions:u`, the harness's
  own inputs), two of the failures were real regressions, now fixed, and
  the others were not:
  - `typedef-exprs` elaborate (1.33x the baseline on every runner type
    from #121): every call by name went through `builtinCall`, whose
    fallthrough asked `typedOverflowBuiltin?`, which built the 18 typed
    overflow spellings and compared each (about 8,000 instructions per
    call). Elaboration at 32000: 557 million instructions at #93's
    baseline commit, 586 at #122, 850 at #121, 572 now.
  - `emit-c-functions` serialise (1.2 to 1.33x from #107 on): the C
    printer tracked the `FENV_ACCESS` state at every operand and
    statement (a copy of its context at most nodes, and a node built at
    each node of repeated scope walks). The printer's instructions
    (`--emit=c` minus the summary, at 8000): 4.32 billion at #93's
    baseline commit and #106, 5.17 at #107, 5.30 at #122, 4.56 now
    (`Ctx.fenvFn`: none of it in a function without flagged operations;
    the implicit conversion of a source-written `__lcf_fenv_r`
    statement expression counts as one, `Fenv.sinkConvFlagged`, checked
    by `tests/interp/fenvemit/`).
  - The doubling failures (`typedef-pointers`, `declarations`,
    `block-statics`, `deep-typedef`, 2.5 to 3.07 per doubling) are for
    exactly twice the instructions (1.99 to 2.00 per doubling at every
    commit measured): runner noise and the memory system. Over main's
    and the PRs' CI logs since #93's baselines, the first measurement of
    these phases grows by 2.1 to 2.45 per doubling (median 2.15 to 2.31),
    with tails to 3.08 on AMD EPYC 9V45 runners; 12 of the 16 doubling
    failures were of the two shapes measured at two sizes only.
  The thresholds are unchanged (2.5 per doubling, 25% over the
  baseline). What changed is how the times are measured
  (`tests/perf/scaling.py`, *Noise*): every size of a shape is run in
  rounds with the calibration (each round runs every size once, then the
  calibration), so that a doubling compares times measured seconds apart
  under the same load, and every time is the minimum over 5 rounds, not
  3. A doubling is the median over the rounds of each round's factor
  (one fast reading at the smaller size no longer fails a linear phase),
  and a shape that fails it is measured again afresh, each measurement
  replacing the last, so that it fails only if every measurement does
  (review of PR #130). Output is unchanged by the fixes (`--emit=c` and `--emit=json` of
  every `tests/*.c`). The performance group takes about 5/3 as long
  (about 13 minutes on a CI runner instead of 8; it moves to the nightly
  workflow).
- The JSON encoder's type table on sibling-block typedef chains (#98).
  The encoder looks every type up in its cache (`EncState.typeCache`), by a
  hash of its first levels, and compared a candidate that is not the same
  value in memory with `TypeIntern.typeEq`. Two blocks that each build the
  same chain of typedefs of function pointer types (`typedef T0
  (*T1)(T0); ...`) give equal types that share no node, and `typeEq`
  compared the two chains' nodes once per path to them: time exponential
  in the depth (on two blocks, 20, 118 and 647 ms of `serialise` at 16,
  18 and 20 levels). The cache now compares through `TypeMemo.eqQM`,
  proved correct (its result carries `r.1 = true ↔ a = b`). It walks the
  two types recording the pairs of nodes it has found equal, by their
  addresses (`withPtrAddr`, the memo a `Squash` as in `TypeMemo.query`,
  passed on linearly and kept in the encoder's state from one lookup to
  the next, `EncState.eqMemo`): every pair of function types, and one in
  8 of the pointer, array and atomic types, chosen by a hash of the
  address (`sampled`), so that a chain reached along many paths (a
  typedef of a deep pointer type for every parameter) is walked once and a
  chain met once costs few insertions. A component of a function type is
  compared at once when it is the same value in memory, otherwise within
  a budget of 16 nodes (`budQ`) before the memo, and a type of at most 8
  nodes is looked up without the memo (`shallowType`, `TypeIntern.typeEq`
  as before). On two blocks, 0.25 ms at 20 levels. The type table is
  unchanged (`--emit=json` of every `tests/*.c` byte-identical). A first
  version (review of PR #137) memoised only function types, afresh for
  each comparison, so walked a shared pointer chain once per parameter
  (two blocks of a chain n deep with n/256 parameters: 301, 1212 and
  10447 ms of `serialise` at 32000, 64000 and 128000; now 28, 52 and 118),
  and kept the memo of before each parameter alive, so copied it at each
  insertion (two blocks of a function type with n parameters of distinct
  function pointer types: 110, 381 and 1455 ms at 4000, 8000 and 16000;
  23, 48 and 107 on main; 22, 46 and 97 now). The encoder's instructions
  on the largest size of every other scaling shape are within 0.96 to
  1.08 times main's (`typedef-exprs` 1.08, `typedef-chain` 1.06,
  `typedef-pointers` 1.06, `callback-globals` and `deep-typedef` 1.05, the others 1.03 or
  less). The scaling shapes `block-chains` and `block-statics` now have
  their `[json]` variants, and three shapes test the encoder's comparison
  alone (`--emit=json` only): `block-deep-chains` (32 blocks, the chain's
  depth growing: exponential on main, which takes over a minute at 500
  levels), `block-wide-params` and `block-shared-chain` (the two cases
  above). Their baselines are in "default" only, from a development host
  (AMD EPYC 9R14), until CI's are added from its logs (`--from-logs`).
  The checker takes time proportional to the number of parameters of
  type P times P's depth on `block-shared-chain` (0.11, 0.44 and 1.8 s;
  #151): hence n/256 parameters.
- The nightly on 2b339c0 (run 49886208051, AMD EPYC 7763) failed two
  baselines, both real regressions, now fixed (output unchanged):
  - `composite-chains [json]` serialise (1.66x): #137's memo kept a
    sampled pair for every 8 levels of each pointer chain it compared,
    under the addresses of both nodes, so each of the shape's 200
    conditionals, whose type is equal to a cached one but built
    separately, added n/8 pairs to the encoder's memo that no later lookup
    found (400k at 16000; 100 MB more memory). Instructions did not grow
    (1938M at 8000, 2018M before #137) but the time did (435 ms against
    202 before #137, 2.5 per doubling). A sampled pointer, array or atomic
    node of the first (cached) type now has one slot in the memo, the pair
    recorded last (`memoEq`), so the memo is bounded by the cached types'
    nodes; function pairs are recorded under both addresses as before. A
    first fix (PR #199) recorded no pairs above a function type, which
    walked a shared pointer tail again for every lookup reaching it from a
    new root: the new shape `shared-tails` (`[json]` only; 132, 550 and
    2211 ms at 2000, 4000 and 8000, 4.0 per doubling; 26, 59 and 134 with
    #137's memo; 28, 70 and 151 now). `composite-chains [json]` now: 23,
    46, 92 and 190 ms from 1000 to 8000 (1845M instructions at 8000).
    Every other `[json]` shape is within 0.997 to 1.000 times #137's
    encoder instructions. `shared-tails [json]`'s baseline is in
    "default" only, from a development host (AMD EPYC 9R14), until CI's
    are added from its logs.
  - `sparse-init` check (1.28x): #122's `GlobalWT.scalarAddrs` check
    built `scalarExprs` of the typed initialiser, which has an element for
    each of the array's 2 million elements, converting every array to a
    list (check phase at 32000: 1446M instructions before #122, 1813M
    after). `checkInitW` does the check in `checkInit`'s walk
    (`checkInitW_eq`, `allScalars_sound`): 1543M, 128 ms against 146 on
    main and 119 before #122.
- Two scaling fixes, output unchanged:
  - `--emit=c` of many definitions with constants in the scope of
    `FENV_ACCESS ON` (#202): each new `__lcf_fenv` name was searched for
    from `__lcf_fenv_1` on, and the array of the objects the output
    creates was copied at every push (the compiler moved a read of its
    size past the definition being printed). Serialise at 8000, 16000
    and 32000 definitions: 2739, 11118 and 49634 ms before; 152, 360 and
    761 now. New shape `emit-c-fenv` (`--emit=c`, COVERED serialise).
  - The checker on a parameter type shared by many parameters (#151):
    it walked a typedef's pointer chain once per parameter, and every
    expression's type again. A function's type and its objects' types
    are now decided through memos by address (`Ctx.tys`, `Ctx.vms`;
    the compiled `common` is `commonFast`), and `paramsOKB` computes the
    entry's bounds once. Two blocks with a chain n deep and a function
    pointer type of n parameters of it: check 113, 445 and 1776 ms at
    2000, 4000 and 8000 before; 1.0, 1.9 and 3.5 now. New shape
    `block-chain-params` (summary only, COVERED check). The memos are
    looked up without adding to them (`TypeMemo.peek`), the program's
    (`globalTypes`) too, and the entry's bounds are computed only for a
    definition with a parameter of variable outermost bound (review: a
    reference to a global of a deep type built and dropped a memo at each
    use, 6.4 s for 4000 uses of a global 4000 deep, and a definition
    without parameters scanned its body). New shapes `global-refs` and
    `block-vla-sizeof` (summary only, COVERED check). A type that is in
    neither memo (a cast to a block typedef no object has) is still
    walked at each use, as before. The elaborator was still quadratic on
    a definition with n parameters of such a type (132 and 502 ms at 4000
    and 8000); fixed below (#206).
  - The elaborator on a definition with n parameters of a deep shared
    pointer-chain typedef (#206): for each parameter it walked the type
    to look for `[*]` and for the bounds it sets, and the summary walked
    it to list the variably modified parameters; a K&R declaration list
    also looked each name up in the identifier list. These are now
    decided through the memo of the types found not variably modified
    (`isVMM`, a local `TypeMemo` cache in the summary), and the names
    through a set. New shape `def-chain-params` (summary only, COVERED
    elaborate): 32 definitions, half of them K&R, each with n/32
    parameters of its own typedef n/32 deep. Elaborate 291, 1012 and 4175
    ms at 32000, 64000 and 128000 before (3.76 per doubling), and the
    summary's serialise 129, 499 and 2130; 56, 119 and 249, and 17, 36
    and 81, now.
  - `--emit=c` of definitions with many parameters (review of #207):
    the search for the parameter whose declarator prints a `typeof`
    operand of the entry was cubic in the parameters, and each declarator
    shared the map of the bounds' texts, so that each later insertion
    copied it. New shape `emit-c-typeof-params` (32 definitions, each
    with n/32 pairs `__typeof__ (p[m ()]) q, int (*r)[n]`), summary only,
    COVERED serialise: 94, 196 and 431 ms at 6400, 12800 and 25600 (762
    and 5649 ms at 3200 and 6400 before).
  - `--emit=c` of K&R definitions with many parameters (review of #216):
    the K&R prototype rescanned every parameter for each. New shape
    `emit-c-knr-params` (32 K&R definitions with n/32 `int` parameters),
    summary only, COVERED serialise: 91, 195 and 392 ms at 51200, 102400
    and 204800 (175, 552 and 1871 ms before).
  The new shapes' baselines are in "default" only, from a development
  host (AMD EPYC 9R14), until CI's are added from its logs; taking
  "default" again (`--update`, `--from-logs`) keeps a shape no machine's
  baseline has.
- The layout cross-check (`tests/layout/run.sh`) needs GCC 13 or later as
  its oracle, for C23 enums. With an older GCC, the fixtures that need it
  fail and the run says why.
- `docs/INTERFACE.md` changes: a thread-local object records a TLS model
  only when the source requests one (`tls_model`); otherwise the core
  chooses the model from its code-generation options. A static-storage
  object of `const volatile` type is not marked read-only.
- Breaking rename: the project is now CFrontend. The Lean library, its
  modules and its namespace are `CFrontend` (formerly `LeanCFrontend`):
  write `import CFrontend` and `CFrontend.Options`, `CFrontend.elaborate`
  and so on. The Lake package is `CFrontend`, the cache directories are
  `~/.cache/cfrontend` and `~/.cache/cfrontend-tools`, environment
  variables that started `LCF_` start `CFRONTEND_` (`LEAN_CFRONT`, which
  selects the CLI binary in the test scripts, keeps its name), and the JSON format tag is
  `cfrontend/ast`. The repository (`kim-em/lean-c-frontend`) and the CLI
  (`lean-cfront`) keep their names.
- `__int128` and `unsigned __int128` (and `__int128_t`, `__uint128_t`) are
  full integer types on both targets, as in GCC (`IntKind.int128`,
  `.uint128`), so `__SIZEOF_INT128__` is predefined.
- `SrcPos` has a fourth field, `offset` (the token's offset in the lexed
  text, default 0): an anonymous constructor `⟨file, line, col⟩` needs
  `⟨file, line, col, 0⟩`.
- Outstanding for milestone 6 (the interpreter):
  - A call's arguments, and other operands that are not value combinators,
    are evaluated without interleaving calls of sibling operands between
    their evaluations (`docs/INTERP.md`, *Unspecified orders*).
  - Csmith programs often compare pointers to differently qualified types,
    which the elaborator rejects (`conv.incompatible-pointer`; GCC warns);
    the nightly range of `tests/generators/interp.sh` skips them, and its CI
    seeds are ones that elaborate.
- Open follow-ups from the second milestone-3 review:
  - The layout cross-check still takes untagged composites reached only as
    members, and untagged enums, from their containing types: they get no
    size and alignment probes of their own. Probing them needs the dump to
    give them a probeable type name.
  - The bit-field storage-unit probe still trusts the dump's `inunion`
    flag and checks units only against ordinary members, so a unit
    expanded across a zero-width separator into another run is not caught.
    Checking it needs union membership and neighbouring runs derived from
    the DWARF rather than from the dump.
