"""Whether a failed run of Valkey's unit tests is the known address-dependent
failure of test_hashtable.c:test_safe_iterator and nothing else, so that
valkey.sh runs them again.

Usage: valkey-flake.py LOG STATUS. Exits with 0 (run again) or 1 (final).

test_safe_iterator keys its table by the addresses of a stack array, which
ASLR moves on every run. For about 1 address in 700, Valkey 8.1.13's safe
iterator returns one of the original entries twice, so that adding its
partner (entry + count) fails, and the test returns without releasing the
table. Every later check that zmalloc_used_memory() is 0 (or equals a
structure's allocation size) then fails as well, and every later suite
reports a leak. Both GCC's build of the original and the --emit=c build fail
that way, at the same addresses.

Retried only when the run completed (STATUS 1, the runner's summary line),
no serverAssert fired, the failed assertions are exactly those listed below
(the first being the iterator's), and the [fail] lines are exactly their
tests. A timeout, a crash, any other failure or assertion, or a missing
suite is final. The whole log is read before deciding.
"""
import re
import sys

# (function, line, assertion) of every failed assertion of the flake, in
# order: the iterator's, then the memory checks it makes fail.
EXPECTED = [
    ("test_safe_iterator", 659, "hashtableAdd(ht, entry + count)"),
    ("test_compact_bucket_chain", 737, "zmalloc_used_memory() == 0"),
    ("test_all_memory_freed", 999, "zmalloc_used_memory() == 0"),
    ("test_raxRandomWalk", 548, "raxAllocSize(t) == zmalloc_used_memory()"),
    ("test_raxIteratorUnitTests", 595, "raxAllocSize(t) == zmalloc_used_memory()"),
    ("test_zmallocInitialUsedMemory", 11, "zmalloc_used_memory() == 0"),
    ("test_zmallocAllocReallocCallocAndFree", 36, "zmalloc_used_memory() == 0"),
    ("test_zmallocAllocZeroByteAndFree", 52, "zmalloc_used_memory() == 0"),
]
EXPECTED_FAILS = [
    "test_hashtable.c:test_safe_iterator",
    "test_hashtable.c:test_compact_bucket_chain",
    "test_hashtable.c:test_all_memory_freed",
    "test_rax.c:test_raxRandomWalk",
    "test_rax.c:test_raxIteratorUnitTests",
    "test_zmalloc.c:test_zmallocInitialUsedMemory",
    "test_zmalloc.c:test_zmallocAllocReallocCallocAndFree",
    "test_zmalloc.c:test_zmallocAllocZeroByteAndFree",
]
# Every suite from test_hashtable.c on (alphabetical order) reports the leak:
# 15 of the 23 fail.
SUMMARY = "23 test suites executed, 8 passed, 15 failed"

COLOUR = re.compile(r"\x1b\[[0-9;]*m")
ASSERTION = re.compile(r"^\[(\w+) - \S*:(\d+)\] Failed assertion: (.*)$")


def retry(log, status):
    if status != "1":
        return False
    with open(log, encoding="utf-8", errors="replace") as f:
        lines = [COLOUR.sub("", l.rstrip("\n")) for l in f]
    if not lines or lines[-1] != SUMMARY:
        return False
    if any(l.startswith("[serverAssert") for l in lines):
        return False
    asserts = []
    for l in lines:
        m = ASSERTION.match(l)
        if m:
            asserts.append((m.group(1), int(m.group(2)), m.group(3)))
        elif "Failed assertion" in l:
            return False
    fails = [l[len("[fail] - "):] for l in lines if l.startswith("[fail]")]
    return asserts == EXPECTED and fails == EXPECTED_FAILS


if __name__ == "__main__":
    sys.exit(0 if retry(sys.argv[1], sys.argv[2]) else 1)
