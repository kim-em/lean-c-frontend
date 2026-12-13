#!/usr/bin/env bash
# The <stdatomic.h> operations through each host compiler's header: GCC's
# expands them to the __atomic builtins, Clang's to the __c11_atomic ones.
# A program using every generic function and macro (with lock-free and
# other objects, constant and run-time orders) must compile with the host
# compiler and elaborate through the frontend (--cc) without diagnostics.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

CCS="${CC:-cc}"
for c in clang clang-22 clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang-15 clang-14; do
  if command -v "$c" > /dev/null 2>&1; then CCS="$CCS $c"; break; fi
done

cat > "$WORK/ops.c" <<'C'
#include <stdatomic.h>
#include <stdbool.h>
atomic_int x;
_Atomic(int *) ap;
int arr[4];
struct S3 { char c[3]; };
_Atomic struct S3 s3;
int choose(void);
int f(void) {
  atomic_flag fl = ATOMIC_FLAG_INIT;
  bool was = atomic_flag_test_and_set(&fl);
  atomic_flag_clear_explicit(&fl, memory_order_release);
  atomic_init(&x, 1);
  atomic_fetch_add(&x, 1);
  atomic_fetch_sub_explicit(&x, 1, memory_order_relaxed);
  atomic_fetch_or(&x, 4);
  atomic_fetch_and(&x, 7);
  atomic_fetch_xor(&x, 1);
  int e = 0;
  atomic_compare_exchange_strong(&x, &e, 2);
  atomic_compare_exchange_weak_explicit(&x, &e, 3, memory_order_acq_rel, memory_order_acquire);
  atomic_thread_fence(memory_order_acquire);
  atomic_signal_fence(memory_order_seq_cst);
  atomic_store(&ap, arr);
  atomic_fetch_add(&ap, 2);
  struct S3 v = atomic_load(&s3);
  atomic_store(&s3, v);
  return atomic_load_explicit(&x, memory_order_relaxed) + atomic_is_lock_free(&x) +
    atomic_exchange(&x, 3) + was + atomic_load_explicit(&x, choose()) + kill_dependency(e);
}
C

fail=0
for cc in $CCS; do
  for std in c11 gnu17; do
    if ! "$cc" -std=$std -c -o "$WORK/ops.o" "$WORK/ops.c" 2> "$WORK/err.txt"; then
      echo "FAIL [$cc $std] the host compiler rejects the test program:"; head -5 "$WORK/err.txt"; fail=1; continue
    fi
    if ! "$BIN" --cc="$cc" -std=$std --emit=summary "$WORK/ops.c" > /dev/null 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ]; then
      echo "FAIL [$cc $std] <stdatomic.h> operations:"; head -5 "$WORK/err.txt"; fail=1
    else
      echo "ok [$cc $std] <stdatomic.h> operations elaborate"
    fi
  done
done
exit $fail
