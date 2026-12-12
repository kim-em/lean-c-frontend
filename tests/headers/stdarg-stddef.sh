#!/usr/bin/env bash
# The frontend's own <stdarg.h> and <stddef.h> (LeanCFrontend/Preprocess/
# Headers.lean), with the host compiler CC (default cc) and Clang when one
# is installed, in every dialect:
#  - <stdarg.h>: the varargs macros expand only to the varargs builtins
#    that the frontend accepts (docs/PREPROCESSING.md, Builtins in header
#    macros), never to another builtin such as GCC 15's
#    __builtin_c23_va_start. In C23, va_start(ap) and va_start(ap, last)
#    both expand to __builtin_va_start(ap, 0) (C23 7.16.1.4: the further
#    arguments are not used); before C23, va_start(ap, last) expands to
#    __builtin_va_start(ap, last). The host compiler compiles and runs the
#    preprocessed text, which must read the variable arguments correctly;
#  - <stddef.h>: in C23 it declares nullptr_t (C23 7.21); before C23, and
#    when glibc includes it for single types (<stdio.h> alone), it does not.
#    Where the host compiler knows nullptr, it compiles the preprocessed
#    text of `nullptr_t p = nullptr;`.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

CCS="${CC:-cc}"
for c in clang clang-22 clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang-15 clang-14; do
  if command -v "$c" > /dev/null 2>&1; then CCS="$CCS $c"; break; fi
done

# sum(n, ...): the sum of n int arguments, through va_start, va_arg,
# va_copy and va_end. In C23 also first(...)-style va_start(ap).
cat > "$WORK/va.c" <<'EOF'
#include <stdarg.h>
int sum(int n, ...) {
  va_list ap, aq;
  va_start(ap, n);
  va_copy(aq, ap);
  int s = 0;
  for (int i = 0; i < n; i++) s += va_arg(aq, int);
  va_end(aq);
  va_end(ap);
  return s;
}
#if __STDC_VERSION__ > 201710L
int second(int n, ...) {
  va_list ap;
  va_start(ap);
  (void)va_arg(ap, int);
  int r = va_arg(ap, int);
  va_end(ap);
  return n + r;
}
#else
int second(int n, ...) { return n + 20; }
#endif
int main(void) { return !(sum(3, 1, 2, 3) == 6 && second(1, 10, 20) == 21); }
EOF
printf '#include <stddef.h>\nnullptr_t p = nullptr;\n' > "$WORK/np.c"
printf '#include <stdio.h>\n' > "$WORK/stdio.c"

fail=0
for cc in $CCS; do
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    tag="$cc $std"
    hoststd=$std
    case $std in
      *23) "$cc" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
    esac
    # <stdarg.h>.
    if ! "$BIN" --cc="$cc" -std=$std -E "$WORK/va.c" > "$WORK/va.i" 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ]; then
      echo "FAIL [$tag] preprocessing va.c:"; head -5 "$WORK/err.txt"; fail=1
      : > "$WORK/va.i"  # the <stddef.h> checks below still run
    fi
    # The text of va.c alone, on one line, without spaces.
    body=$(awk '/^# [0-9]+ "/ { here = (index($0, "va.c\"") > 0); next } here' "$WORK/va.i" |
      tr -d ' \n')
    builtins=$(printf '%s\n' "$body" | grep -oE '__builtin_[A-Za-z0-9_]*' | sort -u | tr '\n' ' ' || true)
    wantb='__builtin_va_arg __builtin_va_copy __builtin_va_end __builtin_va_start '
    # Every va_start (two in C23, one before) in the expected form.
    case $std in
      *23) want='__builtin_va_start(ap,0);'; k=2;;
      *) want='__builtin_va_start(ap,n);'; k=1;;
    esac
    starts=$(printf '%s\n' "$body" | grep -o '__builtin_va_start(' | wc -l || true)
    wanted=$(printf '%s\n' "$body" | grep -oF "$want" | wc -l || true)
    if [ ! -s "$WORK/va.i" ]; then
      :
    elif [ "$builtins" != "$wantb" ]; then
      echo "FAIL [$tag] the varargs macros expand to the builtins '$builtins', not '$wantb'"; fail=1
    elif [ "$starts" != $k ] || [ "$wanted" != $k ]; then
      echo "FAIL [$tag] va_start does not expand to $want:"; printf '%s\n' "$body" | head -c 600; fail=1
    elif ! "$cc" -std=$hoststd -w -x cpp-output "$WORK/va.i" -o "$WORK/va" 2> "$WORK/err.txt"; then
      echo "FAIL [$tag] the preprocessed va.c does not compile:"; head -5 "$WORK/err.txt"; fail=1
    elif ! "$WORK/va"; then
      echo "FAIL [$tag] the preprocessed va.c reads the wrong arguments"; fail=1
    else
      echo "ok [$tag] varargs macros on the accepted builtins, va_start as $want"
    fi
    # <stddef.h>.
    if ! "$BIN" --cc="$cc" -std=$std -E "$WORK/np.c" > "$WORK/np.i" 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ] ||
        ! "$BIN" --cc="$cc" -std=$std -E "$WORK/stdio.c" > "$WORK/stdio.i" 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ]; then
      echo "FAIL [$tag] preprocessing np.c or stdio.c:"; head -5 "$WORK/err.txt"; fail=1; continue
    fi
    decl='typedef[^;]*\bnullptr_t *;'
    n=$(tr '\n' ' ' < "$WORK/np.i" | grep -oE "$decl" | wc -l || true)
    m=$(tr '\n' ' ' < "$WORK/stdio.i" | grep -oE "$decl" | wc -l || true)
    case $std in *23) ok=$([ "$n" -ge 1 ] && echo 1 || echo 0);; *) ok=$([ "$n" = 0 ] && echo 1 || echo 0);; esac
    if [ "$ok" != 1 ] || [ "$m" != 0 ]; then
      echo "FAIL [$tag] nullptr_t declared $n times by <stddef.h>, $m times by <stdio.h>"; fail=1
      continue
    fi
    case $std in *23)
      if printf 'void *q = nullptr;\n' | "$cc" -std=$hoststd -fsyntax-only -x c - 2> /dev/null; then
        if ! "$cc" -std=$hoststd -fsyntax-only -x cpp-output "$WORK/np.i" 2> "$WORK/err.txt"; then
          echo "FAIL [$tag] the preprocessed np.c does not compile:"; head -5 "$WORK/err.txt"; fail=1
          continue
        fi
      fi;;
    esac
    echo "ok [$tag] nullptr_t $( [ "$n" = 0 ] && echo "not declared" || echo declared) by <stddef.h>, not by <stdio.h>"
  done
done
exit $fail
