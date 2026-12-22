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
#  - <stddef.h>: in C23 it declares nullptr_t (C23 7.21) exactly once, also
#    after two inclusions and when nullptr_t alone is requested
#    (__need_nullptr_t); before C23, and when another single name is
#    requested (glibc's <stdio.h> alone; __need_size_t; Clang's
#    __need_offsetof, for which the host compiler's own count is expected),
#    it does not. Where the host compiler knows nullptr, it compiles the
#    preprocessed text of `nullptr_t p = nullptr;`.
# It also preprocesses each of the Clang headers bundled with the Lean
# toolchain (`include/clang` under `lean --print-prefix`, which `include_c`
# consumers of lean.h put on the include path), with both preprocessors
# and without a diagnostic: they test Clang's __building_module in #if
# (#213).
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
printf '#include <stddef.h>\n#include <stddef.h>\nnullptr_t p = nullptr;\n' > "$WORK/np.c"
printf '#define __need_nullptr_t\n#include <stddef.h>\n' > "$WORK/need-np.c"
printf '#include <stdio.h>\n' > "$WORK/stdio.c"
printf '#define __need_size_t\n#include <stddef.h>\n' > "$WORK/need-size.c"
printf '#define __need_offsetof\n#include <stddef.h>\n' > "$WORK/need-offsetof.c"

fail=0
for cc in $CCS; do
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    tag="$cc $std"
    hoststd=$std
    case $std in
      *23) "$cc" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
    esac
    # <stdarg.h>.
    vaok=1
    if ! "$BIN" --cc="$cc" -std=$std -E "$WORK/va.c" > "$WORK/va.i" 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ]; then
      echo "FAIL [$tag] preprocessing va.c:"; head -5 "$WORK/err.txt"; fail=1
      vaok=0  # reported; the <stddef.h> checks below still run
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
    # Text without the probe (empty, say) fails the builtin check.
    if [ $vaok = 0 ]; then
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
    decl='typedef[^;]*\bnullptr_t *;'
    counts=""
    for f in np need-np stdio need-size need-offsetof; do
      if ! "$BIN" --cc="$cc" -std=$std -E "$WORK/$f.c" > "$WORK/$f.i" 2> "$WORK/err.txt" \
          || [ -s "$WORK/err.txt" ]; then
        echo "FAIL [$tag] preprocessing $f.c:"; head -5 "$WORK/err.txt"; fail=1; continue 2
      fi
      counts="$counts $f=$(tr '\n' ' ' < "$WORK/$f.i" | grep -oE "$decl" | wc -l || true)"
    done
    # __need_offsetof is Clang's: GCC reads the whole header then (and GCC 13
    # and later declare nullptr_t in it), Clang declares nothing but
    # offsetof. Either way the frontend adds nothing: as many declarations
    # as the host compiler gives natively.
    native=$(printf '#define __need_offsetof\n#include <stddef.h>\n' |
      env -u CPATH -u C_INCLUDE_PATH "$cc" -std=$hoststd -E -x c - 2> /dev/null | tr '\n' ' ' |
      grep -oE "$decl" | wc -l || true)
    case $std in
      *23) want=" np=1 need-np=1 stdio=0 need-size=0 need-offsetof=$native";;
      *) want=" np=0 need-np=0 stdio=0 need-size=0 need-offsetof=0";;
    esac
    if [ "$counts" != "$want" ]; then
      echo "FAIL [$tag] nullptr_t declarations:$counts, not$want"; fail=1; continue
    fi
    case $std in *23)
      if printf 'void *q = nullptr;\n' | "$cc" -std=$hoststd -fsyntax-only -x c - 2> /dev/null; then
        if ! "$cc" -std=$hoststd -fsyntax-only -x cpp-output "$WORK/np.i" 2> "$WORK/err.txt"; then
          echo "FAIL [$tag] the preprocessed np.c does not compile:"; head -5 "$WORK/err.txt"; fail=1
          continue
        fi
      fi;;
    esac
    echo "ok [$tag] nullptr_t declarations:$counts"
  done
  if LEANCLANG="$(lean --print-prefix 2> /dev/null)/include/clang" && [ -d "$LEANCLANG" ]; then
    n=0
    for h in "$LEANCLANG"/*.h; do
      printf '#include <%s>\n' "$(basename "$h")" > "$WORK/lc.c"
      for cpp in internal external; do
        if ! "$BIN" --cc="$cc" --cpp=$cpp -I"$LEANCLANG" -E "$WORK/lc.c" > /dev/null 2> "$WORK/err.txt" \
            || [ -s "$WORK/err.txt" ]; then
          echo "FAIL [$cc $cpp] the Lean toolchain's Clang header $(basename "$h"):"
          head -5 "$WORK/err.txt"; fail=1
        fi
      done
      n=$((n + 1))
    done
    echo "ok [$cc] $n Clang headers of the Lean toolchain preprocess with both preprocessors"
  fi
done
exit $fail
