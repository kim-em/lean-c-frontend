#!/usr/bin/env bash
# The frontend's own <tgmath.h> (LeanCFrontend/Preprocess/Headers.lean),
# against C11 7.25p3: for every type-generic macro and every combination of
# float, double, long double and int arguments for its generic parameters
# (and, for the macros with complex counterparts and those of 7.25p6, of
# complex arguments too, below),
# the call selects the function with suffix l if any of those arguments is
# long double, otherwise the one without suffix if any is double or an
# integer, and otherwise the one with suffix f. Each macro is also called
# with arguments that come from a macro whose expansion contains a comma
# outside parentheses, which must still be one argument, both of the
# selection and of the function called: a compound literal (double), and a
# comma expression (float, from its right operand).
#
# A test program defines every function itself, each recording which one
# was called. In every dialect it must preprocess through `lean-cfront -E`
# without diagnostics; and the host compiler, with the frontend's header
# directory (`frontend-include-dir` of --print-cpp-env) searched first,
# compiles and runs it (without libm, and without builtins, so that the
# program's own definitions are the ones called). Then the growth of nested
# calls, and the size limit, are checked (below). The host compiles the
# source rather than the frontend's output because glibc gives the frontend
# (GNU C 4.2.1) typedefs such as `_Float32` that are keywords in the host
# compiler.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
CC="${CC:-cc}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# name:kind. Kinds: u R(R), b R(R,R), t R(R,R,R), i int(R), l long(R),
# L long long(R), fr R(R,int*), ld R(R,int), sb R(R,long), nt R(R,long double),
# rq R(R,R,int*). R is the generic type.
MACROS="acos:u asin:u atan:u acosh:u asinh:u atanh:u cos:u sin:u tan:u cosh:u sinh:u
tanh:u exp:u log:u pow:b sqrt:u fabs:u atan2:b cbrt:u ceil:u copysign:b erf:u erfc:u
exp2:u expm1:u fdim:b floor:u fma:t fmax:b fmin:b fmod:b frexp:fr hypot:b ilogb:i
ldexp:ld lgamma:u llrint:L llround:L log10:u log1p:u log2:u logb:u lrint:l lround:l
nearbyint:u nextafter:b nexttoward:nt remainder:b remquo:rq rint:u round:u scalbn:ld
scalbln:sb tgamma:u trunc:u"

{
  printf '#include <tgmath.h>\n'
  printf 'static char tag;\nstatic int failures;\nstatic volatile long double sink;\n'
  printf 'static float af = 1; static double ad = 1; static long double al = 1; static int ai = 1;\n'
  printf 'static int e;\n'
  # An argument whose expansion has a comma outside parentheses.
  printf 'struct lcf_pair { double a, b; };\n#define CFRONTEND_PAIR_A (struct lcf_pair){1, 2}.a\n'
  printf '#define CFRONTEND_COMMA ai, af\n'
  printf 'static void check(char want, const char *what) {\n'
  printf '  if (tag != want) { failures++; __builtin_printf("FAIL %%s called the %%c variant, not %%c\\n", what, tag ? tag : 0x3f, want); }\n'
  printf '  tag = 0;\n}\n'
  # The definitions, with the macros suppressed by parentheses.
  for entry in $MACROS; do
    m=${entry%%:*}; k=${entry#*:}
    for v in f d l; do
      case $v in f) T=float; s=f;; d) T=double; s=;; l) T="long double"; s=l;; esac
      case $k in
        u) sig="$T (${m}$s)($T a)";; b) sig="$T (${m}$s)($T a, $T b)";;
        t) sig="$T (${m}$s)($T a, $T b, $T c)";; i) sig="int (${m}$s)($T a)";;
        l) sig="long (${m}$s)($T a)";; L) sig="long long (${m}$s)($T a)";;
        fr) sig="$T (${m}$s)($T a, int *b)";; ld) sig="$T (${m}$s)($T a, int b)";;
        sb) sig="$T (${m}$s)($T a, long b)";; nt) sig="$T (${m}$s)($T a, long double b)";;
        rq) sig="$T (${m}$s)($T a, $T b, int *c)";;
      esac
      printf '%s { tag = '"'"'%s'"'"'; return 0; }\n' "$sig" "$v"
    done
  done
  printf 'int main(void) {\n'
  arg() { case $1 in f) echo af;; d) echo ad;; l) echo al;; i) echo ai;; c) echo CFRONTEND_PAIR_A;; k) echo CFRONTEND_COMMA;; esac; }
  for entry in $MACROS; do
    m=${entry%%:*}; k=${entry#*:}
    case $k in b|rq) g=2;; t) g=3;; *) g=1;; esac
    combos="f d l i"
    [ $g -ge 2 ] && combos=$(for a in f d l i; do for b in f d l i; do echo "$a$b"; done; done)
    [ $g -ge 3 ] && combos=$(for a in f d l i; do for b in f d l i; do for c in f d l i; do echo "$a$b$c"; done; done; done)
    # Every generic argument from a macro whose expansion has a comma
    # outside parentheses (a double compound literal, or a float comma
    # expression): still one argument of each helper and of the function.
    combos="$combos $(printf "%${g}s" | tr ' ' c) $(printf "%${g}s" | tr ' ' k)"
    for c in $combos; do
      args=""; want=f
      for ((j = 0; j < ${#c}; j++)); do
        t=${c:j:1}; args="$args${args:+, }$(arg "$t")"
        case $t in l) want=l;; d|i|c) [ $want = l ] || want=d;; esac
      done
      case $k in fr|rq) args="$args, &e";; ld) args="$args, 1";; sb) args="$args, 1L";;
        nt) args="$args, 1.0L";; esac
      printf '  sink = %s(%s); check('"'"'%s'"'"', "%s(%s)");\n' "$m" "$args" "$want" "$m" "$c"
    done
  done
  printf '  return failures != 0;\n}\n'
} > "$WORK/t.c"

dir=$("$BIN" --cc="$CC" --print-cpp-env | sed -n 's/^frontend-include-dir: //p')
if [ -z "$dir" ] || [ ! -f "$dir/tgmath.h" ]; then
  echo "FAIL: no frontend-include-dir with tgmath.h in --print-cpp-env"; exit 1
fi
fail=0
for std in c11 c17 c23 gnu11 gnu17 gnu23; do
  hoststd=$std
  case $std in
    *23) "$CC" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
  esac
  if ! "$BIN" --cc="$CC" -std=$std -E "$WORK/t.c" > "$WORK/t.i" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] preprocessing the <tgmath.h> test:"; head -5 "$WORK/err.txt"; fail=1; continue
  fi
  # The frontend names its own headers as in <cfrontend-include> (#290).
  if ! grep -qF "# 1 \"<cfrontend-include>/tgmath.h\"" "$WORK/t.i"; then
    echo "FAIL [$std] the frontend did not use its own <tgmath.h>"; fail=1
  fi
  if ! env -u CPATH -u C_INCLUDE_PATH "$CC" -std=$hoststd -isystem "$dir" -O0 -fno-builtin -w \
      "$WORK/t.c" -o "$WORK/t" 2> "$WORK/err.txt"; then
    echo "FAIL [$std] compiling the <tgmath.h> test:"; head -20 "$WORK/err.txt"; fail=1; continue
  fi
  if ! "$WORK/t" > "$WORK/out.txt"; then
    echo "FAIL [$std] wrong functions selected:"; head -20 "$WORK/out.txt"; fail=1; continue
  fi
  echo "ok [$std] $(grep -c 'check(' "$WORK/t.c") type-generic calls select the C11 7.25p3 function"
done

# The complex half (C11 7.25p4, p6): with a complex argument for a generic
# parameter, the macros of 7.25p4 select the complex function (fabs: cabs),
# of the type that the real types and complex types of all those arguments
# determine (7.25p3); those of 7.25p6 always select the complex function.
# The complex functions record F, D or L.
CMACROS="acos:cacos:u asin:casin:u atan:catan:u acosh:cacosh:u asinh:casinh:u
atanh:catanh:u cos:ccos:u sin:csin:u tan:ctan:u cosh:ccosh:u sinh:csinh:u
tanh:ctanh:u exp:cexp:u log:clog:u pow:cpow:b sqrt:csqrt:u fabs:cabs:r
carg:carg:r cimag:cimag:r conj:conj:u cproj:cproj:u creal:creal:r"
{
  printf '#include <tgmath.h>\n'
  printf 'static char tag;\nstatic int failures;\nstatic volatile long double _Complex sink;\n'
  printf 'static float af = 1; static double ad = 1; static long double al = 1; static int ai = 1;\n'
  printf 'static float _Complex cf = 1; static double _Complex cd = 1; static long double _Complex cl = 1;\n'
  printf 'static void check(char want, const char *what) {\n'
  printf '  if (tag != want) { failures++; __builtin_printf("FAIL %%s called the %%c variant, not %%c\\n", what, tag ? tag : 0x3f, want); }\n'
  printf '  tag = 0;\n}\n'
  for entry in $CMACROS; do
    m=${entry%%:*}; rest=${entry#*:}; c=${rest%%:*}; k=${rest#*:}
    for v in F D L; do
      case $v in F) T=float; s=f;; D) T=double; s=;; L) T="long double"; s=l;; esac
      case $k in
        u) sig="$T _Complex (${c}$s)($T _Complex a)";;
        b) sig="$T _Complex (${c}$s)($T _Complex a, $T _Complex b)";;
        r) sig="$T (${c}$s)($T _Complex a)";;
      esac
      printf '%s { tag = '"'"'%s'"'"'; return 0; }\n' "$sig" "$v"
    done
    # The real functions of 7.25p4, for the real arguments.
    if [ "$m" != "$c" ]; then
      for v in f d l; do
        case $v in f) T=float; s=f;; d) T=double; s=;; l) T="long double"; s=l;; esac
        case $k in b) sig="$T (${m}$s)($T a, $T b)";; *) sig="$T (${m}$s)($T a)";; esac
        printf '%s { tag = '"'"'%s'"'"'; return 0; }\n' "$sig" "$v"
      done
    fi
  done
  printf 'int main(void) {\n'
  carg_() { case $1 in f) echo af;; d) echo ad;; l) echo al;; i) echo ai;; F) echo cf;; D) echo cd;; L) echo cl;; esac; }
  for entry in $CMACROS; do
    m=${entry%%:*}; rest=${entry#*:}; c=${rest%%:*}; k=${rest#*:}
    if [ $k = b ]; then
      combos=$(for a in f d l i F D L; do for b in f d l i F D L; do echo "$a$b"; done; done)
    else combos="f d l i F D L"; fi
    for co in $combos; do
      args=""; prec=f; cpx=0
      for ((j = 0; j < ${#co}; j++)); do
        t=${co:j:1}; args="$args${args:+, }$(carg_ "$t")"
        case $t in F|D|L) cpx=1;; esac
        case $t in l|L) prec=l;; d|i|D) [ $prec = l ] || prec=d;; esac
      done
      [ "$m" = "$c" ] && cpx=1
      want=$prec
      [ $cpx = 1 ] && want=$(echo $prec | tr fdl FDL)
      printf '  sink = %s(%s); check('"'"'%s'"'"', "%s(%s)");\n' "$m" "$args" "$want" "$m" "$co"
    done
  done
  printf '  return failures != 0;\n}\n'
} > "$WORK/c.c"
for std in c11 gnu17; do
  if ! "$BIN" --cc="$CC" -std=$std -E "$WORK/c.c" > "$WORK/c.i" 2> "$WORK/err.txt" \
      || [ -s "$WORK/err.txt" ]; then
    echo "FAIL [$std] preprocessing the complex <tgmath.h> test:"; head -5 "$WORK/err.txt"; fail=1; continue
  fi
  if ! env -u CPATH -u C_INCLUDE_PATH "$CC" -std=$std -isystem "$dir" -O0 -fno-builtin -w \
      "$WORK/c.c" -o "$WORK/c" 2> "$WORK/err.txt"; then
    echo "FAIL [$std] compiling the complex <tgmath.h> test:"; head -20 "$WORK/err.txt"; fail=1; continue
  fi
  if ! "$WORK/c" > "$WORK/out.txt"; then
    echo "FAIL [$std] wrong complex functions selected:"; head -20 "$WORK/out.txt"; fail=1; continue
  fi
  echo "ok [$std] $(grep -c 'check(' "$WORK/c.c") type-generic calls with complex arguments select the C11 7.25p3 function"
done
# And the frontend elaborates such calls (without long double values).
{
  printf '#include <tgmath.h>\n'
  printf 'float af; double ad; int ai; float _Complex cf; double _Complex cd;\n'
  printf 'void f(void) {\n'
  for entry in $CMACROS; do
    m=${entry%%:*}; rest=${entry#*:}; k=${rest#*:}
    for t in af ad ai cf cd; do
      if [ $k = b ]; then printf '  (void)%s(%s, cf);\n  (void)%s(cd, %s);\n' "$m" $t "$m" $t
      else printf '  (void)%s(%s);\n' "$m" $t; fi
    done
  done
  printf '}\n'
} > "$WORK/ce.c"
if ! "$BIN" --cc="$CC" "$WORK/ce.c" > /dev/null 2> "$WORK/err.txt" || [ -s "$WORK/err.txt" ]; then
  echo "FAIL the frontend does not elaborate type-generic calls with complex arguments:"
  head -5 "$WORK/err.txt"; fail=1
else
  echo "ok $(grep -c '(void)' "$WORK/ce.c") type-generic calls with complex arguments elaborate"
fi

# No long double value in the expansion of a call without long double
# arguments (the frontend rejects long double values, PLAN.md, Accepted
# language): every macro, with float, double and int arguments for its
# generic parameters, must expand to text without a floating constant with
# suffix L (an unselected association of a generic selection, or its
# controlling expression, is still checked by the frontend).
{
  printf '#include <tgmath.h>\n'
  printf 'float af; double ad; int ai, e; long n;\n'
  printf 'void f(void) {\n'
  for entry in $MACROS; do
    m=${entry%%:*}; k=${entry#*:}
    case $k in b) g=2;; rq) g=2;; t) g=3;; *) g=1;; esac
    for t in af ad ai; do
      args=$t; for ((j = 1; j < g; j++)); do args="$args, $t"; done
      case $k in fr|rq) args="$args, &e";; ld) args="$args, 1";; sb) args="$args, n";;
        nt) args="$args, $t";; esac
      printf '  (void)%s(%s);\n' "$m" "$args"
    done
  done
  printf '}\n'
} > "$WORK/nold.c"
if ! "$BIN" --cc="$CC" -E "$WORK/nold.c" > "$WORK/nold.i" 2> "$WORK/err.txt" || [ -s "$WORK/err.txt" ]; then
  echo "FAIL calls without long double: preprocessing failed"; head -3 "$WORK/err.txt"; fail=1
else
  # The text after the last line marker of nold.c, which follows <tgmath.h>.
  awk '/^# [0-9]+ "/ { here = (index($0, "nold.c\"") > 0); next } here' "$WORK/nold.i" \
    > "$WORK/nold.txt"
  ld=$(grep -oE '(\b[0-9]+\.[0-9]*|\.[0-9]+|\b[0-9]+)([eE][-+]?[0-9]+)?[lL]\b' "$WORK/nold.txt" |
    grep -E '[.eE]' | sort -u | tr '\n' ' ' || true)
  if ! grep -q 'void f(void)' "$WORK/nold.txt"; then
    echo "FAIL calls without long double: the calls are not in the output"; fail=1
  elif [ -n "$ld" ]; then
    echo "FAIL calls without long double expand to long double constants: $ld"; fail=1
  else
    echo "ok $(grep -c '(void)' "$WORK/nold.c") calls without long double arguments have no long double constant"
  fi
fi

# The size of nested calls. Each generic argument appears twice in the
# expansion, so nesting a call in one argument at most doubles the text at
# each level (it grew threefold in the second argument of pow and fivefold
# in the third of fma when each argument was selected on separately).
# nest DEPTH OUTER INNER: the call OUTER nested DEPTH times, INNER marking
# where the argument goes.
nest() {
  local s=x i
  for ((i = 0; i < $1; i++)); do s=${2//@/$s}; done
  printf '#include <tgmath.h>
float x, y;
int e;
void f(void) { (void)%s; }
' "$s"
}
for call in 'sin(@)' 'pow(y, @)' 'fma(y, y, @)' 'atan2(@, y)' 'remquo(y, @, &e)'; do
  sizes=""
  for d in 6 7 8; do
    nest $d "$call" > "$WORK/n.c"
    if ! "$BIN" --cc="$CC" -E "$WORK/n.c" > "$WORK/n.i" 2> "$WORK/err.txt" || [ -s "$WORK/err.txt" ]; then
      echo "FAIL nested $call: preprocessing failed"; head -3 "$WORK/err.txt"; fail=1; continue 2
    fi
    sizes="$sizes $(grep -v '^#' "$WORK/n.i" | wc -c)"
  done
  read -r s6 s7 s8 <<< "$sizes"
  # (s8 - s7) <= 2.05 (s7 - s6)
  if [ $(( 100 * (s8 - s7) )) -gt $(( 205 * (s7 - s6) )) ]; then
    echo "FAIL nested $call grows faster than twofold per level:$sizes bytes at depths 6, 7, 8"; fail=1
  else
    echo "ok nested $call:$sizes bytes at depths 6, 7, 8"
  fi
done

# Seventeen nested sin calls (about 17 MB of preprocessed text) stop at a
# lower --max-preprocessed-size with a clean diagnostic, promptly.
nest 17 'sin(@)' > "$WORK/n17.c"
start=$SECONDS
if timeout 60 "$BIN" --cc="$CC" --max-preprocessed-size=1000000 -E "$WORK/n17.c" \
    > "$WORK/n.i" 2> "$WORK/err.txt"; then
  echo "FAIL 17 nested sin calls: no size limit"; fail=1
elif ! grep -qF "[cpp.output-limit]" "$WORK/err.txt" || [ -s "$WORK/n.i" ]; then
  echo "FAIL 17 nested sin calls: no cpp.output-limit diagnostic"; cat "$WORK/err.txt"; fail=1
else
  echo "ok 17 nested sin calls stop at the size limit ($((SECONDS - start)) s)"
fi
exit $fail
