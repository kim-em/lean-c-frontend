# musl 1.2.5 for x86_64, shared by tests/realcode/musl.sh and
# tests/cpp/agree.sh; sourced, not run.
#
# musl_gen M GEN: makes musl's generated headers in GEN, outside the
#   tree M, as its Makefile makes them: obj/include/bits/alltypes.h (with
#   tools/mkalltypes.sed, whose three substitutions are these, run here
#   rather than from the tree), obj/include/bits/syscall.h, and
#   obj/src/internal/version.h (from VERSION, as tools/version.sh does
#   without .git).
# musl_flags GEN: sets `musl_flags`, musl's CFLAGS_ALL include path in its
#   order with -D_XOPEN_SOURCE=700 (relative to M, as its Makefile runs).
# musl_sources M: the libc sources its Makefile selects for ARCH=x86_64
#   (BASE_SRCS and ARCH_SRCS without REPLACED_OBJS, for LIBC_OBJS): every
#   src/*/*.c and src/malloc/mallocng/*.c, with the .c and .s files of their
#   x86_64 subdirectories replacing the generic ones of the same name.
# musl_replaced M: the generic C files that the x86_64 files replace (not
#   in libc.a, but elaborated all the same).
# musl_unselected M: the C files of src/ that no MALLOC_DIR selects for
#   libc.a: src/malloc/oldmalloc/*.c. musl's Makefile builds one malloc,
#   src/malloc/$(MALLOC_DIR), mallocng by default, into libc.a; oldmalloc
#   (MALLOC_DIR=oldmalloc) defines the same external symbols as mallocng
#   (__libc_malloc_impl, __libc_realloc and __libc_free, which src/malloc's
#   malloc, realloc and free call, aligned_alloc, malloc_usable_size and
#   others), so it is elaborated, round-tripped and compiled, but not in
#   libc.a.
musl_gen() {
  local M=$1 gen=$2
  mkdir -p "$gen/obj/include/bits" "$gen/obj/src/internal" || return 1
  sed -e '/^TYPEDEF/s/TYPEDEF \(.*\) \([^ ]*\);$/#if defined(__NEED_\2) \&\& !defined(__DEFINED_\2)\
typedef \1 \2;\
#define __DEFINED_\2\
#endif\
/' -e '/^STRUCT/s/STRUCT * \([^ ]*\) \(.*\);$/#if defined(__NEED_struct_\1) \&\& !defined(__DEFINED_struct_\1)\
struct \1 \2;\
#define __DEFINED_struct_\1\
#endif\
/' -e '/^UNION/s/UNION * \([^ ]*\) \(.*\);$/#if defined(__NEED_union_\1) \&\& !defined(__DEFINED_union_\1)\
union \1 \2;\
#define __DEFINED_union_\1\
#endif\
/' "$M/arch/x86_64/bits/alltypes.h.in" "$M/include/alltypes.h.in" > "$gen/obj/include/bits/alltypes.h" &&
  { cat "$M/arch/x86_64/bits/syscall.h.in"; sed -n -e 's/__NR_/SYS_/p' < "$M/arch/x86_64/bits/syscall.h.in"; } \
    > "$gen/obj/include/bits/syscall.h" || return 1
  [ "$(cat "$M/VERSION")" = 1.2.5 ] || { echo "FAIL musl: VERSION is not 1.2.5"; return 1; }
  printf '#define VERSION "%s"\n' 1.2.5 > "$gen/obj/src/internal/version.h"
}

musl_flags() {
  musl_flags=(-D_XOPEN_SOURCE=700 -Iarch/x86_64 -Iarch/generic "-I$1/obj/src/internal" -Isrc/include
              -Isrc/internal "-I$1/obj/include" -Iinclude)
}

# (musl_select M MODE: MODE `libc` or `replaced`; `unselected` is
# musl_unselected's.)
musl_select() {
  (cd "$1" && shopt -s nullglob && {
    local d f r base=() arch=()
    [ "$2" = unselected ] && { printf '%s\n' src/malloc/oldmalloc/*.c; return; }
    for d in src/*/ src/malloc/mallocng/; do base+=("$d"*.c); arch+=("$d"x86_64/*.[csS]); done
    declare -A repl
    for f in "${arch[@]}"; do r=${f/\/x86_64\//\/}; repl[${r%.*}]=1; done
    for f in "${base[@]}"; do
      if [ -z "${repl[${f%.c}]:-}" ]; then [ "$2" = libc ] && echo "$f"
      else [ "$2" = replaced ] && echo "$f"; fi
    done
    [ "$2" = libc ] && printf '%s\n' "${arch[@]}"
  } | sort)
}
musl_sources() { musl_select "$1" libc; }
musl_replaced() { musl_select "$1" replaced; }
musl_unselected() { musl_select "$1" unselected; }
