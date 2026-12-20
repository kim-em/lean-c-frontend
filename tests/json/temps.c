/* The temporaries lowering makes and names (docs/AST.md, What typing
   makes): the hidden bounds of variably modified types, a statement
   expression's value, a va_list copy, a GNU range's value and an atomic
   operation's temporaries. */
struct big { long a[4]; };

#ifdef __aarch64__
/* A va_list rvalue, whose address va_copy passes: on AArch64 va_list is a
   structure, copied into a temporary. */
__builtin_va_list get(void);
#endif

int f(int n, int (*p)[n]) {
  typedef int A[n++];
  A a, b;
  int v = ({ int c[n]; c[0] = 1; c[0]; });
  int r[4] = { [0 ... 3] = n++ };
  return sizeof a + sizeof b + v + r[0] + (int)sizeof *p;
}

#ifdef __aarch64__
void g(__builtin_va_list d) {
  __builtin_va_copy(d, get());
}
#endif

/* A statement expression's value with items after it, and the
   declaration of a range's value that an override replaces: both after
   the temporary's initialisation. */
int trail(int n) {
  return ({ int c[n]; c[0] = n; int b[2] = { [0 ... 1] = n + 1, [0] = 1, [1] = 2 };
            c[0] + b[1]; ; _Static_assert(1, "");
#pragma GCC diagnostic push
            ; });
}

long h(_Atomic struct big *p, struct big x) {
  *p = x;
  struct big y = *p;
  return y.a[0];
}

/* A variably modified type whose tree doubles at each of its 60 typedefs,
   as the types share their parts: its hidden bound is renamed once in each
   node, as the AST shares them, and not in each of its 2^60 paths.
   (--emit=c names each of its types, #445: tests/emitc/progs/vm_param_chain.c.) */
int shared(int n) {
  typedef int (*P0)[n];
  typedef void (*P1)(P0, P0);
  typedef void (*P2)(P1, P1);
  typedef void (*P3)(P2, P2);
  typedef void (*P4)(P3, P3);
  typedef void (*P5)(P4, P4);
  typedef void (*P6)(P5, P5);
  typedef void (*P7)(P6, P6);
  typedef void (*P8)(P7, P7);
  typedef void (*P9)(P8, P8);
  typedef void (*P10)(P9, P9);
  typedef void (*P11)(P10, P10);
  typedef void (*P12)(P11, P11);
  typedef void (*P13)(P12, P12);
  typedef void (*P14)(P13, P13);
  typedef void (*P15)(P14, P14);
  typedef void (*P16)(P15, P15);
  typedef void (*P17)(P16, P16);
  typedef void (*P18)(P17, P17);
  typedef void (*P19)(P18, P18);
  typedef void (*P20)(P19, P19);
  typedef void (*P21)(P20, P20);
  typedef void (*P22)(P21, P21);
  typedef void (*P23)(P22, P22);
  typedef void (*P24)(P23, P23);
  typedef void (*P25)(P24, P24);
  typedef void (*P26)(P25, P25);
  typedef void (*P27)(P26, P26);
  typedef void (*P28)(P27, P27);
  typedef void (*P29)(P28, P28);
  typedef void (*P30)(P29, P29);
  typedef void (*P31)(P30, P30);
  typedef void (*P32)(P31, P31);
  typedef void (*P33)(P32, P32);
  typedef void (*P34)(P33, P33);
  typedef void (*P35)(P34, P34);
  typedef void (*P36)(P35, P35);
  typedef void (*P37)(P36, P36);
  typedef void (*P38)(P37, P37);
  typedef void (*P39)(P38, P38);
  typedef void (*P40)(P39, P39);
  typedef void (*P41)(P40, P40);
  typedef void (*P42)(P41, P41);
  typedef void (*P43)(P42, P42);
  typedef void (*P44)(P43, P43);
  typedef void (*P45)(P44, P44);
  typedef void (*P46)(P45, P45);
  typedef void (*P47)(P46, P46);
  typedef void (*P48)(P47, P47);
  typedef void (*P49)(P48, P48);
  typedef void (*P50)(P49, P49);
  typedef void (*P51)(P50, P50);
  typedef void (*P52)(P51, P51);
  typedef void (*P53)(P52, P52);
  typedef void (*P54)(P53, P53);
  typedef void (*P55)(P54, P54);
  typedef void (*P56)(P55, P55);
  typedef void (*P57)(P56, P56);
  typedef void (*P58)(P57, P57);
  typedef void (*P59)(P58, P58);
  typedef void (*P60)(P59, P59);
  P60 p = 0;
  return p != 0;
}
