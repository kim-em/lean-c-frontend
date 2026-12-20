/* Types whose trees double at each of 60 typedefs, over a variably
   modified parameter type (#445; tests/json/temps.c): the bound of a
   variably modified parameter is erased in the function type (`[*]`), in
   prototype scope, where a file-scope typedef may spell it, so --emit=c
   names each type of more than 256 nodes by a generated typedef
   (`__lcf_tN`, docs/AST.md, *Generated type names*), as it does those
   without variable length arrays (typedef_chains.c), and its output is
   linear in the size of the types in memory. Printed in full, each type
   took 2^60 nodes, and --emit=c did not finish. A file-scope chain whose
   functions are called, and a block-scope one over a bound of the
   block, `int (*)[n]`, whose objects, casts and `sizeof` print by name
   too. */
#include <stdio.h>

static int total;

static void leaf(int m, int (*a)[m], int (*b)[m]) { total += (*a)[m - 1] * 10 + (*b)[0]; }
typedef void (*Q1)(int m, int (*a)[m], int (*b)[m]);
typedef void (*Q2)(Q1, Q1);
typedef void (*Q3)(Q2, Q2);
typedef void (*Q4)(Q3, Q3);
typedef void (*Q5)(Q4, Q4);
typedef void (*Q6)(Q5, Q5);
typedef void (*Q7)(Q6, Q6);
typedef void (*Q8)(Q7, Q7);
typedef void (*Q9)(Q8, Q8);
typedef void (*Q10)(Q9, Q9);
typedef void (*Q11)(Q10, Q10);
typedef void (*Q12)(Q11, Q11);
typedef void (*Q13)(Q12, Q12);
typedef void (*Q14)(Q13, Q13);
typedef void (*Q15)(Q14, Q14);
typedef void (*Q16)(Q15, Q15);
typedef void (*Q17)(Q16, Q16);
typedef void (*Q18)(Q17, Q17);
typedef void (*Q19)(Q18, Q18);
typedef void (*Q20)(Q19, Q19);
typedef void (*Q21)(Q20, Q20);
typedef void (*Q22)(Q21, Q21);
typedef void (*Q23)(Q22, Q22);
typedef void (*Q24)(Q23, Q23);
typedef void (*Q25)(Q24, Q24);
typedef void (*Q26)(Q25, Q25);
typedef void (*Q27)(Q26, Q26);
typedef void (*Q28)(Q27, Q27);
typedef void (*Q29)(Q28, Q28);
typedef void (*Q30)(Q29, Q29);
typedef void (*Q31)(Q30, Q30);
typedef void (*Q32)(Q31, Q31);
typedef void (*Q33)(Q32, Q32);
typedef void (*Q34)(Q33, Q33);
typedef void (*Q35)(Q34, Q34);
typedef void (*Q36)(Q35, Q35);
typedef void (*Q37)(Q36, Q36);
typedef void (*Q38)(Q37, Q37);
typedef void (*Q39)(Q38, Q38);
typedef void (*Q40)(Q39, Q39);
typedef void (*Q41)(Q40, Q40);
typedef void (*Q42)(Q41, Q41);
typedef void (*Q43)(Q42, Q42);
typedef void (*Q44)(Q43, Q43);
typedef void (*Q45)(Q44, Q44);
typedef void (*Q46)(Q45, Q45);
typedef void (*Q47)(Q46, Q46);
typedef void (*Q48)(Q47, Q47);
typedef void (*Q49)(Q48, Q48);
typedef void (*Q50)(Q49, Q49);
typedef void (*Q51)(Q50, Q50);
typedef void (*Q52)(Q51, Q51);
typedef void (*Q53)(Q52, Q52);
typedef void (*Q54)(Q53, Q53);
typedef void (*Q55)(Q54, Q54);
typedef void (*Q56)(Q55, Q55);
typedef void (*Q57)(Q56, Q56);
typedef void (*Q58)(Q57, Q57);
typedef void (*Q59)(Q58, Q58);
typedef void (*Q60)(Q59, Q59);

static void two(Q1 x, Q1 y) { int v[3] = { 1, 2, 3 }; x(3, &v, &v); y(3, &v, &v); }
static void three(Q2 x, Q2 y) { x(leaf, leaf); y(leaf, leaf); }
static void four(Q3 x, Q3 y) { x(two, two); (void)y; }

/* Objects, a member and a static initialiser of the large types. */
static Q60 g60;
static Q4 g4 = four;
struct holder { Q60 m; Q59 k; int tag; };
static struct holder h = { 0, 0, 7 };

static int run(int n) {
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
  P59 q = (P59)0;
  P1 s = 0;
  int arr[n];
  arr[n - 1] = 5;
  P0 r = &arr;
  return (p == 0) + (q == 0) + (s == 0) + (*r)[n - 1] + (int)(sizeof *r / sizeof (int)) +
         (sizeof (P60) == sizeof (void (*)(void)));
}

int main(void) {
  g4(three, three);
  printf("%d %d %d %d\n", total, run(4), g60 == 0, h.m == 0 && h.k == 0 ? h.tag : -1);
  return total == 124 ? 0 : 1;
}
