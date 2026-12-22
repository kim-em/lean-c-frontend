/* Types exponentially larger as trees than in memory (issues #258 and
   #298): a chain of 64 typedefs, each a pointer to a function taking and
   returning the one before, so that T64 is about 2^64 nodes as a tree. The
   output declares each type of more than 256 nodes (from T8 on) once, as a
   generated typedef (`__lcf_tN`, docs/AST.md, *Generated type names*), and
   names it everywhere: in objects, members, parameters, a function
   definition, casts, `sizeof`, a static initialiser, a block-scope chain
   (equal to the file-scope one but built separately and kept apart from
   it, as GCC compares such types structurally, but printed by the same
   names), and inside a variably modified type, which is printed in full
   around the names. A program of its own named `__lcf_t1` keeps the name.
   The interpreter and --emit=json-roundtrip take time linear in the
   depth (#298): the interpreter walks each node of the types once, and
   compares the types of calls by their components' addresses, and the
   JSON round trip compares the decoded program with the original through
   a memo of the pairs of type nodes compared. */
#include <stdio.h>

typedef int T0;
typedef T0 (*T1)(T0);
typedef T1 (*T2)(T1);
typedef T2 (*T3)(T2);
typedef T3 (*T4)(T3);
typedef T4 (*T5)(T4);
typedef T5 (*T6)(T5);
typedef T6 (*T7)(T6);
typedef T7 (*T8)(T7);
typedef T8 (*T9)(T8);
typedef T9 (*T10)(T9);
typedef T10 (*T11)(T10);
typedef T11 (*T12)(T11);
typedef T12 (*T13)(T12);
typedef T13 (*T14)(T13);
typedef T14 (*T15)(T14);
typedef T15 (*T16)(T15);
typedef T16 (*T17)(T16);
typedef T17 (*T18)(T17);
typedef T18 (*T19)(T18);
typedef T19 (*T20)(T19);
typedef T20 (*T21)(T20);
typedef T21 (*T22)(T21);
typedef T22 (*T23)(T22);
typedef T23 (*T24)(T23);
typedef T24 (*T25)(T24);
typedef T25 (*T26)(T25);
typedef T26 (*T27)(T26);
typedef T27 (*T28)(T27);
typedef T28 (*T29)(T28);
typedef T29 (*T30)(T29);
typedef T30 (*T31)(T30);
typedef T31 (*T32)(T31);
typedef T32 (*T33)(T32);
typedef T33 (*T34)(T33);
typedef T34 (*T35)(T34);
typedef T35 (*T36)(T35);
typedef T36 (*T37)(T36);
typedef T37 (*T38)(T37);
typedef T38 (*T39)(T38);
typedef T39 (*T40)(T39);
typedef T40 (*T41)(T40);
typedef T41 (*T42)(T41);
typedef T42 (*T43)(T42);
typedef T43 (*T44)(T43);
typedef T44 (*T45)(T44);
typedef T45 (*T46)(T45);
typedef T46 (*T47)(T46);
typedef T47 (*T48)(T47);
typedef T48 (*T49)(T48);
typedef T49 (*T50)(T49);
typedef T50 (*T51)(T50);
typedef T51 (*T52)(T51);
typedef T52 (*T53)(T52);
typedef T53 (*T54)(T53);
typedef T54 (*T55)(T54);
typedef T55 (*T56)(T55);
typedef T56 (*T57)(T56);
typedef T57 (*T58)(T57);
typedef T58 (*T59)(T58);
typedef T59 (*T60)(T59);
typedef T60 (*T61)(T60);
typedef T61 (*T62)(T61);
typedef T62 (*T63)(T62);
typedef T63 (*T64)(T63);

static int __lcf_t1 = 1;
static int inc(int x) { return x + __lcf_t1; }
static T1 id2(T1 x) { return x; }
static T2 id3(T2 x) { return x; }
static T3 id4(T3 x) { return x; }
static T4 id5(T4 x) { return x; }
static T5 id6(T5 x) { return x; }
static T6 id7(T6 x) { return x; }
static T7 id8(T7 x) { return x; }
static T8 id9(T8 x) { return x; }
static T9 id10(T9 x) { return x; }
static T10 id11(T10 x) { return x; }
static T11 id12(T11 x) { return x; }
static T12 id13(T12 x) { return x; }
static T13 id14(T13 x) { return x; }
static T14 id15(T14 x) { return x; }
static T15 id16(T15 x) { return x; }
static T16 id17(T16 x) { return x; }
static T17 id18(T17 x) { return x; }
static T18 id19(T18 x) { return x; }
static T19 id20(T19 x) { return x; }
static T20 id21(T20 x) { return x; }
static T21 id22(T21 x) { return x; }
static T22 id23(T22 x) { return x; }
static T23 id24(T23 x) { return x; }
static T24 id25(T24 x) { return x; }
static T25 id26(T25 x) { return x; }
static T26 id27(T26 x) { return x; }
static T27 id28(T27 x) { return x; }
static T28 id29(T28 x) { return x; }
static T29 id30(T29 x) { return x; }
static T30 id31(T30 x) { return x; }
static T31 id32(T31 x) { return x; }
static T32 id33(T32 x) { return x; }
static T33 id34(T33 x) { return x; }
static T34 id35(T34 x) { return x; }
static T35 id36(T35 x) { return x; }
static T36 id37(T36 x) { return x; }
static T37 id38(T37 x) { return x; }
static T38 id39(T38 x) { return x; }
static T39 id40(T39 x) { return x; }
static T40 id41(T40 x) { return x; }
static T41 id42(T41 x) { return x; }
static T42 id43(T42 x) { return x; }
static T43 id44(T43 x) { return x; }
static T44 id45(T44 x) { return x; }
static T45 id46(T45 x) { return x; }
static T46 id47(T46 x) { return x; }
static T47 id48(T47 x) { return x; }
static T48 id49(T48 x) { return x; }
static T49 id50(T49 x) { return x; }
static T50 id51(T50 x) { return x; }
static T51 id52(T51 x) { return x; }
static T52 id53(T52 x) { return x; }
static T53 id54(T53 x) { return x; }
static T54 id55(T54 x) { return x; }
static T55 id56(T55 x) { return x; }
static T56 id57(T56 x) { return x; }
static T57 id58(T57 x) { return x; }
static T58 id59(T58 x) { return x; }
static T59 id60(T59 x) { return x; }
static T60 id61(T60 x) { return x; }
static T61 id62(T61 x) { return x; }
static T62 id63(T62 x) { return x; }
static T63 id64(T63 x) { return x; }

struct S {
  T64 top;
  T63 pair[2];
  const T62 *ptr;
};

static struct S s = { id64, { id63, id63 }, 0 };

static T4 down(T64 p, int n) {
  /* The block-scope chain: the same types, built again. */
  typedef int U0;
  typedef U0 (*U1)(U0);
  typedef U1 (*U2)(U1);
  typedef U2 (*U3)(U2);
  typedef U3 (*U4)(U3);
  typedef U4 (*U5)(U4);
  typedef U5 (*U6)(U5);
  typedef U6 (*U7)(U6);
  typedef U7 (*U8)(U7);
  typedef U8 (*U9)(U8);
  typedef U9 (*U10)(U9);
  typedef U10 (*U11)(U10);
  typedef U11 (*U12)(U11);
  typedef U12 (*U13)(U12);
  typedef U13 (*U14)(U13);
  typedef U14 (*U15)(U14);
  typedef U15 (*U16)(U15);
  typedef U16 (*U17)(U16);
  typedef U17 (*U18)(U17);
  typedef U18 (*U19)(U18);
  typedef U19 (*U20)(U19);
  typedef U20 (*U21)(U20);
  typedef U21 (*U22)(U21);
  typedef U22 (*U23)(U22);
  typedef U23 (*U24)(U23);
  typedef U24 (*U25)(U24);
  typedef U25 (*U26)(U25);
  typedef U26 (*U27)(U26);
  typedef U27 (*U28)(U27);
  typedef U28 (*U29)(U28);
  typedef U29 (*U30)(U29);
  typedef U30 (*U31)(U30);
  typedef U31 (*U32)(U31);
  typedef U32 (*U33)(U32);
  typedef U33 (*U34)(U33);
  typedef U34 (*U35)(U34);
  typedef U35 (*U36)(U35);
  typedef U36 (*U37)(U36);
  typedef U37 (*U38)(U37);
  typedef U38 (*U39)(U38);
  typedef U39 (*U40)(U39);
  typedef U40 (*U41)(U40);
  typedef U41 (*U42)(U41);
  typedef U42 (*U43)(U42);
  typedef U43 (*U44)(U43);
  typedef U44 (*U45)(U44);
  typedef U45 (*U46)(U45);
  typedef U46 (*U47)(U46);
  typedef U47 (*U48)(U47);
  typedef U48 (*U49)(U48);
  typedef U49 (*U50)(U49);
  typedef U50 (*U51)(U50);
  typedef U51 (*U52)(U51);
  typedef U52 (*U53)(U52);
  typedef U53 (*U54)(U53);
  typedef U54 (*U55)(U54);
  typedef U55 (*U56)(U55);
  typedef U56 (*U57)(U56);
  typedef U57 (*U58)(U57);
  typedef U58 (*U59)(U58);
  typedef U59 (*U60)(U59);
  typedef U60 (*U61)(U60);
  typedef U61 (*U62)(U61);
  typedef U62 (*U63)(U62);
  typedef U63 (*U64)(U63);
  U64 u = 0;
  (void)u;
  T63 a[n];
  for (int k = 0; k < n; k++) a[k] = p(id63);
  T63 (*vla)[n] = &a;
  return (T4)(*vla)[n - 1](id62)(id61)(id60)(id59)(id58)(id57)(id56)(id55)(id54)(id53)(id52)(id51)(id50)(id49)(id48)(id47)(id46)(id45)(id44)(id43)(id42)(id41)(id40)(id39)(id38)(id37)(id36)(id35)(id34)(id33)(id32)(id31)(id30)(id29)(id28)(id27)(id26)(id25)(id24)(id23)(id22)(id21)(id20)(id19)(id18)(id17)(id16)(id15)(id14)(id13)(id12)(id11)(id10)(id9)(id8)(id7)(id6)(id5)(id4);
}

int main(void) {
  T64 p64 = s.top;
  T63 p63 = p64(id63);
  T62 p62 = p63(id62);
  T61 p61 = p62(id61);
  T60 p60 = p61(id60);
  T59 p59 = p60(id59);
  T58 p58 = p59(id58);
  T57 p57 = p58(id57);
  T56 p56 = p57(id56);
  T55 p55 = p56(id55);
  T54 p54 = p55(id54);
  T53 p53 = p54(id53);
  T52 p52 = p53(id52);
  T51 p51 = p52(id51);
  T50 p50 = p51(id50);
  T49 p49 = p50(id49);
  T48 p48 = p49(id48);
  T47 p47 = p48(id47);
  T46 p46 = p47(id46);
  T45 p45 = p46(id45);
  T44 p44 = p45(id44);
  T43 p43 = p44(id43);
  T42 p42 = p43(id42);
  T41 p41 = p42(id41);
  T40 p40 = p41(id40);
  T39 p39 = p40(id39);
  T38 p38 = p39(id38);
  T37 p37 = p38(id37);
  T36 p36 = p37(id36);
  T35 p35 = p36(id35);
  T34 p34 = p35(id34);
  T33 p33 = p34(id33);
  T32 p32 = p33(id32);
  T31 p31 = p32(id31);
  T30 p30 = p31(id30);
  T29 p29 = p30(id29);
  T28 p28 = p29(id28);
  T27 p27 = p28(id27);
  T26 p26 = p27(id26);
  T25 p25 = p26(id25);
  T24 p24 = p25(id24);
  T23 p23 = p24(id23);
  T22 p22 = p23(id22);
  T21 p21 = p22(id21);
  T20 p20 = p21(id20);
  T19 p19 = p20(id19);
  T18 p18 = p19(id18);
  T17 p17 = p18(id17);
  T16 p16 = p17(id16);
  T15 p15 = p16(id15);
  T14 p14 = p15(id14);
  T13 p13 = p14(id13);
  T12 p12 = p13(id12);
  T11 p11 = p12(id11);
  T10 p10 = p11(id10);
  T9 p9 = p10(id9);
  T8 p8 = p9(id8);
  T7 p7 = p8(id7);
  T6 p6 = p7(id6);
  T5 p5 = p6(id5);
  T4 p4 = p5(id4);
  T3 p3 = p4(id3);
  T2 p2 = p3(id2);
  T1 p1 = p2(inc);
  T62 c = s.pair[1](id62);
  s.ptr = &c;
  T4 d = down(s.top, 3);
  T3 e = d(id3);
  printf("%d %d %d %d %d\n", p1(41), (*s.ptr)(id61) == id61, e == id3,
         sizeof (T64) == sizeof (void (*)(void)), (int)((T61)0 == 0));
  return p1(0) - 1;
}
