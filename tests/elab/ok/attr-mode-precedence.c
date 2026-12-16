/* Several `mode` attributes on one declaration (#135): each applies, in
   turn, to the type the ones before it give, in GCC's order: the
   declarator's, those after it, those before a later declarator, then the
   specifiers', whose runs of consecutive attributes apply from the last to
   the first. So the specifiers' first run with a mode gives the type, with
   its last mode. The same for objects, members, prototype parameters and
   K&R parameters. Checked against GCC 11 and 15 with sizeof and _Generic. */
#define Q __attribute__((mode(QI)))
#define H __attribute__((mode(HI)))
#define D __attribute__((mode(DI)))
/* Objects: the specifiers' mode wins over one after the declarator. */
int Q o1 H;
_Static_assert(sizeof o1 == 1, "specifiers before after");
int H o2 Q;
_Static_assert(sizeof o2 == 2, "specifiers before after, reversed");
/* In one position, the last. */
int o3 Q H;
_Static_assert(sizeof o3 == 2, "after: last");
int o4 __attribute__((mode(QI), mode(HI)));
_Static_assert(sizeof o4 == 2, "one list: last");
int Q H o5;
_Static_assert(sizeof o5 == 2, "one run of specifiers: last");
/* Runs of specifier attributes: the first run with a mode. */
Q int H o6;
_Static_assert(sizeof o6 == 1, "first run");
int Q const H o7;
_Static_assert(sizeof o7 == 1, "first run, after the type");
Q D int H o8;
_Static_assert(sizeof o8 == 8, "first run, its last mode");
D int Q H o9;
_Static_assert(sizeof o9 == 8, "first run of one");
/* Before a later declarator: over those after it, under the specifiers'. */
int a0, Q o10 H;
_Static_assert(sizeof o10 == 1, "lead before after");
int H a1, Q o11;
_Static_assert(sizeof o11 == 2, "specifiers before lead");
/* Each mode must suit the type it applies to; these all do. */
float o12 __attribute__((mode(DF))) __attribute__((mode(SF)));
_Static_assert(_Generic(o12, float: 1, default: 0), "DF then SF");
unsigned o13 Q __attribute__((mode(DI)));
_Static_assert(_Generic(o13, unsigned long: 1, default: 0), "signedness kept");
/* Members. */
struct s { int Q m1 H; int H m2 Q; int m3 Q H; };
_Static_assert(sizeof(((struct s *)0)->m1) == 1 && sizeof(((struct s *)0)->m2) == 2
               && sizeof(((struct s *)0)->m3) == 2, "members");
/* Prototype parameters. */
int p1(int Q x H);
_Static_assert(_Generic(&p1, int (*)(signed char): 1, default: 0), "parameter: specifiers");
int p2(int H x Q);
_Static_assert(_Generic(&p2, int (*)(short): 1, default: 0), "parameter: specifiers, reversed");
int p3(int x Q H);
_Static_assert(_Generic(&p3, int (*)(short): 1, default: 0), "parameter: after, last");
int p4(Q int H x);
_Static_assert(_Generic(&p4, int (*)(signed char): 1, default: 0), "parameter: first run");
int p5(double x __attribute__((mode(DF))) __attribute__((mode(SF))));
_Static_assert(_Generic(&p5, int (*)(float): 1, default: 0), "parameter: DF then SF");
/* K&R parameters. */
int kr(x, y, z, w) int Q x H; int H y Q; int z Q H; int Q w; {
  _Static_assert(sizeof x == 1 && sizeof y == 2 && sizeof z == 2 && sizeof w == 1, "K&R");
  return x + y + z + w;
}
