/* expect: unsupported.transparent-union */
/* A later member of packed structure type: the union and `long` are both
   eight bytes, but GCC gives the union BLKmode and ignores the attribute
   ("union cannot be made transparent"). Whether an aggregate member changes
   the union's mode is not modelled, so any aggregate member is rejected. */
struct __attribute__((packed)) P { char c; int n; char d[3]; };
union u { long n; struct P s; } __attribute__((transparent_union));
