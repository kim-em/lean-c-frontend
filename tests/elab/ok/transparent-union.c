/* GCC's transparent_union, in each accepted form: after the keyword, after
   the closing brace, and on glibc's typedef of an untagged union; with
   integer, enumerated and pointer first members, and smaller members after
   the first. (Calls that convert an argument into the union are in
   tests/emitc/progs/transparent_union.c: -pedantic-errors rejects them
   outside system headers, as an ISO C constraint violation.) */
struct sockaddr_x { unsigned short family; };
typedef union { struct sockaddr_x *x; void *v; } __attribute__((transparent_union)) ARG;
typedef union { const struct sockaddr_x *x; const void *v; } __attribute__((__transparent_union__)) CARG;
union __attribute__((transparent_union)) num { long l; int i; unsigned char c; _Bool b; };
enum e { E0, E1 };
union en { enum e x; unsigned u; } __attribute__((transparent_union));
union cq { const long x; long y; } __attribute__((transparent_union));

int take(ARG a);
int ctake(CARG a);
long val(union num n);
unsigned colour(union en e) { return e.u; }

int pass(ARG a, CARG c, union num n) { return take(a) + ctake(c) + (int)val(n); }
