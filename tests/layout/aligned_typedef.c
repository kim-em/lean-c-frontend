/* `aligned` on a typedef of an anonymous structure raises its alignment
   without changing its size, as glibc's __pthread_unwind_buf_t uses. */
typedef struct { char c[20]; int x; } T __attribute__((aligned));
typedef struct { char c[3]; } U __attribute__((aligned(8)));
typedef struct { long l[4]; } V __attribute__((__aligned__(32)));
struct W { char a; T t; };
struct X { U u; char b; };
struct Y { char a; V v[2]; };
