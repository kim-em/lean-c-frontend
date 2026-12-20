/* A statement expression whose body is only an lvalue's expression
   statement (null statements aside) is that lvalue, as in GCC 14, when the
   lvalue is not of array or function type, qualified or atomic and has no
   compound literal (#392): it can be assigned, incremented and have its
   address taken, and `sizeof`, `typeof` and `__auto_type` of one that is a
   bit-field take the field's value. Under `__extension__`, which GCC's
   -pedantic-errors accepts. */
struct S { int a; const int c; };
struct B { unsigned u3 : 3; unsigned long long w40 : 40; };
struct Q { volatile unsigned v : 3; };
int g;
int f(int n, void *vp) {
  int x = 1, *p = &x;
  struct S s = {1, 2};
  struct B b = {1, 2};
  struct Q q = {1};
  __extension__ ({ x; }) = 2;
  __extension__ ({ ; ; x; })++;
  __extension__ ({ *p; }) += 3;
  __extension__ ({ __extension__ ({ x; }); }) -= 1;
  int *px = &__extension__ ({ x; });
  int *pg = &__extension__ ({ g; });
  __extension__ ({ s; }).a = 4;
  __extension__ ({ b.u3; }) = 5;
  __extension__ ({ q.v; }) = 6;
  __extension__ ({ (*(int (*)[n])vp)[0]; }) = 7;
  const int c = 8;
  __typeof__(__extension__ ({ c; })) m = c;
  m = 9;
  __typeof__(__extension__ ({ b.w40; })) t = b.w40;
  __auto_type a = __extension__ ({ b.u3; });
  return *px + *pg + m + (int)t + a + (int)sizeof (__extension__ ({ b.w40; }))
    + (int)__alignof__(__extension__ ({ b.u3; }));
}
