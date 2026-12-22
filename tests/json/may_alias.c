/* GCC's may_alias (#480; docs/AST.md, May-alias types): on a type's
   qualifiers ("mayAlias": true) and on a structure or union ("mayAlias"
   on the composite). */
typedef int I __attribute__((may_alias));
typedef I *IP;
struct __attribute__((may_alias)) S { short a, b; };
long f(long *p) {
  ((IP)p)[0] = 1;
  ((struct S *)p)->b = 2;
  I *q = (I *)p;
  return *p + q[0];
}
