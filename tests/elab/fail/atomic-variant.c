/* expect: unsupported.atomic-variant */
/* `AV` is the volatile atomic `struct S` formed while `struct S` is
   incomplete (4-aligned); `volatile A0`, formed after, is another variant
   with the same qualifiers, 8-aligned in GCC. */
struct S;
typedef _Atomic struct S A0;
typedef volatile _Atomic struct S AV;
struct S { int a, b; };
struct W { char c; volatile A0 v; };
