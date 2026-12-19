/* aligned on the declarations of an object, one of them a block-scope
   extern whose prior declaration a local hides (#363 review, #350): the
   alignment is lowered when every declaration has aligned with the
   entity's type complete there (a, 4, as GCC 14), and not when one has no
   aligned (b and c, as GCC 14). */
long a[2] __attribute__((aligned(4)));
int fa(void) { int a = 0; { extern long a[] __attribute__((aligned(4))); return __alignof__(a); } }
long b[2];
int fb(void) { int b = 0; { extern long b[] __attribute__((aligned(4))); return __alignof__(b); } }
long c[2] __attribute__((aligned(4)));
int fc(void) { int c = 0; { extern long c[2]; return __alignof__(c); } }
