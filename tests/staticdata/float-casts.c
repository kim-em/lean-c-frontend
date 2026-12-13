/* A floating constant as the immediate operand of a cast to an integer
   type is an integer constant expression (C11 6.6p6). */
int a[4];
int *p = &a[(int)1.5];
int *q = (int *)(long)2.5;
_Bool *r = (_Bool *)(_Bool)0.5;
int *nul(void) { return (int)0.5; }
/* An arithmetic constant condition selects an arm of an address constant. */
int *s = 0.5 ? &a[1] : &a[2];
int *t = -0.0 ? &a[1] : &a[2];
