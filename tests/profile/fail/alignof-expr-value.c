/* expect: profile.alignof-expr plain=unsupported.alignof-expr at 5:19 */
/* GCC gives t + 1 the aligned type of t, and t + 1L not (#356). */
typedef long L __attribute__((aligned(16)));
L t;
unsigned long n = __alignof__(t + 1);
