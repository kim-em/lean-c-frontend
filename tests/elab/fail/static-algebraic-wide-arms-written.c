/* expect: init.not-constant */
/* Arms of the same value whose condition is not known (#631), with their
   addresses in extensions to a wider type: each must be written the same
   way in both, as at a pointer's width, and `&a[1]` is not `a` plus 4
   (GCC: not constant). */
__extension__ typedef __int128 I128;
int g, a[2];
long q = (long)(g ? (I128)(long)&a[1] : (I128)((long)a + 4));
