/* expect: init.array at 5:35 */
/* An array is not initialised from a compound literal with a volatile
   part in an automatic initialiser (#342), as in GCC, which never takes
   an array's automatic initialiser as the braced list it holds. */
int f(void) { volatile int a[2] = (volatile int[2]){1, 2}; return a[1]; }
