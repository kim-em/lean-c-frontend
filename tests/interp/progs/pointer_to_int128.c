/* Pointer to integer conversions (#78 review): to a wider integer the
   address is sign-extended, as GCC does on both targets, at run time and in
   static initialisers; `&*q` is `q`, also for an integer-valued pointer, in
   static initialisers too (C11 6.5.3.2p3). */
extern int printf(const char *, ...);
static int g;
__int128 a = (__int128)(void *)-1;
unsigned __int128 b = (unsigned __int128)(void *)-1;
__int128 c = (__int128)(void *)0x8000000000000000;
__int128 c2 = (__int128)(void *)0x7fffffffffffffff;
int n = (int)&*(int *)0;
long n2 = (long)&*(int *)16;
int *q = &*(int *)0;
int *q2 = &*&g;
int main(void) {
  volatile long m = -1;
  void *p = (void *)m;
  __int128 d = (__int128)p;
  unsigned __int128 e = (unsigned __int128)p;
  int *z = 0;
  long y = (long)&*z;
  printf("%d %d %d %d %d %d\n", a == -1, b == (unsigned __int128)-1, c < 0, c2 > 0, d == -1,
         e == (unsigned __int128)-1);
  printf("%d %ld %d %d %ld\n", n, n2, q == 0, q2 == &g, y);
  return 0;
}
