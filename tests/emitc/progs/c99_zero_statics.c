/* lean-cfront: -std=c99 */
/* Found by musl (tests/realcode/musl.sh). In c99 there are no empty
   initialiser braces: an all-zero object of static storage duration was
   printed `= {0}`, which elaborates to an explicit zero first element and
   prints otherwise, so printing the output again changed it (asctime.c,
   a64l.c). And an automatic structure initialised without its flexible
   array member got a zero step for that member, printed as a memcpy of
   zero bytes (glob.c). In every dialect, a block-scope static scalar
   without an initialiser was printed `= 0`, which elaborates to a
   conversion of 0 and prints as `0U` or `0x0p+0` (mbrlen.c, setenv.c). */
#include <stdio.h>
#include <string.h>

struct match {
  struct match *next;
  int n;
  char name[];
};

struct pair { int a; long b[3]; };

static char file_buf[8];
static struct pair file_pair;
static const int file_zeros[4];

static char *fill(int x) {
  static char buf[16];
  static struct pair p;
  p.b[1] += x;
  buf[0] = (char)('a' + x);
  buf[1] = (char)('0' + (int)p.b[1]);
  return buf;
}

static unsigned next(void) {
  static unsigned internal;
  static double scale;
  static long *last;
  scale += 0.5;
  last = (long *)0;
  return internal++ + (unsigned)(scale * 2) + (last != 0);
}

static int count(struct match *m) {
  int k = 0;
  for (; m; m = m->next) k += m->n;
  return k;
}

int main(void) {
  struct match head = { .next = NULL }, *tail = &head;
  struct match second = { 0 };
  second.n = 5;
  tail->next = &second;
  /* (One call per statement: the order of evaluation of arguments is
     unspecified.) */
  printf("%s ", fill(1));
  printf("%s\n", fill(2));
  printf("%d %d %d\n", count(&head), head.n, (int)strlen(file_buf));
  printf("%ld %d\n", file_pair.b[2], file_zeros[3]);
  printf("%u ", next());
  printf("%u\n", next());
  return 0;
}
