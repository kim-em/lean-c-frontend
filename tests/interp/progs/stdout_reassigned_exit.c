/* printf, puts and putchar write to the stream stdout points to now: with
   stdout = stderr nothing reaches stdout, so _Exit loses nothing; after
   stdout is restored and flushed, _Exit keeps what was written. */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  FILE *o = stdout;
  stdout = stderr;
  puts("to stderr");
  printf("to stderr\n");
  putchar('\n');
  stdout = o;
  puts("to stdout");
  fflush(stdout);
  stdout = stderr;
  puts("to stderr");
  _Exit(8);
}
