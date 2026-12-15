/* A libc builtin calls the program's declaration of the function's C name,
   under its assembler name (as GCC does): `__builtin_strlen` here calls
   `my_len`. The argument is not a constant, which GCC would fold. */
#include <stdio.h>
unsigned long strlen(const char *) __asm__("my_len");
unsigned long my_len(const char *s) __asm__("my_len");
unsigned long my_len(const char *s) { (void)s; return 7; }
static const char *volatile argp = "x";
int main(void) {
  const char *arg = argp;
  printf("%lu\n", __builtin_strlen(arg));
  return 0;
}
