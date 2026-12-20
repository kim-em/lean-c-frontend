/* expect: conv.char-pointer-sign */
/* gcc: pointer targets in passing argument 1 of 'sprintf' differ in signedness */
/* WinQuake's host_cmd.c:1046 and :1048 (#418): an `unsigned char *` as
   `sprintf`'s first argument, a fixed parameter of type `char *` of a
   prototyped (variadic) function. The variadic arguments have no
   parameter type, so no conversion: the `unsigned char *` passed for
   `%s` is not diagnosed (by GCC neither). */
#include <stdio.h>
typedef unsigned char byte;
void Host_Name(int n) {
  unsigned char cmd[64];
  byte name[16];
  sprintf(cmd, "name %d", n);
  sprintf(cmd, "%s", name);
}
