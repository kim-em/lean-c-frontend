/* An escape of a character from 0x80 in a system header: GCC 14 takes the
   character there, without a diagnostic (as for an unknown escape), so
   "\é" is "é" in a literal without a prefix or with u8 (#626). */
#include "system-header-escape-utf8.h"
int main(void) { return s[0] == t[1] && s[1] == t[2] && u == 3 ? 0 : 1; }
