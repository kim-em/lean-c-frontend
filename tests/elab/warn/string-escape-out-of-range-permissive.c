/* expect: const.escape-out-of-range -fpermissive */
/* gcc: (hex|octal) escape sequence out of range */
/* With -fpermissive, a warning (#78); each code unit keeps its low bits. */
typedef unsigned short char16_t;
char s[] = "\x1234\777";
_Static_assert(sizeof s == 3, "");
char16_t s16[] = u"\x12345";
_Static_assert(sizeof s16 == 4, "");
