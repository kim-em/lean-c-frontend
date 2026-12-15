/* expect: const.escape-out-of-range */
/* C11 6.4.4.4p9: an escape in a u"" literal must fit char16_t. */
typedef unsigned short char16_t;
char16_t s16[] = u"\x12345";
