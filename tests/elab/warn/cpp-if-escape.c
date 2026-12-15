/* expect: cpp.if-escape */
/* gcc: hex escape sequence out of range */
/* In #if, as in GCC's preprocessor, a warning in every mode; the code unit
   keeps its low bits, as in the elaborator with -fpermissive. */
#if '\x1234' == 0x34 && '\x180' < 0 && u'\x12345' == 0x2345 && L'\x1ffffffff' == -1
int x;
#else
#error out-of-range escapes are not truncated
#endif
