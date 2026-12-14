/* expect: cpp.if-char */
/* The value is that of the last character, as for u'ab' outside #if. */
#if u'ab' == u'b'
int x;
#else
#error u'ab' is not u'b'
#endif
