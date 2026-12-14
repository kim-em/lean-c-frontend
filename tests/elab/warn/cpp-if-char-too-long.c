/* expect: cpp.if-char */
/* gcc: character constant too long for its type|multi-character literal cannot have an encoding prefix */
/* The value is that of the last character, as for u'ab' outside #if. */
#if u'ab' == u'b'
int x;
#else
#error u'ab' is not u'b'
#endif
