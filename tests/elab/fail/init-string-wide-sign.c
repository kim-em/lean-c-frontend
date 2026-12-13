/* expect: init.string-type */
/* char16_t is unsigned short: short is not compatible with it (C11 6.7.9p15). */
short a[] = u"x";
