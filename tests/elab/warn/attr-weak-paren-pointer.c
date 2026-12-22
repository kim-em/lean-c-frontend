/* expect: attr.ignored */
/* gcc: 'weak' attribute does not apply to types */
/* At the start of parentheses around a pointer declarator, the attributes
   appertain to the pointed-to type: GCC 14 ignores those of a
   declaration there (#543), so `p` is not weak. */
int (__attribute__((weak)) *p) = 0;
