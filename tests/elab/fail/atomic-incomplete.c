/* expect: unsupported.atomic-incomplete */
/* `_Atomic` of an enumeration that is still incomplete (GNU forward
   declaration); of a structure or union, it is supported. */
enum E;
_Atomic enum E *p;
