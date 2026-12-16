/* expect: decl.conflicting-types */
/* An atomic parameter type is changed by the default argument promotions
   when its base is, as GCC reads it (#159). */
int f();
int f(_Atomic short);
