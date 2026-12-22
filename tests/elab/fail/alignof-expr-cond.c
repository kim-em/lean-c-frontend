/* expect: unsupported.alignof-expr at 6:16 */
/* c ? t : 1L is 8 and c ? t : t is 16 in GCC for L t: as for arithmetic,
   the value of a conditional keeps an operand's aligned type only for
   operands GCC finds of the same type node (#356). */
typedef long L __attribute__((aligned(16))); L t; int c;
int x = sizeof(__alignof__(c ? t : t));
