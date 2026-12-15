/* expect: profile.bit-field-type at 6:19 */
/* sizeof of a bit-field value, whose type GCC makes a type of the field's
   width (issue #102): 1 in GCC, sizeof (unsigned int) with the declared
   type. */
struct S { unsigned f : 3; } s;
unsigned long n = sizeof ((0, s.f));
