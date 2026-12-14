/* long double appears in declarations and sizeof, but no value of that
   type is computed. */
long double ldfn(long double);
struct S { long double x; };
unsigned long size = sizeof(long double) + sizeof(struct S);
