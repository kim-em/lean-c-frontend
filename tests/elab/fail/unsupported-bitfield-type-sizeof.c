/* expect: unsupported.bit-field-type at 4:19 */
/* GCC's type of a comma expression's value of a 5-bit field has 1 byte. */
struct s { unsigned f : 5; } v;
int n = sizeof ((0, v.f));
