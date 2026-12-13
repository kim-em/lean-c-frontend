/* The types of the infinity builtins: double, and float with the suffix f. */
int a = sizeof(__builtin_inf()), b = sizeof(__builtin_inff());
int c = sizeof(__builtin_huge_val()), d = sizeof(__builtin_huge_valf());
double _Complex z = __builtin_complex(__builtin_inf(), 1.0);
float _Complex w = __builtin_complex(-__builtin_inff(), 1.0f);
