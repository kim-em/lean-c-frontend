/* expect: profile.long-double at 2:23 */
int a = _Generic(1.0, long double: 1, default: 2);
