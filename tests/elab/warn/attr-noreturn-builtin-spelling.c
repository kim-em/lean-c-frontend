/* expect: attr.ignored */
/* gcc: ignoring attribute .noreturn. in declaration of a built-in function .__builtin_abs. because it conflicts with attribute .const. */
/* The built-ins' own spellings carry their attributes too (#379). */
int __builtin_abs(int) __attribute__((noreturn));
