/* expect: const.not-constant -std=c23 */
/* Only the member an empty initialiser initialises (the first named one)
   is a named constant (C23 6.6p16, C11 6.7.9p10): `u.f` is not, so the cast
   of its value is not an integer constant expression. */
union U { int a; float f; };
constexpr union U u = {};
_Static_assert((int)u.f == 0, "inactive");
