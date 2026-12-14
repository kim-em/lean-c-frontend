/* expect: const.not-constant -std=c23 */
/* An integer member other than the first named one of an empty-initialised
   constexpr union is not a named constant either (C23 6.6p16). */
union U { int a; long b; };
constexpr union U u = {};
_Static_assert(u.b == 0, "inactive");
