/* lean-cfront: -std=c23 */
/* needs: gcc13 */
/* constexpr complex objects (C23 6.7.1): their parts are constant, and a
   complex initialiser of a real object needs an explicit conversion. */
#define C(x, y) __builtin_complex((double)(x), (double)(y))
constexpr double _Complex z = C(1.5, -2.0);
constexpr double im = __imag__ z;
constexpr double re = __real__ z;
constexpr double r = (double)C(1.0, 0.0);
constexpr float _Complex fz = 2.0;
constexpr double _Complex dz = (float _Complex)C(0.5, 0.25);
