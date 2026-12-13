/* expect: decl.constexpr-value -std=c23 */
constexpr double _Complex z = __builtin_complex(1.0, 0.1);
constexpr float im = __imag__ z;
