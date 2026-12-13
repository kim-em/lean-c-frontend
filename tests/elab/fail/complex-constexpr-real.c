/* expect: decl.constexpr-value -std=c23 */
constexpr double r = __builtin_complex(1.0, 0.0);
