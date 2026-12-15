/* expect: expr.typeof-bitfield at 3:21 */
struct s { unsigned f : 5; } v;
typedef __typeof__(v.f) T;
