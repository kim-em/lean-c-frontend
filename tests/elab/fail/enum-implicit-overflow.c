/* expect: enum.overflow -std=c23 */
/* No signed type is wider than long here. */
enum H { HA = 0x7fffffffffffffffL, HB };
