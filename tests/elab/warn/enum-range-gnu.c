/* expect: enum.value-out-of-range */
/* gcc: ISO C restricts enumerator values to range of */
enum E { A = 1u << 31 };
