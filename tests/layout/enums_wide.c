/* needs: gcc13 */
/* dialects: gnu11 gnu17 gnu23 c23 */
/* Enumerations with values outside int (GNU extension; allowed in C23). */
enum w1 { W1A = 1, W1B = 0x100000000 };
enum w2 { W2A = -1, W2B = 0x80000000 };
enum w3 { W3A = 1, W3B = 0x80000000 };
enum w4 { W4A = 0x8000000000000000 };
enum w5 { W5A = 0xffffffffffffffff };
enum w6 { W6A = -0x7fffffffffffffff - 1, W6B = 0x7fffffffffffffff };
enum w7 { W7A = 4294967295u, W7B };
enum w8 { W8A = 5, W8B = sizeof(W8A), W8C = 0x100000000, W8D = sizeof(W8C), W8E = 7, W8F = sizeof(W8E) };
/* An implicit value that does not fit the previous constant's type takes
   the first wider type of the same signedness (C23 6.7.2.2, and GCC 13 and
   later in every dialect). */
enum w9 { W9A = 2147483647, W9B, W9C = sizeof(W9B), W9D = (W9B > -1) };
enum w10 { W10A = 4294967295U, W10B, W10C = sizeof(W10B), W10D = (W10B > -1) };
enum w11 { W11A = 2147483647U, W11B, W11C = sizeof(W11B) };
enum w12 { W12A = 9223372036854775807UL, W12B, W12C = sizeof(W12B) };
/* Values beyond 64 bits (GCC 13 and later): the compatible type is
   unsigned __int128 or __int128. */
enum w21 { W21A = (__int128)1 << 70 };
enum w22 { W22A = -((__int128)1 << 70) };
enum w23 { W23A = (unsigned __int128)1 << 127 };
enum w24 { W24A = 0xffffffffffffffff, W24B };
enum w25 { W25A = -1, W25B = 0xffffffffffffffff };
enum w26 { W26A = (__int128)1 << 40, W26B = (__int128)5 };
enum w27 { W27A = (unsigned __int128)3, W27B = (__int128)((unsigned __int128)1 << 127) };
enum w28 { W28A = ~(unsigned __int128)0 - 1, W28B };
/* An implicit value past the largest long or unsigned long is widened to
   __int128 or unsigned __int128 while the enum is defined (so sizeof is 16
   there), as GCC 13 and later do; afterwards the constants have the
   enumerated type, whose compatible type holds every value. */
enum w29 { W29A = 0x7fffffffffffffffL, W29B, W29C = sizeof(W29B) };
enum w30 { W30A = 18446744073709551615u, W30B, W30C = sizeof(W30B) };
