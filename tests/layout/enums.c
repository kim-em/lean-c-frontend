/* Enumerations whose values fit int (valid in every mode). */
enum e1 { E1A, E1B, E1C };
enum e2 { E2A = -1, E2B = 1 };
enum e3 { E3A = 2147483647 };
enum e4 { E4A = -2147483647 - 1, E4B };
enum e5 { E5A = 'a', E5B = sizeof(int), E5C = E5A + E5B, E5D = (int)3.9 };
enum e6 { E6A = 10, E6B = 5, E6C, E6D = E6C * 2 };
enum e7 { E7A = 1 << 30, E7B = -(1 << 30) };
enum e8 { E8A = 0 };
enum e9 { E9A = 0x7fffffff, E9B = -0x7fffffff };
enum { ANON1 = 7, ANON2 };
struct es { enum e2 a; enum e1 b : 2; };
