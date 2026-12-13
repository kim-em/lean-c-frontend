/* lean-cfront: -std=c17 */
/* A packed enum has the smallest compatible type, from the character types. */
enum __attribute__((packed)) a { A0 = 255 };
enum b { B0 = -1, B1 = 200 } __attribute__((packed));
enum __attribute__((packed)) c { C0 = 256 };
_Static_assert(sizeof(enum a) == 1 && sizeof(enum b) == 2 && sizeof(enum c) == 2, "");
