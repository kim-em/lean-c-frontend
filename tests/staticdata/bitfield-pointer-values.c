/* Integer-valued pointer constants converted to an integer initialise a
   bit-field with their low bits, as GCC stores them, at any width. */
struct S { unsigned long a : 64; unsigned long b : 32; unsigned long c : 3; long d : 8; };
struct S s1 = { (unsigned long)(void *)5, (unsigned long)(void *)5, (unsigned long)(void *)5,
                (long)(void *)-1 };
struct S s2 = { (unsigned long)(void *)0, (unsigned long)(char *)-1, (unsigned long)(void *)13,
                (long)(void *)0x1ff };
union U { unsigned long b : 64; long c : 7; };
union U u1 = { (unsigned long)(void *)7 };
union U u2 = { .c = (long)(void *)-2 };
