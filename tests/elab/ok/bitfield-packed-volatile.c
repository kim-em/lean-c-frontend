/* The storage unit of a volatile bit-field in a packed composite: its
   declared type's unit would not be aligned, so it is the bytes that
   hold the field (GCC reads x with one byte on x86-64 and AArch64). */
struct __attribute__((packed)) p1 { volatile unsigned x : 1; unsigned y : 31; } a;
struct __attribute__((packed)) p2 { volatile unsigned short x : 1; unsigned short y : 15; } b;
struct __attribute__((packed, aligned(4))) p3 { volatile unsigned x : 1; unsigned y : 31; } c;
