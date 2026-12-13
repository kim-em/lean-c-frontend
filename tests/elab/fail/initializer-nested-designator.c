/* expect: unsupported.initializer */
struct P { int x, y; } a[] = { [1].x = 1, 2 };
