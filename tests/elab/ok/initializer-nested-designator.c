/* A nested designator in an array of unknown size: [1].x leaves the
   position in a[1], so 2 initialises a[1].y and the array has 2 elements. */
struct P { int x, y; } a[] = { [1].x = 1, 2 };
