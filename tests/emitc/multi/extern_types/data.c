/* Objects declared elsewhere with incomplete types: an array of unknown
   size, a structure whose members main.c never sees, and a const table
   whose address another unit's static initialiser takes. */
struct config { int width, height; const char *name; double scale; };
struct config cfg = { 640, 480, "vga", 1.5 };
int primes[] = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29 };
const int primes_count = sizeof primes / sizeof primes[0];
const unsigned char lut[256] = { [0] = 1, [1] = 2, [128] = 3, [255] = 4 };
int area(const struct config *c) { return c->width * c->height; }
const char *config_name(const struct config *c) { return c->name; }
