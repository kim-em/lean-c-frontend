/* The type of a `long double` complex part is known without its value. */
extern long double _Complex z;
extern long double w;
unsigned long n = sizeof(__real__ z) + sizeof(__imag__ z) + sizeof(__real__ w);
int f(void) { return sizeof(__real__ z) == 16 && sizeof(__imag__ z) == 16; }
