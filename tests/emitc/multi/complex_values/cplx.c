/* double _Complex and float _Complex values passed and returned across
   units, and a complex object defined here. */
double _Complex unit_i = 1.0i;
double _Complex cmul(double _Complex a, double _Complex b) { return a * b; }
float _Complex fconj(float _Complex z) { return __real__ z - __imag__ z * 1.0fi; }
double norm2(double _Complex z) { return __real__ z * __real__ z + __imag__ z * __imag__ z; }
