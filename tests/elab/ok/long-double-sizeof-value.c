/* x87 extended long double values on x86_64-linux (milestone 15): a
   long double constant in a sizeof operand, an object with a constant
   initialiser, and a long double constant cast in an integer constant
   expression. */
int a[sizeof(1.0L)];
long double x = 1.0L / 3;
int b[(int)2.5L];
