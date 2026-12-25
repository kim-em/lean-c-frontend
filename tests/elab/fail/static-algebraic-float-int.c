/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor converts a floating
   value that is not known to an integer, which C does not define where it
   is out of range (6.3.1.4p1; GCC folds it to 0, as if C defined it). */
double d;
int q = (int)d * 0;
