/* expect: unsupported.atomic-weak-effects */
/* GCC does not evaluate the `weak` argument of the generic
   compare-exchange on an object of a size it has no sized operation for,
   where C evaluates it (#160). */
struct s24 { char b[24]; } o, e, d;
int f(int n) { return __atomic_compare_exchange(&o, &e, &d, (n++, 1), 5, 5); }
