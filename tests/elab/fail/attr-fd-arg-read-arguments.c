/* expect: attr.bad-argument */
/* fd_arg_read takes one argument (#376 review). */
void f(int) __attribute__((fd_arg_read));
