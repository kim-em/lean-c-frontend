/* A static table of pointers to functions of another unit, and a pointer
   to a function of a third. */
int add(int, int);
int sub(int, int);
int (*get_mul(void))(int, int);
int (*const ops[2])(int, int) = { add, sub };
int (*const first_op)(int, int) = &add;
int same_add(int (*f)(int, int)) { return f == add; }
