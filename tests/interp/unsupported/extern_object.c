/* expect-unsupported: external-object */
/* A libc object outside the model: POSIX's environ. */
extern char **environ;
int main(void) { char **e = environ; return e == 0; }
