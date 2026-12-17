/* expect-ub: vla-size */
/* Run without arguments, argc is 1, so the bound of argv is 0 (#148). */
int main(int argc, char *argv[argc - 1]) { (void)argv; return 0; }
