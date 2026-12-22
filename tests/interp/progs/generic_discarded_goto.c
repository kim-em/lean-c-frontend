/* A variable length array in an association that is not selected does not
   make the function variably modified, so a computed goto in it is
   supported, as in GCC (#344 review). */
int main(int argc, char **argv) {
  (void)argv;
  (void)_Generic(0, int: 0, default: ({ int v[argc]; v[0] = 0; 0; }));
  void *p = &&out;
  goto *p;
out:
  return 3;
}
