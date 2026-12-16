/* expect: profile.machine-constraint at 4:17 */
/* A register class of x86-64 other than r: rax, as for cpuid. */
unsigned f(unsigned x) {
  __asm__ ("" : "+a"(x));
  return x;
}
