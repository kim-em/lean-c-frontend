/* expect: attr.section-not-allowed */
int main(void) { int x __attribute__((section("s"))) = 0; return x; }
