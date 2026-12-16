/* expect: attr.section-not-allowed -std=gnu23 */
/* An automatic constexpr object is a local variable too: GCC rejects its
   section (a static constexpr one keeps it) (#153 review). */
int f(void) { constexpr int x __attribute__((section("s"))) = 0; return x; }
