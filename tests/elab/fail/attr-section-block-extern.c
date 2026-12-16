/* expect: attr.section-not-allowed at 6:29 */
/* GCC rejects `section` on a block-scope object that is not static, an
   extern one included, also when its assembler name makes it the object
   of another name (#153). */
int a = 2;
int main(void) { extern int other __asm__("a") __attribute__((section("foo"))); return other; }
