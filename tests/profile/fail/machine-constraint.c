/* expect: profile.machine-constraint at 4:41 count 2 */
/* x86-64's N (an unsigned 8-bit immediate), with the register class d. */
void out(unsigned char v) {
  __asm__ volatile ("outb %b0, %w1" : : "a"(v), "Nd"(0x80));
}
