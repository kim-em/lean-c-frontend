/* expect: profile.mode at 3:36 */
/* On a typedef (as glibc's <sys/types.h> once defined int8_t). */
typedef unsigned u8 __attribute__((mode(QI)));
u8 v = 200;
