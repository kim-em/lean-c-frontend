/* expect: unsupported.attribute -std=gnu23 */
/* hardbool changes the representation of false and true. */
typedef unsigned char B __attribute__((hardbool(0x55, 0xaa)));
B b = 0;
