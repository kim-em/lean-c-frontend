/* expect: profile.nested-tag-body at 5:49 count 1 */
/* #347 (lvcc's v2): an attributed enum body in sizeof in an array bound. */
enum { N = 1 };
int f(void) {
    static unsigned long x = sizeof(char[sizeof(enum __attribute__((packed, unused)) { N = 2 })][N]);
    return x;
}
int main(void) { return f(); }
