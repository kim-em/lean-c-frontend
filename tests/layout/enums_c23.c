/* needs: gcc13 */
/* dialects: c23 gnu23 */
/* C23 enumerations with a fixed underlying type. */
enum f1 : unsigned char { F1A = 1, F1B = sizeof(F1A), F1C = 255 };
enum f2 : long { F2A = 1, F2B = -5 };
enum f3 : unsigned long long { F3A = 0xffffffffffffffff };
enum f4 : short;
enum f4 : short { F4A = -32768, F4B = 32767 };
enum f5 : _Bool { F5A = 0, F5B = 1 };
typedef int myint;
enum f6 : const myint { F6A = 3 };
struct fs { enum f1 a; enum f2 b; char c; };
