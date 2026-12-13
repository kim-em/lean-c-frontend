/* The System V ABI's alignment of array objects of 16 bytes or more: at
   least 16 (GCC emits .align 16 for each, also with
   _Alignas(0), which has no effect), without changing the array
   type's alignment or that of array members. */
char data[16];
char small[15];
short words[8];
char grid[2][8];
static char local[32] __attribute__((used));
extern char ext[16];
char tent[];
char tent[20];
struct holder { char c; char arr[16]; } h;
_Alignas(0) char zero[16] = {1};
_Static_assert(_Alignof(char[16]) == 1, "the type is unchanged");
_Static_assert(__builtin_offsetof(struct holder, arr) == 1, "members are unchanged");
