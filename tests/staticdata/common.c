/* Common symbols (GCC's `common` attribute on a tentative definition):
   their size and alignment, and the tentative definitions that are not
   common symbols. */
int c_int __attribute__((common));
long c_arr[3] __attribute__((common));
char c_aligned[5] __attribute__((common, aligned(64)));
_Alignas(32) short c_alignas __attribute__((common));
struct pair { int a; double b; } c_struct __attribute__((common));
const int c_const __attribute__((common));
/* The last tentative definition decides. */
int c_late;
int c_late __attribute__((common));
int c_reset __attribute__((common));
int c_reset;
extern int c_extern_after;
int c_extern_after __attribute__((common));
extern int c_extern_after;
/* Not common symbols. */
int plain;
int nocommon_one __attribute__((nocommon));
int c_init __attribute__((common)) = 3;
int c_zero __attribute__((common)) = 0;
static int c_static __attribute__((common));
int c_weak __attribute__((common, weak));
int c_section __attribute__((common, section(".data.cs")));
int *use_static = &c_static;
