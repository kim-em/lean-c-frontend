/* GCC's `common` attribute on tentative definitions (GCC manual, Common
   Variable Attributes), as GCC 11, 13 and 15 decide it: an external
   tentative definition is a common symbol when its last tentative
   definition has the attribute, and it is not weak or in a section; any
   other object is an ordinary one, as is every tentative definition
   without the attribute. `nocommon` is the default. */
int c_int __attribute__((common));
long c_arr[3] __attribute__((common));
char c_aligned[5] __attribute__((common, aligned(64)));
__attribute__((common)) int c_first, c_second;
int c_late;
int c_late __attribute__((common));
extern int c_extern_after;
int c_extern_after __attribute__((common()));
extern int c_extern_after;
int __attribute__((__common__)) c_spelled;
/* Not common symbols. */
int c_reset __attribute__((common));
int c_reset;
int plain;
int not_common __attribute__((nocommon));
int c_init __attribute__((common)) = 3;
static int c_static __attribute__((common));
int c_weak __attribute__((common, weak));
int c_section __attribute__((common, section(".data.cs")));
extern int c_declared __attribute__((common));
int use(void) {
  static int block_static __attribute__((common));
  int automatic __attribute__((common)) = 1;
  extern int c_block_extern __attribute__((common));
  return c_static + block_static + automatic + c_declared + c_block_extern;
}
