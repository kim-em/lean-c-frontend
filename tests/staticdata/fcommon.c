/* -fcommon (#419): compared with GCC's -fcommon, which this first line
   selects for both (crosscheck.py). Every external tentative definition is
   a common symbol, but for those GCC excludes. */
/* Common symbols. */
int plain;
const int const_one;
const int const_arr[3];
volatile int vol;
_Alignas(32) int alignas_one;
int aligned_one __attribute__((aligned(64)));
__attribute__((visibility("hidden"))) int hidden_one;
__attribute__((used)) int used_one;
int incomplete_arr[];
int completed_arr[];
int completed_arr[4];
struct later later_struct;
struct later { int a[5]; double d; };
extern int extern_first;
int extern_first;
int extern_after;
extern int extern_after;
int block_extern_first(void) { extern int from_block; return from_block; }
int from_block;
/* The last tentative definition decides: an ignored attribute counts as
   none, and extern declarations do not count. */
int nocommon_then_plain __attribute__((nocommon));
int nocommon_then_plain;
extern int extern_nocommon __attribute__((nocommon));
int extern_nocommon;
int plain_then_extern_nocommon;
extern int plain_then_extern_nocommon __attribute__((nocommon));
int ignored_nocommon __attribute__((common));
int ignored_nocommon __attribute__((nocommon));
int ignored_common __attribute__((nocommon));
int ignored_common __attribute__((common));
int attr_common __attribute__((common));
/* Not common symbols. */
int init_zero = 0;
int init_one = 1;
int tentative_then_init;
int tentative_then_init = 2;
int init_then_tentative = 3;
int init_then_tentative;
static int static_one;
int *use_static = &static_one;
int f_static(void) { static int block_static; return block_static++; }
__attribute__((weak)) int weak_one;
int weak_later;
extern int weak_later __attribute__((weak));
__attribute__((section(".data.fc"))) int section_one;
int section_later;
extern int section_later __attribute__((section(".data.fc2")));
__thread int tls_one;
int nocommon_one __attribute__((nocommon));
int plain_then_nocommon;
int plain_then_nocommon __attribute__((nocommon));
int same_list __attribute__((nocommon, common));
const int nocommon_const __attribute__((nocommon));
