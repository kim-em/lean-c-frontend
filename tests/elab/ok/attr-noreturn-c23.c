/* lean-cfront: -std=c23 */
/* The standard noreturn spelt with underscores, and a GNU one after the
   name, which appertains to the function (#379). */
[[__noreturn__]] void nr_spelled(void);
[[___Noreturn__]] void nr_spelled2(void);
int nr_name [[gnu::noreturn]] (void);
int nr_name2 [[__gnu__::__noreturn__]] (void);
