/* Read-only placement: const objects with static storage, but not those
   with a volatile part (GCC puts them in writable data). */
const int ci = 1;
const volatile int cvi = 2;
struct cv { const int a; const volatile int b; };
const struct cv scv = { 3, 4 };
struct cc { const int a; const int b; };
struct cc scc = { 5, 6 };
const volatile int cva[2] = { 7, 8 };
const int ca[2] = { 9, 10 };
/* Named sections: read-only or writable by the section's flags, whatever
   its name; relocations in a named section. (A const pointer that needs a
   relocation is left out: GCC 11 puts it in a read-only named section, GCC
   13 and later in a writable one.) */
const int csec __attribute__((section("custom"))) = 2;
int wsec __attribute__((section("custom_rw"))) = 3;
int zsec __attribute__((section("custom_zero")));
const char *psec __attribute__((section("custom_ptr"))) = "named";
/* Tentative definitions are placed like explicit zero initialisers. */
const int tentative_c;
const int tentative_arr[3];
const volatile int tentative_cv;
