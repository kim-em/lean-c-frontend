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
