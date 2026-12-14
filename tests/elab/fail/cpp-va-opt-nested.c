/* expect: cpp.va-opt -std=c23 */
#define f(...) __VA_OPT__(__VA_OPT__())
