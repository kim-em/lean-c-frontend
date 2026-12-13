/* Symbol attributes: section, weak, alias, visibility, used, asm labels. */
#include <stdio.h>
int target_fn(int x) { return x * 3; }
int alias_fn(int) __attribute__((alias("target_fn")));
__attribute__((weak)) int weak_fn(void) { return 11; }
__attribute__((section(".data.mine"))) int in_section = 4;
__attribute__((visibility("hidden"))) int hidden_var = 5;
__attribute__((used)) static int kept = 6;
int renamed __asm__("renamed_symbol") = 8;
extern int also_renamed __asm__("renamed_symbol");
int fn_renamed(void) __asm__("fn_sym");
int fn_renamed(void) { return 13; }
int main(void) {
  printf("%d %d %d %d %d %d %d %d\n", alias_fn(2), weak_fn(), in_section, hidden_var, kept, renamed,
         also_renamed, fn_renamed());
  return alias_fn(4);
}
