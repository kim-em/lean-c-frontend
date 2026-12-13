/* A small program: sorting words, counting characters. */
#include <stdio.h>
#include <string.h>
static const char *words[] = { "pear", "apple", "fig", "banana", "cherry", "date" };
static void sort(const char **w, int n) {
  for (int i = 1; i < n; i++) {
    const char *key = w[i];
    int j = i - 1;
    while (j >= 0 && strcmp(w[j], key) > 0) { w[j + 1] = w[j]; j--; }
    w[j + 1] = key;
  }
}
int main(void) {
  int n = sizeof words / sizeof *words;
  sort(words, n);
  int counts[26] = { 0 };
  for (int i = 0; i < n; i++) {
    printf("%s%c", words[i], i + 1 < n ? ' ' : '\n');
    for (const char *p = words[i]; *p; p++) counts[*p - 'a']++;
  }
  int best = 0;
  for (int i = 1; i < 26; i++) if (counts[i] > counts[best]) best = i;
  printf("%c %d\n", 'a' + best, counts[best]);
  return counts[best];
}
