#include <pthread.h>
#include <stdio.h>
extern _Thread_local int per_thread;
extern _Thread_local int calls;
int step(int);
static int results[2];
static void *worker(void *arg) {
  int k = *(int *)arg;
  for (int i = 0; i < 3; i++) step(k);
  results[k - 2] = per_thread * 10 + calls;
  return 0;
}
int main(void) {
  pthread_t t[2];
  int ks[2] = { 2, 3 };
  for (int i = 0; i < 2; i++) pthread_create(&t[i], 0, worker, &ks[i]);
  for (int i = 0; i < 2; i++) pthread_join(t[i], 0);
  printf("%d %d %d %d\n", results[0], results[1], per_thread, calls);
  return 0;
}
