/* Heap-allocated linked list and binary tree. */
#include <stdio.h>
#include <stdlib.h>
struct node { int v; struct node *next; };
struct tree { int key; struct tree *l, *r; };
static struct tree *insert(struct tree *t, int k) {
  if (!t) { t = malloc(sizeof *t); t->key = k; t->l = t->r = NULL; return t; }
  if (k < t->key) t->l = insert(t->l, k); else t->r = insert(t->r, k);
  return t;
}
static void walk(const struct tree *t) { if (!t) return; walk(t->l); printf("%d ", t->key); walk(t->r); }
static int height(const struct tree *t) { if (!t) return 0; int a = height(t->l), b = height(t->r); return 1 + (a > b ? a : b); }
static void destroy(struct tree *t) { if (!t) return; destroy(t->l); destroy(t->r); free(t); }
int main(void) {
  struct node *head = NULL;
  for (int i = 1; i <= 5; i++) { struct node *n = malloc(sizeof *n); n->v = i * i; n->next = head; head = n; }
  struct node *prev = NULL, *cur = head;
  while (cur) { struct node *nx = cur->next; cur->next = prev; prev = cur; cur = nx; }
  head = prev;
  for (struct node *n = head; n; n = n->next) printf("%d ", n->v);
  printf("\n");
  while (head) { struct node *n = head; head = head->next; free(n); }
  struct tree *t = NULL; int keys[] = { 50, 30, 70, 20, 40, 60, 80, 35 };
  for (unsigned i = 0; i < 8; i++) t = insert(t, keys[i]);
  walk(t); printf("\n%d\n", height(t));
  destroy(t);
  int *z = calloc(4, sizeof(int)); printf("%d %d\n", z[0], z[3]); free(z);
  free(NULL);
  return 0;
}
