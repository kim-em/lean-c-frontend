/* expect: unsupported.atomic-sync-args */
int x, y;
void f(void) { __sync_fetch_and_add(&x, 1, &y); }
