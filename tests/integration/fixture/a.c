extern int counter;
int add(int, int);
int main(void) { return add(counter, 2) == 42 ? 0 : 1; }
