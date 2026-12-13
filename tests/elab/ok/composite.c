/* Composite types of compatible redeclarations (C11 6.2.7). */
int f();
int f(int, char *);
int (*fp)[];
int (*fp)[5];
extern int arr[];
extern int arr[10];
int g(int a[]);
int g(int *a);
typedef int T;
typedef int T;
enum E { A, B };
enum E e1;
unsigned int e1;
