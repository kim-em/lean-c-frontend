/* expect: init.type */
struct A { int a; }; struct B { int b; };
void f(struct B b) { struct A a = b; }
