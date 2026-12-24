typedef struct { int (*p)[]; } B;
int g(B *x) { return (*x->p)[2]; }
int h(B *x) { return x->p == 0; }
