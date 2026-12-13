/* expect: decl.array-alignment */
typedef struct { char c[3]; } U __attribute__((aligned(8)));
U arr[2];
