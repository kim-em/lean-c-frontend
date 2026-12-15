/* expect: attr.mode-type */
/* A floating mode on a pointer type (GCC: "invalid pointer mode"). */
typedef int *p __attribute__((mode(DF)));
