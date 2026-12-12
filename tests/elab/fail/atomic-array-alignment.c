/* expect: unsupported.atomic-array-alignment */
struct s2 { char c[2]; };
_Atomic struct s2 a[3];
