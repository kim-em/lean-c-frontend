/* expect: unsupported.flexible-init */
struct s { int n; int a[]; } v = { 1, { 2 } };
