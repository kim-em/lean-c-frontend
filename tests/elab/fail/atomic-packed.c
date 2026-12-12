/* expect: unsupported.atomic-packed */
struct __attribute__((packed)) S { char c; _Atomic int x; };
