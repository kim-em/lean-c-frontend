/* dialects: gnu11 gnu17 gnu23 c23 */
/* Enumerations with values outside int (GNU extension; allowed in C23). */
enum w1 { W1A = 1, W1B = 0x100000000 };
enum w2 { W2A = -1, W2B = 0x80000000 };
enum w3 { W3A = 1, W3B = 0x80000000 };
enum w4 { W4A = 0x8000000000000000 };
enum w5 { W5A = 0xffffffffffffffff };
enum w6 { W6A = -0x7fffffffffffffff - 1, W6B = 0x7fffffffffffffff };
enum w7 { W7A = 4294967295u, W7B };
enum w8 { W8A = 5, W8B = sizeof(W8A), W8C = 0x100000000, W8D = sizeof(W8C), W8E = 7, W8F = sizeof(W8E) };
