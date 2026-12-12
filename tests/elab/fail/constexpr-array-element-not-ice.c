/* expect: unsupported.vla -std=c23 */
constexpr int v[3] = { 1, 2, 3 };
int w[v[1]];
