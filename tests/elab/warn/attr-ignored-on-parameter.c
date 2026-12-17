/* expect: attr.ignored */
/* gcc: 'noinline' attribute ignored */
/* GCC ignores weak, alias, visibility, used, tls_model, noreturn,
   always_inline, noinline and gnu_inline on a parameter, with a warning
   (#140; each is checked in tests/LeanCFrontendTests/Elab.lean). */
void f(int p __attribute__((noinline)));
