/* expect: profile.register-variable plain=unsupported.global-register */
/* A global explicit register variable (never supported). */
register long gr __asm__("r12");
long f(void) { return gr; }
