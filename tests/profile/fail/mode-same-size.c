/* expect: profile.mode at 4:28 */
/* A mode that gives another type of the same size: long long with DI is
   long on x86-64 and AArch64. */
long long y __attribute__((__mode__(__DI__)));
