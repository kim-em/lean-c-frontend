/* Preloaded into every program tests/aarch64/runguest.py runs (built with
   the cross compiler, given to the guest as LD_PRELOAD):
   - stdout is unbuffered, so what a program writes before it terminates
     abnormally is kept, as tests/interp/runprog.py keeps it natively
     (`stdbuf -o0`, whose library is the host's);
   - `[runguest: started]` on stderr shows that the program was loaded and
     started (a runner that fails to start it prints no such line);
   - a fatal signal (abort's SIGABRT, SIGSEGV, SIGBUS, SIGFPE, SIGILL,
     SIGTRAP) is reported on stderr as `[runguest: signal N]` and the
     program exits at once, without the core dump the default action would
     make the emulator write (and the host's core-dump pipe receive).
   Only GCC builds it: it is not frontend input, since the frontend does not
   support `constructor` (docs/AST.md), and tests/elab/run.sh's locals check
   excludes it. */
#include <signal.h>
#include <stdio.h>
#include <unistd.h>

static void on_fatal(int sig) {
  char msg[] = "\n[runguest: signal NN]\n";
  msg[19] = (char)('0' + sig / 10);
  msg[20] = (char)('0' + sig % 10);
  (void)!write(2, msg, sizeof msg - 1);
  _exit(128 + sig);
}

__attribute__((constructor)) static void runguest_init(void) {
  static const char started[] = "[runguest: started]\n";
  static const int sigs[] = { SIGABRT, SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGTRAP };
  setvbuf(stdout, NULL, _IONBF, 0);
  (void)!write(2, started, sizeof started - 1);
  for (unsigned i = 0; i < sizeof sigs / sizeof sigs[0]; i++) signal(sigs[i], on_fatal);
}
