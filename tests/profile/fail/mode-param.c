/* expect: profile.mode at 2:22 */
int g(__attribute__((mode(QI))) int p) { return p; }
