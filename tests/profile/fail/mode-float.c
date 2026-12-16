/* expect: profile.mode at 3:25 */
/* A floating mode that changes the type: SF makes a double a float. */
double d __attribute__((mode(SF)));
