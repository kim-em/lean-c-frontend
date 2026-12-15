/* expect: unsupported.complex */
/* A part of an atomic complex object, which GCC accesses as a plain object
   (as a member of an atomic structure, unsupported.atomic-member). */
_Atomic double _Complex z;
double f(void) { return __real__ z; }
