/* expect: profile.mode plain=unsupported.attribute at 3:24 */
/* A mode the frontend does not support (x87 extended precision). */
float e __attribute__((mode(XF)));
