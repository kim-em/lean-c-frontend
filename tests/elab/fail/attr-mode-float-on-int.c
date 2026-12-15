/* expect: attr.mode-type */
/* A floating mode on an integer type (GCC: "mode 'SF' applied to
   inappropriate type"). */
typedef int si_float __attribute__((mode(SF)));
