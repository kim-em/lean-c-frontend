/* Structures and unions passed and returned by value across units, of
   sizes the ABIs pass in registers and in memory. */
struct v2 { float x, y; };
struct v3 { double x, y, z; };
struct mixed { char tag; long long big; short s; };
union num { int i; float f; unsigned char bytes[4]; };
struct v2 v2_add(struct v2, struct v2);
struct v3 v3_scale(struct v3, double);
struct mixed mixed_next(struct mixed);
union num num_bits(float);
double v3_dot(const struct v3 *, const struct v3 *);
