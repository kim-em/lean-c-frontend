/* Types every unit declares alike (compatible across units, C11 6.2.7):
   an enumeration with explicit and implicit values, a tagged structure
   with a typedef, an untagged one through a typedef, and a typedef of a
   function pointer type. */
enum color { RED = 1, GREEN, BLUE = 10, ALPHA };
typedef enum { SMALL = -1, LARGE = 1 << 20 } size_class;
typedef struct shape { enum color color; size_class size; short sides; } shape_t;
typedef struct { unsigned char r, g, b; } rgb;
typedef int (*metric)(const shape_t *);
shape_t make_shape(enum color c, int sides);
rgb to_rgb(enum color c);
metric metric_for(int k);
