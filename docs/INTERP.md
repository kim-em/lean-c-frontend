# The interpreter

`LeanCFrontend.Interp` (`LeanCFrontend/Interp/`) is an executable
semantics for the elaborated AST of `docs/AST.md`. It is the reference
meaning of every node and a test oracle: a program's runs are compared with
GCC's, and its undefined behaviour is reported. This document states the
choices it makes. They are all deliberate; where it is stricter or more
permissive than ISO C, that is said here.

| module | contents |
|---|---|
| `Interp/Basic.lean` | values, abstract bytes, allocations, the state and monad, representations, choices, the access log |
| `Interp/Libc.lean` | the libc model |
| `Interp/Eval.lean` | expressions, lvalues, conversions, arithmetic, calls, statements, initialisers |
| `Interp/Run.lean` | program set-up, `main`, the exploration of orders, the report |
| `Interp/FlatInit.lean` | the bytes a flattened static initialiser denotes, and the proof that merging zero runs preserves them and the size |
| `Interp/ConstFold.lean` | the constant-folding property test |
| `Interp/ConstFoldOps.lean` | one lemma per operator of integer constant expressions, relating the specification (`Check.iceVal`) to the interpreter's checked operations and to the elaborator's folding |
| `Interp/ConstFoldProof.lean` | the constant-folding theorem (`constFold`): the interpreter (`evalRV_iceVal`) and the elaborator (`evalIntConstN_iceVal`) give every well-typed integer constant expression the value the specification gives |
| `Interp/Printf.lean` | printf's `%f`, `%e` and `%g` conversions of a floating value |
| `Float/CView.lean` | the operations on floating values (`FloatBits`), through `lean-hardware-float`'s C view (see *Floating point*) |
| `Float/Complex.lean` | complex multiplication and division as GCC's generated code computes them |
| `Float/Exact.lean` | exact rational values of floating constants, for GCC's folding of complex constants and for printf |

## Running it

```
lean-cfront --run [--fuel N] [--seed N] [--max-runs N] [--max-depth N] [options] FILE...
```

`--emit=run` is a synonym of `--run`. The usual preprocessing and dialect
options apply; the program is elaborated first, and elaboration errors are
reported as usual (exit status 1).

### Several translation units

With several files, each is elaborated (and checked) as its own
translation unit, and the units are linked into one program
(`LeanCFrontend.Link.link`) before it is run, as a static linker would combine
their objects:

- identifiers of internal linkage (and lifted objects of no linkage) and
  string literals of unit `N` (counting from 0) are renamed `NAME@N`, so
  that each unit's stay its own. A `static` function named `main` is not
  the program's entry point: the run starts at the external `main`;
- an external object or function is one entity: its declarations in other
  units refer to its definition. Objects and functions share one
  namespace: two strong definitions of one symbol (two objects, two
  functions, or one of each) are an error (`link.error`, exit status 1).
  So is a use (C11 6.9p5, `Program.usedExternals`) of a symbol that no
  unit defines and that the linked program's AST does not refer to,
  unless it is weak, declared in system-header context or a name of the C
  standard library (the C library's): `extern int
  missing; int x = 0 && &missing;` with no definition of `missing`
  (`Link.checkUses`; docs/AST.md, *Used external identifiers*). GCC links
  such a program; the frontend is stricter. The check runs with one file
  too.
  Otherwise the strong definition prevails, or the first weak one. A GNU
  alias denotes the definition of its own unit, even when that definition
  is weak and another unit's overrides it (it is kept, renamed
  `NAME@N`, for the alias). A tentative definition is an ordinary
  definition (GCC's `-fno-common`), unless it is a common symbol (GCC's
  `common` attribute, `GlobalVar.common`): the common symbols of one name
  are one object, the first of the largest size, with the largest
  alignment among them, unless a strong definition prevails over them; they
  prevail over weak definitions, as with the ELF linker. In one unit, a
  common symbol is a zero-initialised object like any tentative
  definition. An inline
  definition (`inlineOnly`) is dropped when another unit has an external
  definition, so calls use the external one (C11 6.7.4p7 allows either);
- a complete structure, union or enumeration of a later unit that is
  the same type as one of an earlier unit (the same tag, or both untagged,
  and the same members of the same types, a composite contained by value
  or reached through a pointer compared with its own members) is the same
  table entry, so effective types and calls through function types compare
  as within one unit. A complete structure or union that is compatible
  with another unit's (C11 6.2.7p1) though not the same type is an entry
  of its own that lists the other (`Composite.linkedCompatible`, decision
  95a): the two are compatible, so calls between the units are compared
  pairwise, as C requires. These are members of compatible types that
  differ (an array of unknown length and one of a constant length, a
  function type without and with a prototype, an enumerated type and its
  compatible integer type, a union's members in another order), a
  composite reached through such members, and a structure pointing to a
  tag that one unit leaves incomplete: a unit that leaves `struct H`
  incomplete has a `struct S { struct H *h; }` compatible with those of two
  units that complete `H` differently, which are not compatible with each
  other. An object of a pointer type derived from one of two such entries
  may be read through the corresponding pointer type derived from the
  other (C11 6.5p7): their effective-type tags differ, but the check
  compares the types of two pointer tags that differ, with the entries the
  linked program relates (`linkedKeyCompat`), so that the two that are
  not compatible with each other, and every other type, stay apart. Two
  enumerations whose enumerators are the same, in another order, are one
  entry. A
  forward declaration (`struct S;`, `enum E;`, C23 `enum E : T;`) is the
  definition of its tag, when one unit defines it or all define it alike.
  When other units define a structure or union tag differently, the
  forward declarations are an incomplete entry
  (`Composite.linkedForward`) that is compatible with each of those
  definitions, not with its own units' (C11 6.2.7p1: compatibility across
  units is not transitive): a call is compared with the definition it
  reaches pairwise, as C requires, so a unit that only declares `struct H`
  may call functions of two units that complete it differently, and a
  pointer type derived from that entry has the generic pointer effective
  type, which an object of a pointer type derived from either definition
  may be read through (C11 6.5p7). For an enum tag,
  the forward declaration is the definition that the declarations of a
  shared external object or function connect it to, whatever the order of
  the files. Types that are not compatible stay distinct: an access or
  call that relies on them (such as a call between two units whose
  definitions of the tag differ) is reported as undefined, as in one
  unit.

With `--time-phases`, each unit's elaboration and check, the link and the
run are timed. As with one file, `-o` may not name any of the inputs.

`--emit=json` with several files writes the linked program's JSON encoding
instead of running it (`--decode-json` reads it, and its checker checks it,
as any other), and `--emit=json-roundtrip` checks that encoding's round
trip; both take `--erase-enums` (#585). The linked program is checked
first (unless `--no-check`), as every program the JSON outputs write is
(PLAN.md, *Outputs*), and one that is not well typed though its units are
is refused (`link.incompatible`, exit status 1): its units declare one
object or function with incompatible types (C11 6.2.7p2), as common
symbols of one name and different types do, or call a function of another
unit through an incompatible type, which `--run` runs (and reports as
undefined, for the call). `tests/json/run.sh` round-trips the programs
below so.

`tests/emitc/run.sh` runs the multi-file programs of `tests/emitc/multi`
this way, on the original files and on their `--emit=c` outputs;
`tests/interp/run.sh` those of `tests/interp/multi`, which include
undefined ones (`expect-ub`), such as a call between two units that
complete a tag differently.

### The report

The report goes to standard output (or `-o FILE`), in this format:

```
run: K observations from R runs (complete|truncated|seed S)
floating: forced|free FILE:LINE:COL
observation 1: OUTCOME
stdout N
<exactly N bytes: what the program wrote to stdout>
observation 2: OUTCOME
...
```

After the N bytes there is always one newline. The observations are the
distinct pairs (outcome, stdout) found, in the order found. `complete` means
every evaluation order was explored; `truncated` that `--max-runs` stopped
the exploration first; `seed S` that one run was made with orders chosen
from seed S.

The `floating:` line says whether some run executed a floating operation
whose result C does not determine: `free` with the source location of the
first such operation found (in the order of the runs), `forced` when there
was none. See *Free floating results*.

OUTCOME is one of:

| outcome | meaning |
|---|---|
| `exit N` | normal termination with status N (0–255): `main` returned or `exit`, `_Exit` or `quick_exit` was called. The status is the value modulo 256, as the host sees it |
| `abort` | abnormal termination: `abort()` or `__builtin_trap()`. What the program wrote to stdout before is shown, but a real process may lose its buffered output |
| `ub REASON FILE:LINE:COL -- MESSAGE` | undefined behaviour was reached (see below). The stdout is what was written before it; it is not an observation of the program, since undefined behaviour permits anything |
| `unsupported WHAT FILE:LINE:COL -- MESSAGE` | the program did something the interpreter does not model |
| `out-of-fuel -- MESSAGE` | the step budget (`--fuel`, default 20000000 steps per run) or the call-depth limit (`--max-depth`, default 100000) ran out. This is neither a pass nor a failure of the program |

### Exit status

| status | when |
|---|---|
| N | exactly one observation, and it is `exit N` |
| 1 | the program does not elaborate (or a usage error) |
| 121 | more than one observation |
| 122 | one observation, `ub` |
| 123 | one observation, `unsupported` |
| 124 | one observation, `out-of-fuel` |
| 125 | one observation, `abort` |

A program can itself exit with these statuses; tools that need to tell them
apart read the report.

### UB reasons

`signed-overflow` (arithmetic, unary minus, `INT_MIN / -1` and
`INT_MIN % -1`), `division-by-zero`, `shift-count` (negative or not less
than the width), `shift-overflow` (left shift of a negative value, or a
result not representable in the signed type), `out-of-bounds`,
`pointer-arithmetic` (a result outside the object or one past it, or
arithmetic on a null pointer other than `+ 0`), `null-dereference`,
`use-after-free` (an access to freed memory, or a use of a pointer to it),
`dead-object` (an access to an automatic object or temporary after its
lifetime, or a use of a pointer to one: *Pointers to dead objects*),
`misaligned-access`, `indeterminate-read`, `unsequenced`,
`effective-type`, `incompatible-call`, `float-to-int-overflow`,
`unreachable`, `invalid-free`, `double-free`, `modify-const` (string
literals and `const` objects), `pointer-compare` (relational comparison of
pointers to different objects), `pointer-subtract`, `va-arg`,
`printf-format` (an argument of the wrong type, or too few),
`invalid-pointer` (an access through an address without provenance, or to a
function as an object, or a call through a pointer to an object),
`no-return-value` (use of the value of a non-void function that returned
without one, C11 6.9.1p12), `memcpy-overlap` (`memcpy`, `strcpy`),
`invalid-bool` (a `_Bool` object holding neither 0 nor 1, a trap
representation), `invalid-bits` (an object of GCC's integer type of a
bit-field width, `IntKind.bits`, whose bytes hold a value outside its
range, a trap representation), `builtin-zero` (`__builtin_clz`/`ctz` of 0),
`ctype-domain` (a `<ctype.h>` function called with a value that is neither
`EOF` nor representable as `unsigned char`, C11 7.4p1), `vla-size` (a
variable length array bound that is not positive, C11 6.7.6.2p5, or one
greater than `SIZE_MAX`, or a variable length array object larger than
`PTRDIFF_MAX` bytes), `static-array` (an argument for a parameter
declared `T a[static n]`, `OuterBound.static`, that is a null pointer or
points to fewer than `n` elements of `T` to the end of its object or
subarray, C11 6.7.6.3p7: checked on entry, once the entry has set a
variable `n` and the bounds of a variable length array `T`; an address
without provenance is not checked),
`fenv-access-off` (a floating-point operation
translated with `FENV_ACCESS` off executed in a rounding mode other than to
nearest, C11 7.6.1p2: *The floating-point environment*),
`computed-goto-target` and `computed-goto-function` (a GNU computed
`goto *e` to an address that is not that of a label, or to a label of
another function: *Labels as values*).

### Unsupported

`external-call NAME` (a function neither defined in the translation unit
nor in the libc model), `external-object` (an access to an object declared
but not defined, such as `environ`, or to the opaque `FILE` object of a
standard stream), `stream` (output to `stdin` or to a stream other than the
standard ones), `exit-unflushed` (`_Exit` or `quick_exit` with output
written to stdout since its last flush: *libc*), `printf-conversion`
(`%n`, `L`, the wide `%lc` and `%ls`, and other unmodelled conversions), `vla-large` (a variable length array object
larger than 2^28 bytes, the interpreter's limit), `alloca-large` (an
object of `__builtin_alloca` or its variants larger than the same limit),
`stmt-expr-jump` (`return`, `break`,
`continue` or `goto` out of a statement expression), `fenv-access`,
`fenv-flags` and `fenv-printf` (*The floating-point environment*),
`embedder-builtin` (a
call of a builtin the embedder declared, `Env.builtins`, whose meaning is
the embedder's), `asm` (an `asm`
statement is executed: the interpreter cannot run assembly; one that is
never reached does not matter; and a program with file-scope `asm`, which
may define symbols or run code before `main`, is not run at all), `main-signature`, `no-main`, and
`internal` (an interpreter error; please report it). Constructs the
elaborator rejects (`long double _Complex` values and `asm goto`) never
reach the interpreter.

## Memory model

- **Allocations.** Memory is a set of allocations, numbered in creation
  order and never reused: one per function, string literal, object with
  static storage duration, automatic object (each time its block is
  entered), `malloc`/`calloc` result, evaluation of `__builtin_alloca`
  (or its variants) and temporary. Each has a size, a
  kind, a liveness flag, a read-only flag and a numeric base address
  (increasing, aligned to at least 16, with a gap of at least 16 bytes
  between allocations, so one-past-the-end of one is never the start of
  another).
- **Values.** A complex value is the bit patterns of its two parts, and is
  stored as them, real part first, each in its real type's format.
  `__real__` and `__imag__` of
  a complex lvalue designate the part objects at offset 0 and `sizeof (R)`.
- **Bytes.** Each byte of an allocation is indeterminate, a literal value,
  byte *i* of the representation of a pointer (a *pointer fragment*,
  which keeps the pointer's provenance), a byte of which only some bits are
  determinate (left by a bit-field write), or an unspecified byte (one
  of the 6 after an x87 `long double`'s 10, *Floating point*). New automatic and allocated objects are
  indeterminate; `calloc` and static objects are initialised. Reaching
  the declaration of an automatic object without an initialiser (an
  `init` with no steps, `docs/AST.md`), also again by a backward `goto`,
  makes all its bytes indeterminate again, and the object counts as never
  stored into (below), as on entry to its block (C11 6.7.9p10).
- **Pointers.** A pointer is null, an allocation plus a byte offset (with
  that allocation as provenance), or an integer address with no
  provenance. Pointer-to-integer conversion gives the base address plus
  the offset. Integer-to-pointer conversion gives the null pointer for 0;
  otherwise the pointer regains the provenance of the live allocation
  whose range (including one past its end) contains the address, and has
  none if there is no such allocation. Two pointers are equal when their
  addresses are.
- **Storing a pointer** writes its eight fragments. Reading eight bytes as
  a pointer gives the original pointer, with its provenance, when they are
  the fragments 0–7 of one pointer in order; otherwise the bytes are read
  as an integer address and converted as above. So a pointer survives
  `memcpy`, a byte-by-byte copy through `unsigned char` (or any character
  type), and struct and union copies. Reading pointer fragments as an
  integer gives the bytes of its address.
- **Accesses.** Every access checks, in order: null, provenance, that the
  allocation is a live object (not a function), bounds, alignment, the
  effective type, and for stores the read-only flag. The alignment is the
  lvalue's, for scalars and aggregates alike: its type's, reduced by the
  placement (`Member.align`) of every member on its path, through member
  access, initialisers and the subscripts of an array member, so a member
  of a packed structure (or with its own `packed` attribute) is accessed
  unaligned, as GCC does.
- **Subarrays.** The bounds are the allocation's, and also, for a pointer
  derived from an array that is a subobject, that array's (C11 6.5.6p8):
  a row of a multidimensional array (an array designated through a
  pointer, such as `a[0]` of `int a[2][2]`), or an array member of a
  structure other than its last (code may use the last as a flexible
  array). Its decay gives a pointer carrying the row's byte range, and
  arithmetic and accesses through it must stay within it: `a[0][2]` and
  `(&a[0][0])[2]` are reported. Converting the pointer to a pointer to a
  character type or `void` removes the limit (it may reach every byte of
  the object), unless it already pointed to a character type or was a
  `void *`: the row of a character array keeps its limit through a
  qualification conversion (`char *` to `const char *`, as when it is
  passed to `strlen`), and the string functions read and write within it.
  Converting the pointer to an integer and back also removes the limit.
- **Objects and lifetimes.** A block's objects are created on every entry
  to it (including by a jump into it) and die on every exit. Parameters
  live for the call. A block-scope compound literal is an object of its
  enclosing block, re-initialised each time the literal is evaluated. A
  structure or union rvalue whose member is accessed (`f().x`) is held in
  a temporary that dies at the end of the full expression. A dead
  allocation keeps its identity, so any later access, pointer arithmetic
  or `free` through a pointer to it is reported, as is any use of a
  pointer to it (*Pointers to dead objects*, below).
- **Variably modified types** (docs/AST.md). A `vlaBound` statement
  evaluates its size expression once, checks that it is positive and at
  most `SIZE_MAX` (`vla-size` otherwise), and stores it in its hidden
  `size_t` bound, an ordinary object of its block. The size of a variable
  length array type is computed when needed from the current values of its
  bounds (subarray limits, accesses, copies): a later change to a variable
  the size expression read does not change it. A `vlaAlloc` statement
  creates the array's object each time it is reached, with the size it
  evaluates (which must equal the exact size: a `size_t` computation that
  wrapped is `vla-size`) and the effective types of its innermost element
  type; `vlaFree`, at the end of the block, and `vlaExit`, around a jump
  out of its scope (after a `return`'s value is computed), end its
  lifetime, as does the end of the call. Rows of a variable length array
  reached through a pointer (`p[i]` of `int (*p)[n]`) are subarrays as for
  fixed lengths. Arrays whose lengths are not both constants are
  compatible (6.7.6.2p6); that their sizes agree at run time is not
  checked.
- **`__builtin_alloca`** (`Builtin.alloca`, docs/AST.md, *Builtins*;
  #365) and its variants create, on each evaluation, an object of the
  size of their operand, with indeterminate bytes and no declared type
  (its effective type is that of the last store, as for `malloc`),
  aligned to 16 bytes or more (the alignment of
  `__builtin_alloca_with_align`, when it is more). Like a call, the
  evaluation of the operand is sequenced before the allocation (its
  accesses are settled, *Sequencing*). The function's
  activation keeps a list of them (`Frame.allocas`), and they die when it
  returns, with its automatic objects: not at the end of a block,
  statement expression or variable length array scope. So one in a loop
  allocates a new object on each iteration, all of them live until the
  return. A size of 0 gives a non-null pointer to an object of no bytes
  (any access through it is out of bounds), distinct from every other
  pointer. `free` of the pointer is `invalid-free`, and a use after the
  return `dead-object`. The maximum of
  `__builtin_alloca_with_align_and_max` is not checked (GCC does not
  check it). An object larger than 2^28 bytes is `alloca-large`
  (*Unsupported*). The interpreter supports neither `setjmp` nor
  `longjmp`, so a function ends only by returning.
- **Read-only objects.** String literals, `const` objects with static
  storage duration (`GlobalVar.readOnly`), and automatic objects of
  `const`-qualified type after their initialisation, are read-only.
  `const` members of a non-`const` aggregate are not tracked.
- **Globals** are laid out from their flattened initialisers
  (`GlobalInit.flat`): zero runs, integers, float bit patterns, and
  addresses resolved to the allocation of their symbol (an object, a
  string literal or a function) plus the offset. These are the bytes
  `Interp.denote` gives; `Interp/FlatInit.lean` proves that the
  elaborator's merging of zero runs (`Elab.pushZeros`) preserves them and
  the initialiser's size (PLAN.md, *Proofs: Initialiser coverage*). Tentative definitions are
  zero. Aliases share their target's allocation. Thread-local objects
  have one instance (the interpreter runs one thread).
- **Functions** have one allocation each, so function pointers are
  distinct, comparable and callable; a call through a pointer finds the
  function from the allocation.
- **Bit-fields** are read and written through the composite table's
  `BitFieldLayout`, touching only the bits of the field. The other bits of
  its bytes keep their values, so a neighbouring field that was
  indeterminate stays indeterminate. The value of an assignment to a
  bit-field is the value the field then holds.
- **Structures and unions** are copied as their bytes, padding and
  pointer fragments included (assignment, arguments, return values,
  `va_arg`). Reading a structure or union with indeterminate bytes is not
  undefined (C11 6.2.6.1p6).

### Which reads of indeterminate values are undefined

C makes some uses of indeterminate values undefined (C11 6.3.2.1p2,
6.2.6.1p5, J.2) and leaves others unspecified. The interpreter is uniform
and slightly stricter than C:

1. **Reading an object of non-character scalar type** (integer, enum,
   `_Bool`, floating or pointer type, and bit-fields) with any
   indeterminate byte is `ub indeterminate-read`. (On x86-64 these types
   have no trap representations, so ISO C would make most such reads
   unspecified rather than undefined, unless the object could have been
   declared `register`; the interpreter treats all of them as undefined, as
   sanitizers and most formal semantics do.)
2. **Reading an object of character type** is not undefined: the value
   is the byte itself, indeterminate or a pointer fragment, and storing it
   into a character object copies it exactly. This makes byte-wise copies
   (C11 6.2.6.1p4) work. The exception is C11 6.3.2.1p2: reading an
   indeterminate value from an automatic object (or a member of one) whose
   address is never taken, so that it could have been declared `register`,
   and into which nothing has been stored since its declaration was
   last reached (or its block entered), is
   `ub indeterminate-read`.
3. **Using an indeterminate character value** in any other way —
   arithmetic, comparison, a condition, conversion to a non-character
   type, as a `printf` argument — is `ub indeterminate-read`. ISO C makes
   this an unspecified value for `unsigned char`; the interpreter reports
   it rather than choosing one.
4. **Structures and unions** may be copied with indeterminate bytes.
5. **The libc functions** that read bytes (`memcmp`, `strlen`, `strcmp`,
   `strcpy`'s source, `printf`'s format and `%s` strings) report an
   indeterminate byte they read. `memcpy`, `memmove` and `memset` copy and
   overwrite bytes without looking at them.
6. A `_Bool` object holding a value other than 0 or 1 is a trap
   representation: reading it is `ub invalid-bool`. So is an object of a
   `bits` type (`docs/AST.md`, *Types*) whose bytes, read as its carrier
   type, hold a value outside its range (its padding bits do not extend the
   value, as GCC assumes they do): reading it is `ub invalid-bits`.
7. **The operand of `sizeof` of variably modified type** is evaluated
   (C11 6.5.3.4p2), so `sizeof *p` with `p` a pointer to a variable
   length array reads `p` (decision 55, #219; `docs/AST.md`, *Variably
   modified types*). In the idiom `int (*p)[n] = malloc(sizeof *p);`, `p`
   is read before its initialisation, which is `ub indeterminate-read`
   (`tests/interp/ub/vla_sizeof_uninit_pointer.c`); write `sizeof
   (int[n])` or `n * sizeof (int)` instead.

### Effective types (C11 6.5p6–7), basic form

Each byte has an effective-type tag: none, any, character, `_Bool`,
`short`, `int`, `long`, `long long`, `__int128`, `float`, `double`, or a
pointer type. Signedness and qualifiers are not part of the tag (6.5p7
allows the signed and unsigned versions and qualified versions), and an
enumeration has the tag of its compatible type. Each object pointer type
of the program has its own tag, identified by its pointee up to
qualifiers (at every level), array lengths and function parameter lists,
so an `int *` object read through a `float **` is reported; past 240
pointer types, the rest share a tag that agrees with every pointer tag.

- A declared object's tags come from its declared type, member by member,
  and never change. Union members and bit-field storage are tagged *any*;
  padding *none*. The elements a GNU static initialiser gives a flexible
  array member (`GlobalInit.flexCount`, #214) are tagged as the elements
  of an array of that many of the member's element type.
- An allocated object starts untagged. A store of non-character scalar
  type sets the tags of its bytes; a structure or union store sets them
  as for a declared object of its type (its members' tags); a character
  store or `memset` clears them; `memcpy`/`memmove` copy the source's tags.
- A scalar access through an lvalue of character type is always allowed.
  Any other scalar access (read, or store into a declared object) is
  `ub effective-type` unless every byte's tag is none, any, or that of the
  lvalue's type.
- An access through an lvalue of a may-alias type (GCC's `may_alias`,
  `Quals.mayAlias`, `docs/AST.md`, *May-alias types*; #480), or through
  a member of a structure or union defined `may_alias`
  (`Composite.mayAlias`), a part of one or an element of an array member
  (`p->a[0]`, `__real__ p->z`; not through a pointer stored elsewhere),
  is allowed as one of character type is; a store through one into
  allocated storage clears the tags of its bytes, as a character store
  does, and so does a store of a whole may-alias structure or union or
  through a part of a may-alias complex lvalue.

A complex object has the representation of an array of two elements of
its corresponding real type (6.2.5p13), but not its type: its bytes carry
the complex type's tag. A part may be accessed through the real type
(`__real__`, `__imag__`, or a `double *` into a `double _Complex`), but a
complex lvalue may not access objects of the real type (`*(double _Complex
*)a` for `double a[2]` is `effective-type`). In allocated storage, a
complex store, or a store to a part through `__real__` or `__imag__`,
tags the bytes of the complex object as complex, and a store through a
real lvalue to a part of a complex object keeps them complex.

Accesses through structure or union lvalues are not checked, and `long`
and `long long` are distinct (as ISO C says).

### Labels as values

The address of a label (GNU `&&L`, `ExprNode.labelAddr`, `docs/AST.md`,
*Labels as values*) is a pointer to an allocation of its own, of kind
`label`, of size 1 and read-only, which is no object: an access through
it is `ub invalid-pointer`. A label has one allocation, a constant
address in the code: `&&L` in any activation of the function, and `&&L`
in a static initialiser (`DataItem.labelAddr`), give the same pointer,
made when the program starts and never dead. Labels on the same
statement (`A: B: s`) share one allocation. That is the interpreter's
choice, not a guarantee of GNU C's: GCC's extension does not promise
that two such labels have one address, and in practice it varies with
the compiler version and flags (with the suite's `-O0 -std=gnu17`,
GCC 11 and 14 gave the old fixture one address and GCC 15 two, and
`-fcf-protection=branch` gives two on all of them), so the tests compare against GCC only the jumps through
them (`tests/interp/progs/label_stacked.c`), and a unit test keeps the
choice (`LeanCFrontendTests/Bodies.lean`, `labelTests`). `&&L` has no side effect, so it adds no schedules to the
exploration of an unsequenced expression. It is valid in every activation of
the function, as GCC documents for threaded-code interpreters that store
label addresses (in a table filled by a first call, say) and dispatch
through them later.

`goto *e` (`Stmt.computedGoto`) jumps to the label `L` when the value of
`e` is the address of `L` (offset 0) and `L` is a label of the current
function, whichever activation took the address; the jump is a `goto L`
in the current activation. Otherwise it is undefined: `ub
computed-goto-target` for a null pointer, an integer address, an address
in an object or function, or an offset from a label's address, and `ub
computed-goto-function` for a label of another function (GCC: "You may
not use this mechanism to jump to code in a different function"). The frontend refuses a computed `goto` in a function with a variably
modified declaration, so no computed `goto` leaves or enters the scope of
one.

## Undefined behaviour in operations

- Signed arithmetic is checked exactly; unsigned arithmetic wraps.
- Conversions to a signed integer type wrap modulo 2^N
  (implementation-defined; GCC's choice). Right shifts of negative values
  are arithmetic (GCC). Plain `char` is signed.
- Floating-to-integer conversion is undefined when the truncated value is
  not representable, and for infinities and NaNs (6.3.1.4p1).
- A call is `ub incompatible-call` when the function's type is not
  compatible with the type it is called through (6.5.2.2p9, with the
  compatibility of 6.7.6.3p15: when only one of two function types has a
  prototype, it must have no ellipsis and parameter types unchanged by the
  default argument promotions). For a definition without a prototype (an
  identifier list, or `()`), a call through a prototype must have its
  number of parameters and parameter types compatible with the
  definition's promoted ones; a call without a prototype must pass as
  many arguments as it has parameters, each with a promoted type
  compatible with its parameter's, except as 6.5.2.2p6 allows: a signed
  integer type and the corresponding unsigned type when the value fits
  both, and two pointers to (qualified or unqualified) character types or
  `void`, so `count("hello")` may call `int count(s) const char *s;
  {...}`. A function defined with a prototype and called without one must
  not be variadic, and each promoted argument type must be compatible with
  its parameter's, without those exceptions. For a K&R definition the
  parameters' promoted types are used; on entry each argument is converted
  to the declared type as if by assignment.
- A call of a non-void function that reaches its closing `}` has a
  missing value (`Value.missing`), and using it is `ub no-return-value`
  (6.9.1p12): as an operand of an operator (arithmetic, comparison, unary,
  including unary plus, which is its integer promotion; shift; member
  access of a structure result), a condition, an argument (also a
  variadic one the callee never reads), the value stored by an assignment
  or initialisation, the desired value of a compare-exchange (whether or
  not it is stored), a conversion, or the operand of a `return` (the
  function returning it uses it, even if its own caller discards the
  result). It is not used in a discarded expression statement, a cast to
  `void`, the left operand of a comma, the first and third clauses of a
  `for`, or as an arm of a conditional whose result is itself discarded or
  cast to `void`: the implicit conversion of an arm to the result's type
  (an integer promotion, a usual arithmetic conversion or a pointer
  conversion, not a cast) carries the missing value to the result
  (`Interp.carriesMissing`, `Interp.Fuel.condConv`). Reaching the `}` of
  `main` returns 0 (5.1.2.2.3; the elaborator appends `return 0;` to a
  `main` returning `int`).
- `va_arg` is undefined with no argument left or with a type incompatible
  with the argument's (7.16.1.1p2): compatible types, a signed and the
  corresponding unsigned type with a value representable in both, and a
  pointer to `void` with a pointer to a character type are accepted, and,
  as C23 adds, pointers to qualified or unqualified versions of compatible
  types. A `va_list` is a handle written into the `va_list` object by
  `va_start` and `va_copy`; it dies at `va_end` and when its function
  returns.
- Not detected: overlapping structure assignment, `restrict` violations,
  misaligned pointer conversions, and modification of a `const`
  subobject of a non-`const` object.

### Pointers to dead objects

When an object's lifetime ends, the value of every pointer to it becomes
indeterminate (C17 6.2.4p2), and so does that of a pointer to memory that
`free` deallocates (7.22.3p1); using such a value is undefined (J.2). The
interpreter reports it as `dead-object`, or `use-after-free` for freed
memory (`checkLivePtr`), at:

- every lvalue conversion of an object of pointer type that holds one
  (`readLV`, atomic loads included): `{ int x; p = &x; } if (p)` is
  reported at the read of `p`, whatever the read is for, a copy `q = p`
  included. One read is let through: that of the argument of the libc
  model's `free` when it is a pointer object, atomic or not (`free(p)`,
  `free((void *) p)`), holding a pointer to freed memory, so that `free`
  reports the more helpful `double-free` (`freeArg?`; the call costs the
  steps of any other); `if (p) free(p)` after a `free(p)` is still
  `use-after-free`, at the read in the test;
- every use of such a value, however it was obtained (the result of a
  call that returned the address of one of its own objects, a statement
  expression's, a pointer into a temporary after its full expression):
  as a condition (`if`, `while`, `for`, `do`) or an operand of `!`, `&&`,
  `||` and `?:`, and its conversion to `_Bool` (`truthy`); its
  conversion to an integer or to another pointer type (`convert`); an
  equality or relational comparison (`compare`); pointer arithmetic and
  subtraction (`ptrAddBytes`, `ptrDiff`), the address arithmetic of an
  atomic fetch-and-add included; designating an object through it
  (`*p`, `p->m`, `&p->m`, `p->a` of an array member: `evalLV`), but not
  `&*p`, which evaluates neither operator (C11 6.5.3.2p3); a call
  through it (`callPtr`) and `goto *` to it; passing it as an argument,
  variadic or not, in a transparent union (`toTransparent`), forwarded
  by `__builtin_va_arg_pack()`, or to `__builtin_memcpy`, with a count
  of zero too; returning it (the `return` statement, before the
  temporaries of its full expression end, as a condition's truth value
  is taken before they do); and storing it, by assignment or
  initialisation (`writeLV`), or as the desired value of a
  compare-exchange, which uses it whether or not it is stored. A value
  of an initialiser list is checked when it is computed, at its step,
  just before its store (*Unspecified orders*): `{ p, release() }`
  stores `p` before the later initialiser's call frees what it points
  to, which is defined.

A value that is not used is not reported: the result of `f()` discarded,
cast to `void` or the left operand of a comma, and the arm of a
conditional whose result is discarded, which passes through the arm's
implicit conversion as a missing value does (`condConv`). Copies of the
representation stay defined: a structure or union holding such a pointer
can be copied whole (its value is never a trap representation, 6.2.6.1p6),
and its bytes can be copied as characters or by `memcpy`; reading them
back as a pointer is then an lvalue conversion as above. A null pointer, an
address without provenance, and a pointer to a live object or one past
its end are not affected. The libc model has neither `realloc` nor
`setjmp`/`longjmp`.

A call can free memory, so a pointer's liveness depends on where its use
falls among the calls of sibling operands (*Unspecified orders*): in
`(p != 0) + release()`, where `release` frees what `p` points to, the
comparison may come before the call (defined, exit 1) or after it
(undefined), and the exploration finds both. A node that uses a pointer
value (a comparison, arithmetic, `!` or a conversion of a pointer,
`ptrEvent`) gives the same value before a call as after it unless the call
frees memory one of its pointers points to: it is evaluated before the
first call it is ready for, and the choice whether it came after a call
instead (then undefined) is made only once a call has freed such memory
(`evalInterleaved`), so that the exploration has no more runs where no
call frees anything it uses. (One that makes a pointer of an integer,
whose provenance depends on what is alive, is placed by a choice before
each call, as a floating-point environment event is.) The trivial
operands it waits for (a constant, a read of an automatic object no call
can reach) are evaluated early for it, their values being the same in any
order, so that the null pointer of `p != 0` does not hold the comparison
back past the call. Across tests/interp/progs and tests/emitc/progs the
exploration makes the same number of runs as without these choices.

lean-verified-c-compiler's semantics (at `dffe33d9b`) agrees on a
condition and the operands of `!`, `&&`, `||` and `?:` (`truth`:
`Step.condUB`), the conversion to an integer (`Conv.ptrToInt`), the
equality and relational comparisons (`Mem.PtrEq`, `Mem.SameObj`), pointer
arithmetic (`Mem.PtrAdd`) and an argument passed to the environment
(`ToAbi`). It defines the read, store, return and passing to a function
of the program of such a pointer and its conversion to another pointer
type, where the interpreter is stricter (C17 6.2.4p2 makes the value
itself indeterminate, so every use is undefined).

## Sequencing

The sequencing rules of `docs/AST.md` are applied as follows.

- **Unsequenced conflicts.** Every memory access of the current full
  expression is logged (allocation, bit range, read or write, and what it
  stands for: *The same scalar object*, below). For each
  node with unsequenced operands (`arith`, `cmp`, `ptrAdd`, `ptrDiff`,
  `assign`, the compound assignments, and a call's designator and
  arguments), after evaluating the operands the interpreter checks that no
  two of them access the same scalar object with at least one write;
  otherwise `ub unsequenced` (C11 6.5p2).
- **Stores.** The store of an assignment, compound assignment, `++` or
  `--` is checked against the *writes* of its operands that are not
  sequenced before the operand's value: a write followed by a sequence
  point inside the operand (after the first operand of `&&`, `||`, `?:`
  and `,`, and before a call) is sequenced before the store. So
  `i = i++ + 1` and `x += x++` are undefined, and `p = p++ ? 1 : 2` is
  not. For a compound assignment and `++`/`--`, the read of the left
  operand belongs to that operand.
- **Calls and statement expressions.** The evaluations inside a called
  function (or a GNU statement expression) are indeterminately sequenced
  with the caller's, never unsequenced: they are not logged in the
  caller's log.
- Each full expression (expression statement, controlling expression,
  `return` value, initialisation) starts a new log.

### The same scalar object

C17 6.5p2 makes unsequenced accesses undefined only when they are to the
same scalar object, one of them a side effect. Overlapping bytes are not
enough: the members of a union are distinct objects that overlap
(6.2.5p20, 6.7.2.1p6). The interpreter is the oracle of
lean-verified-c-compiler's differential tests, so it decides "the same
scalar object" by that compiler's rule (`Touch.Same` in
`VerifiedCCSpec/C/Expr.lean`), pinned at the compiler's commit
`ddef91282` (decision 61, issue #156): the byte rule of its
[PR #192](https://github.com/kim-em/lean-verified-c-compiler/pull/192)
(`Touch.repr`), the complex clauses of its
[PR #167](https://github.com/kim-em/lean-verified-c-compiler/pull/167)
(`TouchKind`) and the bit-level bit-field footprints of its
[PR #217](https://github.com/kim-em/lean-verified-c-compiler/pull/217).
The definitions that classify lvalues are ported close to line for line
(`Interp/Touch.lean`), and the rest is re-expressed there
(`AccessForm.same`). `tests/interp/touch_rule.py COMPILER_CHECKOUT [REV]`
checks that the port matches the compiler at the pinned commit and that
none of the definitions involved has changed since.

Each access stands for touches of the compiler's semantics:

- A scalar read or store through an lvalue is one touch of its bytes,
  marked *representation* when the lvalue may access the representation
  of another object (`lvRepr`, from its syntax): not a variable, a
  compound literal, a member access (`.`, `->`) unless its structure or
  union is reached through a converted pointer (`((union u *)&x)->c`,
  `memberBaseCast`), an element of an array one of these designates
  (`u.b[1]`, `*u.b`, `*(&u.b[0] + 1)`), `*&e`, or such a pointer through
  conditionals, comma expressions, assignments, `+ 0` and
  qualifier-only conversions; everything else, a dereferenced pointer in
  particular (`*(unsigned char *)&x`, `*q`), is a representation access.
  The touch's *kind* is *whole* for an access of complex type, *part* for
  `__real__` or `__imag__` (`isPartLv`), or for a floating access whose
  bytes have the effective type of a complex object of that floating type
  (*Stricter than the compiler*), and *plain* otherwise.
- A bit-field access is one touch of the field's bits, apart from the
  bytes, not a representation access.
- A whole read or store of a structure or union (and the byte copies, read
  and write, of an atomic object by the generic atomic builtins) touches
  each of its bytes and each of its bits as a representation
  (`aggTouches`, `aggBits`, `aggBitWrites`). The zero and string steps of
  an initialisation touch each byte and bit (`byteWrites`, with bits:
  *Stricter than the compiler*), or each whole complex object of a complex
  subobject or array of them (`zeroWrites`, logged as one entry for the
  whole array, `AccessForm.wholeArray`, so that checking stays linear); a
  store step is a plain, non-representation touch of its subobject. Accesses made by libc functions are inside the
  call, never in the caller's log; other accesses through a pointer are
  representation touches.

Two touches of one allocation are to the same scalar object when they
cover the same bytes with the same size (and both or neither are whole
complex objects), when one is a one-byte representation touch inside the
other, or when one is a whole complex object and the other a part at one
of its halves; two bit-field touches when they cover the same bits; and
a structure's or union's byte and bit touches meet any access they
overlap. So, with `union u { unsigned i; unsigned char b[4]; char c; } g;`:

- defined: `((g.i = 2) != 0) + g.c`, `+ g.b[1]`, `(g.c = 1) + g.i`,
  `g.i = (g.c = 1)`, an `int` member with an overlapping `short` one,
  a bit-field with an overlapping scalar member, and (a model choice of
  the compiler's) a bit-field store with a character read of its byte
  through a pointer;
- undefined: `((g.i = 2) != 0) + *((unsigned char *)&g.i + 1)`,
  `(g.c = 1) + g.c`, members of the same size at the same offset
  (`union { int i; unsigned v; }`), bit-fields of a union with the same
  first bit and width, a whole-structure store with a read of one of its
  members (`f(x = y, x.a)`), and `z + (__real__ z = 3.0)`.

#### Stricter than the compiler

The interpreter is an oracle: where the compiler's semantics at
`ddef91282` misses an undefined behaviour of C17, the interpreter reports
it, so it is stricter there (reported to lean-verified-c-compiler):

- **Zeroing a structure that holds bit-fields.** The compiler's
  `litZeroAgg` (and `litZero`, `litString`) record their writes as byte
  touches only (`byteWrites`), which never meet a bit-field's touch, so on
  a second evaluation of a compound literal, zeroing an omitted member
  that holds a bit-field is not in conflict with an unsequenced read of
  that bit-field through a pointer to the first instance. The
  interpreter's zero and string steps touch the bits too
  (`tests/interp/ub/unseq_literal_zero_bitfield.c`).
- **A part of a complex object through a stored pointer.** The compiler
  tells a part from its lvalue's syntax (`isPartLv`), so with
  `double *p = &__real__ z;`, `z + (*p = 3.0)` is a plain `double` touch
  against a whole one, not a conflict. The interpreter also takes a
  floating access as one to a part when the bytes it accesses have the
  effective type of a complex object of that type (a declared complex
  object, or allocated storage a complex store typed); a union's members
  have none, so its distinct members stay distinct
  (`tests/interp/ub/unseq_complex_part_ptr.c`).

`tests/interp/touch_rule.py` lists both (`DEVIATIONS`).

Known imprecisions, shared with the compiler's semantics (its
docs/C-SEMANTICS.md, *Known imprecisions*):

- A pointer to a declared byte member is a representation access:
  `unsigned char *q = g.b; ((g.i = 2) != 0) + *q` is undefined here,
  although C17 defines it, since a pointer value does not record which
  member it was formed from.
- A member reached through a pointer loaded from an object (`p->c`) is a
  member access, whatever `p` points to.
- Accesses of the same size at the same offset are one object whatever
  lvalues they come from, and the classification is syntactic, so some
  spellings that designate a declared member are representation accesses
  (`*(k ? &g.c : q)`, `*(&g.c + (1 - 1))`).

### Unspecified orders

Where the AST leaves an order open — the operands of the unsequenced
operators above, and a call's designator and arguments — the order is a
*choice*. (The value expressions of one initialisation, which 6.7.9p23
leaves open too, are evaluated in the one order of the steps: below.)

- A call is indeterminately sequenced with every evaluation of a sibling
  operand, not with the operand as a whole: in `(i * 10 + i) + f()` the
  call may come between the two reads of `i`. The operands of an
  unsequenced node are therefore flattened through the nodes that only
  combine values (arithmetic, comparisons, pointer arithmetic, unary
  operators and value conversions), and the order chosen is that of the
  *leaves*. (Inside a leaf, such as a call's arguments, the evaluations
  stay together.) A `vlaBoundExpr` whose `rest` is a `vlaSizeof` (the
  bound of `sizeof (int[e])`) is flattened through its size `e`: its store
  and `rest`, which reads only hidden bounds, run once `e`'s value is
  combined, so in `sizeof (int[f() + g()]) + h()` the call of `h` may come
  between those of `f` and `g`. Any other `vlaBoundExpr` (a cast's, a
  compound literal's, a `va_arg`'s, or the outer bound of a type name
  with several) is a leaf, which runs its size, store and `rest` together:
  the orders explored are permitted ones, but not all of them.
- A compound assignment or `++`/`--` is one evaluation with respect to a
  call (6.5.16.2p3, 6.5.2.4p2). For `vmPtrCompoundAssign`, the left
  operand's object, the index and the size are evaluated in a chosen
  order, then the object is read and stored, so a call in the index comes
  before both (`p += step(&p)`).
- For unsequenced operands, a choice is made only where the order can
  matter: when, among the non-trivial leaves, one calls a function that
  is not *pure* (or `__builtin_trap`, which ends the run where a pure
  function's undefined behaviour may end it first), and it or another one
  has an *effect*; or when some leaf touches a member of a union or a
  bit-field (`touchesUnion`: a `.member` of a union or a `.bitField`
  node, outside called functions and statement expressions) and a
  non-trivial one has an effect, a compound literal's initialisation
  counting as an effect (on its second evaluation a sibling can see it
  through a pointer to the first instance). Distinct objects that overlap can then
  be accessed unsequenced without undefined behaviour (*The same scalar
  object*), and the order shows: with `g.i` 0x100,
  `(g.c = 5) + (int)(g.i & 0xff)` gives 5 or 10, and both are reported
  (`tests/interp/progs/unseq_union_orders.c`). The non-trivial
  leaves are then permuted, with the leaves that touch a union member or
  a bit-field counted as non-trivial; other trivial ones keep their place.
  When only the union or bit-field condition holds, only the leaves that
  may observe another's effect are permuted: not one whose accesses are
  all to private automatic objects (by name or member) disjoint from
  those of every leaf with an effect (`privateFootprint`), so that such
  choices do not use up the runs (`tests/interp/progs/unseq_union_orders_budget.c`).
- The value expressions of one initialisation are indeterminately
  sequenced (C11 6.7.9p23), and their order is not a choice: the steps
  are performed in order, initialiser-list order (6.7.9p19), each
  evaluating its value and then storing it, after the steps before it
  (decision 56; docs/AST.md, *Initialisers*). That is one permitted
  order, GCC's at -O0 whenever the step order is layout order and the
  object is not volatile (docs/AST.md, *Initialisers*), and the
  only one the interpreter takes: `{i++, i++}` gives `{0, 1}` only. A
  value that names the object reads or writes it in place: `int a[2] =
  {1, a[0]}` reads the stored 1. A read of a GNU range temporary comes
  after the store that assigns it, as any later step does.

- A *trivial* operand has no effect and reads no memory that another
  evaluation could change: a constant, an address computed from constants
  and named objects, or a read of an automatic object whose address is
  never taken in its function (no called function can reach it). (Of
  pointer type too: a call may free what it points to, but the value read
  is the same, and its uses are placed among the calls: *Pointers to dead
  objects*.)
- A *pure* function is a defined function whose body (and every function
  it calls directly) touches only its own automatic objects and string
  literals and produces no output. Calls of pure functions can neither
  observe nor be observed by other evaluations.
- An operand has an *effect* when it may write memory, produce output or
  allocate: an assignment, `++`/`--`, `va_arg`, a statement expression, a
  call through a pointer, or a direct call of a function that is not
  *read-only* (a read-only function writes nothing that outlives it,
  produces no output and allocates nothing; `strlen`, `strcmp`, `memcmp`,
  `wcslen`, the `<ctype.h>` functions and glibc's ctype table functions
  are read-only).
- These sets are computed as greatest fixed points over the program's
  direct calls.
- For unsequenced operands, without a call of an impure function and
  without an access to a member of a union or a bit-field, every order
  gives the same result or every order is undefined (two conflicting
  accesses are reported whatever the order); without any effect, nothing
  an order could change is observable. Two gaps remain, where valid C
  allows results the interpreter does not report:
  - Accesses of different sizes, neither of one byte, through pointers
    into the storage of a union (`int *p = &g.i;`, then
    `(*(short *)p = 5) + *p`) are distinct objects for the rule, but no
    union member is written in the expression, so their order is not
    explored.
  - The interpreter makes each store at once, when its node is
    evaluated, so it has none of the orders that lean-verified-c-compiler's
    semantics allows with deferred stores and early reads (its PR #229):
    in `g.i = (g.b[1] = 1)` the store to `g.b[1]` comes first, and C17
    also allows it after the store to `g.i`; in `g.b[g.i++]` the read of
    `g.b[0]` comes after the increment's store.

Without `--seed`, the runs explore the tree of choices depth-first: each
run replays a prefix of choices and takes the first alternative after it,
recording how many alternatives each choice had; the next run increments
the last choice that has an untried alternative. The exploration is
`complete` when the tree is exhausted and `truncated` after `--max-runs`
runs (default 64). With `--seed S` there is one run, whose choices come
from a linear congruential generator seeded with S. Either way the result
is the set of observations found. A bounded run checks only the paths it
executed; it does not certify a program free of undefined behaviour.

## libc

The functions of PLAN.md, and the others the test corpus needs, written
from C11 7.4, 7.21–7.24, 7.22.3, 7.22.5 and 7.29.4.6.1, with glibc's
documented (or observable) choices where C leaves one:

- `printf`: flags `- + space # 0`, width and precision (including `*`),
  length modifiers `hh h l ll z j t`, conversions
  `d i u x X o c s p f F e E g G a A %`. Each argument is checked against its
  conversion (`ub printf-format`); an integer argument of the same size and
  either signedness is accepted, so `%ld` and `%lld` both take `long` and
  `long long`. `%p` prints `0x` and the address in hexadecimal, or
  `(nil)`; `%s` of a null pointer is undefined. Floating conversions are
  exact and correctly rounded (ties to even on exact ties), like glibc's.
  `%a` prints glibc's form: a normal number as `0x1.` and the 13
  hexadecimal digits of its fraction without trailing zeros, a subnormal
  one as `0x0.…p-1022`, zero as `0x0p+0`; with a precision the
  significand is rounded to nearest, ties to even, and the leading digit
  may become 2 (`%.0a` of 1.5 is `0x2p+0`); `0` pads after the `0x`.
  The length modifier `L` (a `long double` argument) is supported where
  `long double` is binary128 (`aarch64-linux`) or x87 extended
  (`x86_64-linux`), for `f F e E g G a A`: on binary128 `%La` has the 28
  hexadecimal digits of the fraction; on x87 extended it is glibc's form
  for that format, whose leading digit holds the top four bits of the
  64-bit significand, the explicit integer bit among them, and the 15
  digits after the point the other 60 (`%La` of 1 is `0x8p-3`, of 0.1
  `0xc.ccccccccccccccdp-7`; a subnormal number or a pseudo-denormal is
  printed with the exponent `p-16385` and its bits, zero as `0x0p+0`;
  with a precision the significand is rounded to nearest, ties to even,
  and a carry out of the leading digit gives `0x1` with the exponent
  raised by 4: `%.0La` of `LDBL_MAX` is `0x1p+16384`). An unsupported x87
  encoding prints as a NaN, as glibc prints it. `%Le`, `%Lf` and `%Lg`
  print a pseudo-denormal as glibc does, read without its integer bit (as
  the denormal of the same trailing bits), not by its value, except the one
  whose other bits are all zero, which is printed by its value (the least
  normal number, `3.3621e-4932` with `%Lg`). It is `unsupported
  printf-conversion` on `x86_64-linux-ldbl64`.
  The returned value is the number of bytes written.
- `fprintf`, `vprintf`, `vfprintf`, `fputs` (returns 1, as glibc does),
  `fputc`, `putc`, `fwrite` and `fflush` on `stdout`, `stderr` (written
  to but not observed) and `stdin` (`fflush` only). `stdin`, `stdout` and
  `stderr` are pointers to distinct opaque `FILE` objects. After
  `vprintf`/`vfprintf`, the `va_list` has consumed the arguments the
  format used, as with glibc (C11 makes its value indeterminate).
- `puts` (returns the number of bytes written), `putchar`.
- `printf`, `vprintf`, `puts` and `putchar` write to the stream the
  program's `stdout` points to when they are called (glibc's `stdout` is an
  object, which a program may assign `stderr` to, or another stream):
  `stderr` is not observed, and another stream is as for `fprintf`.
- `malloc`, `calloc` (never fail below 2^40 bytes; `malloc(0)` returns a
  unique pointer to zero bytes), `free` (`ub invalid-free` for a pointer
  that is not the start of a `malloc`ed block, `ub double-free`).
- `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`, `strcmp`, `strcpy`,
  and the other functions of the libc string and memory builtins
  (`__builtin_strncpy` and so on are calls of them; `docs/AST.md`,
  *Builtins*), from C11 7.24 and POSIX: `memchr` (which reads the bytes in
  order and stops at the first match), `mempcpy`, `bzero`, `bcopy`
  (overlap allowed), `bcmp`, `strnlen`, `strncmp`, `strcasecmp` and
  `strncasecmp` (the "C" locale's case), `strncpy` and `stpncpy` (which pad
  with null characters up to `n`), `stpcpy`, `strcat`, `strncat`,
  `strchr`, `strrchr`, `index`, `rindex` (the terminator is part of the
  string), `strstr`, `strpbrk`, `strspn`, `strcspn`, `strdup` and
  `strndup` (`malloc`ed copies). Copies between overlapping objects, other
  than `memmove` and `bcopy`, are `ub memcpy-overlap`. `memcmp`, `bcmp`,
  `strcmp` and `strncmp` return the difference of the first differing
  bytes (as `unsigned char`), and the case-insensitive ones that of the
  bytes in lower case; the comparisons read both strings in order and stop
  at the first difference, terminator or count, reading no further. A
  string is scanned with the checks of an ordinary load (so an external
  object is `unsupported external-object`, and a row of a character array
  is not left), and a byte whose value is zero, including a pointer
  fragment, ends it. A terminator that a bounded function reads (`strncat`
  and `strncpy` when the string is shorter than the count) counts for the
  overlap check. With a count of zero no byte is accessed, but each pointer
  argument must still be valid (C11 7.24.1p2): a null pointer, an address
  without provenance or a pointer to a dead object is reported.
  `printf`'s `%.Ns` reads at most N bytes; an array without a null
  character before them must have them (`ub out-of-bounds` otherwise).
- `<ctype.h>`: `isalnum`, `isalpha`, `isblank`, `iscntrl`, `isdigit`,
  `isgraph`, `islower`, `isprint`, `ispunct`, `isspace`, `isupper`,
  `isxdigit`, `toupper`, `tolower`, for the "C" locale; the `is` functions
  return the class's bit of glibc's table entry, as glibc's do. glibc's
  macros read the tables behind `__ctype_b_loc`, `__ctype_toupper_loc` and
  `__ctype_tolower_loc`, which the model provides as read-only objects
  indexed from -128 to 255 with glibc's contents (entries -128 to -2 have
  no class and map `c` to `c + 256`; entry -1 is `EOF`'s). A call of a
  function with an argument outside `EOF` and 0 to 255 is
  `ub ctype-domain`; through the macros, an index from -128 to -2 reads
  glibc's entry and is not detected.
- `qsort` and `bsearch` call the comparison function through its pointer
  (with the usual call checks), with pointers to the array elements.
  `qsort` is a binary insertion sort: elements that compare equal keep
  their order (one of the orders C allows; glibc's merge sort gives the
  same), but the number and order of the calls of the comparison function
  differ from glibc's.
- `wcslen` (`wchar_t` is a 4-byte `int`).
- The generic `libatomic` functions the elaborator calls for an atomic
  object that is not lock-free: `__atomic_load`, `__atomic_store`,
  `__atomic_exchange`, `__atomic_compare_exchange` (indivisible byte
  copies; the comparison is of the bytes, as by `memcmp`) and
  `__atomic_is_lock_free` (true when the target's lock-free sizes include
  the size and the address is a multiple of it; libatomic may also answer
  true for an object that fits in an aligned lock-free word).
- glibc's checking functions, which `__builtin___F_chk` and glibc's
  fortification wrappers call (*Fortification* below): `__memcpy_chk`,
  `__memmove_chk`, `__mempcpy_chk`, `__memset_chk`, `__strcpy_chk`,
  `__stpcpy_chk`, `__strncpy_chk`, `__stpncpy_chk`, `__strcat_chk`,
  `__strncat_chk`, `__printf_chk`, `__fprintf_chk`, `__vprintf_chk` and
  `__vfprintf_chk`. The `sprintf` family is not modelled.
- `abort` (outcome `abort`), `exit` (outcome `exit N`).
- `_Exit` and `quick_exit` (outcome `exit N`, the status modulo 256, as for
  `exit`). `atexit` and `at_quick_exit` are not modelled, so no handlers
  run and `quick_exit` is `_Exit`. Unlike `exit`, `_Exit` does not flush
  stdout (glibc's does not), and the interpreter writes stdout at once: a
  call with output written to stdout since the last `fflush(stdout)` or
  `fflush(NULL)` (or since the start of the run, if there was none) is
  `unsupported exit-unflushed`, since whether a real run shows that output
  depends on how stdout is buffered. `fflush(stderr)` and `fflush(stdin)`
  do not count. For `exit`, `_Exit` and `quick_exit` called without a
  prototype, an argument count other than one, or an argument whose
  promoted type is neither `int` nor an `unsigned int` that `int` can
  represent, is `ub incompatible-call` (C11 6.5.2.2p6).
- `main` is called with no arguments, or with `argc = 1` and
  `argv = { "a.out", NULL }`.

### Fortification

A checking function compares the size of the destination that its last
size argument (`destlen`) gives with what the base function would write,
and aborts the program (outcome `abort`, as glibc's `__chk_fail` does)
when it does not fit; otherwise it is the base function on the other
arguments. The comparisons are glibc's, checked as a black box:
`n > destlen` for `memcpy`, `memmove`, `mempcpy`, `memset`, `strncpy` and
`stpncpy`; `strlen(s) + 1 > destlen` for `strcpy` and `stpcpy`;
`strlen(d) + strlen(s) + 1 > destlen` for `strcat`, and
`strlen(d) + strnlen(s, n) + 1 > destlen` for `strncat`, whose scans stop
at `destlen` as glibc's do (a destination without a terminator within
`destlen` is a check failure, not a read past it). The `printf`
forms ignore their flag (glibc's flag restricts `%n`, which the model does
not support).

`__builtin_object_size` and `__builtin_dynamic_object_size` always give
the unknown answer, `(size_t)-1` for types 0 and 1 and 0 for types 2 and
3 (docs/AST.md, *Builtins*: any bound is correct, and GCC gives this
answer whenever it cannot tell), without evaluating the operand. So with
`-D_FORTIFY_SOURCE=N -D__OPTIMIZE__` no check of glibc's wrappers fails,
and an overflow that one would detect is the base function's undefined
behaviour (`ub out-of-bounds`) instead; with an explicit `destlen` the
checks do fail. `__builtin_va_arg_pack()` passes the variadic arguments
of the current call (with their promoted types), and
`__builtin_va_arg_pack_len()` is their number. The third operand of an
overflow predicate (`__builtin_add_overflow_p`) is not evaluated when it
has no side effect, and otherwise is evaluated for them (docs/AST.md,
*Builtins*).

## Atomics and threads

One thread runs, so an atomic operation (C11 7.17, and the GCC `__atomic`
and `__sync` builtins the elaborator turns into atomic nodes) is an
indivisible access of the object, and the memory orders and fences have
no observable effect. A load reads the object, a store writes it, an
exchange or read-modify-write reads and then writes it as one access (as
a compound assignment does, so an unsequenced conflicting access is
reported), and a compare-exchange compares the representations of the
object and the expected value. A weak compare-exchange never fails
spuriously, which is one of the behaviours it allows; the observations
that a spurious failure would add are not explored. An atomic object
holds a value of its non-atomic type, with that type's effective-type
tags; any padding after it (the size of `_Atomic(T)` may exceed `T`'s) is
untagged. Signed overflow in a compound assignment to an atomic object is
`ub signed-overflow`, as for a non-atomic one; the fetch builtins compute
in the unsigned type and wrap. A thread-local object (`_Thread_local`,
`__thread`) is the one thread's object, with static storage duration.

## Floating point

PLAN.md requires every floating-point operation to use `lean-hardware-float`'s
C view, and the interpreter does: a floating value is a `FloatBits`, a
binary32 (`float`) or binary64 (`double`) bit pattern as a `BitVec`, and
`LeanCFrontend/Float/CView.lean` maps each operation the interpreter needs to
the library: `+`, `-`, `*`, `/`, `sqrt` and `fma` to the C view of the
target (`X86Float.C` on x86-64, `AArch64Float.C` on AArch64, both C11
Annex F's default environment: round to nearest, ties to even, no traps),
conversions between the formats and from integers to its conversions,
comparisons, classification and the sign operations (`fabs`, `copysign`,
`-x`) to its bit-level operations, and the conversion to an integer type
to its truncation (`IEEEFloat.Ref.toInt?`, proved equal to its
specification `IEEEFloat.Spec.toInt?`). The results are correctly rounded,
with signed zeros, infinities and subnormals. The two targets differ only
in NaNs, as their hardware does: an invalid operation (`∞ - ∞`, `0 × ∞`,
`0/0`, `√-1`) produces the default quiet NaN, with an empty payload and
the sign set on x86-64 and clear on AArch64; an operation with NaN
operands returns the first one quietened on x86-64, and on AArch64 the
first signalling one quietened, else the first. A conversion between
`float` and `double` keeps a NaN's sign and leading payload bits on both.
The signs matter beyond NaNs: complex division's recovery reads them with
`copysign`.

A floating value records whether its sign is one C leaves open
(`Value.float`'s `signFree`, per part of a complex value): a NaN result
of an operation with a free result (*Free floating results*) has it; the
operations that keep a sign keep it (`-x`, `-z`, `conj`, a conversion
between floating types, `creal`, `cimag`, `__real__`, `__imag__`,
`__builtin_complex`), `copysign` gives its second operand's, and `fabs`
fixes the sign; a copy keeps it. So a number can have it too
(`copysign(1.0, 0.0 / 0.0)`), and passes it on (`copysign(NAN,
copysign(1.0, 0.0 / 0.0))`). Stored, such a value's sign byte is
unspecified (`MByte.unspec`, holding the sign computed), so a load,
`memcpy`, a union, an aggregate copy, a copy by characters or a bit-field
write that leaves the top bit of the byte keeps it, and a floating value
read with an unspecified sign byte has it, a NaN or not. Where a free
sign reaches a value that does not record it, it is lost
(`IState.signLost`): an unspecified byte read as a number (an integer of
more than one byte, a character's value, a bit-field, `memcmp`, an atomic
compare-exchange), a number whose sign is free used by another operation
(arithmetic, a comparison, a conversion to an integer type), and a static
initialiser whose folding is free (its bytes are literal). `printf` of a
NaN prints its sign bit, as glibc does (`nan` or `-nan`), but of one whose
sign is free, and of every NaN once a free sign is lost, it is a choice
between `nan` and `-nan` (decision 73b; `tests/interp/progs/nan_printf.c`,
`nan_sign_*.c`). A number's sign is printed as computed, free or not:
like every value computed from a free result, only the `floating:` line
reports it. An x87 `long double` object is 16 bytes: a store writes
the 10 of its pattern and 6 unspecified bytes (GCC's `fstpt` leaves them
as they were), which the interpreter chooses zero; copying them observes
nothing, but reading one's value (as an integer, a character's value or
part of a floating value) is a free result (*Free floating results*). A
load reads the first 10. A static object's are zero, as GCC emits them.

A NaN stored in memory is its bit pattern, and its bytes, payload and sign
included, read as those bits, as an integer, a character or a part of
another value (`<math.h>`'s `signbit` on a binary128 or x87 `long double`,
and `isnan` and `signbit` of its minimal variant, which test the bits:
docs/PREPROCESSING.md, *The frontend's headers*). (Static initialisers
are laid out from their constant bit patterns.) This is sound because
every NaN whose payload C leaves open comes from an operation that the
`floating:` line reports as free (*Free floating results*), and C (with
the ABI the frontend models) fixes the bits of every other NaN:

- **Fixed.** A NaN made from determinate bits (written as integers or
  characters, through a union, `memcpy` or a static initialiser), and
  copied: assignment, initialisation, a load (`volatile` too), an
  aggregate copy, a call's argument and its result, `va_arg`, and the
  atomic loads, stores and exchanges (copies, which keep the
  representation; GCC copies `float` and `double` in SSE or FP registers
  and the x87 format with `fldt` and `fstpt`, none of which changes a
  NaN, signalling ones included). The exact operations, IEEE 754-2019's
  quiet computational operations: `-x` and `-z` flip the sign bit,
  `fabs` clears it, `copysign` sets it from its second operand, `conj`
  negates the imaginary part, and a conversion to the operand's own
  format, `__builtin_complex`, `creal`, `cimag`, `__real__` and `__imag__`
  change nothing; a signalling NaN stays signalling. `__builtin_nan("")`,
  `__builtin_nanf("")` and `__builtin_nanl("")`, and so `<math.h>`'s
  `NAN`: GCC documents the string as the significand, so the empty one
  gives the positive quiet NaN with an empty payload (`0x7fc00000`,
  `0x7ff8000000000000`, x87 `0x7fffc000000000000000`, binary128
  `0x7fff8` followed by 27 zero digits); a non-empty string is refused
  (`unsupported.builtin`).
- **Free, and reported.** A NaN result of every other operation that
  computes a floating value: `+ - * /` of real and complex operands, the
  conversions between the floating and complex formats (also of a NaN
  with a fixed payload: C does not fix the converted payload), `sqrt`,
  the roundings to an integral value, the elementwise builtins, and
  complex products and quotients (each NaN part), and the same operations
  in a static initialiser, which the elaborator evaluates (*Free floating
  results*; in a function body it leaves them for the run, and a read of
  a `constexpr` object whose initialiser has one evaluates the
  initialiser). A NaN that holds an unspecified byte (an x87 value's
  padding, above) is reported where the byte is read. Any quiet NaN is permitted, and for a
  signalling NaN operand any result. The interpreter computes the
  target's at run time (the default NaN, or a quietened operand: above);
  a static initialiser is folded as GCC folds it, whatever the target
  (`Elab.fltArith`: an invalid `+` or `-` gives the positive quiet NaN, an
  invalid `*` or `/` the quiet NaN with the sign of the product of the
  operands' signs), so `static double d = 0.0 / 0.0;` is
  `0x7ff8000000000000` while `0.0 / 0.0` of two run-time zeros is
  `0xfff8000000000000` on x86-64. A byte
  read of it gives those bits; the run's `floating:` line names the first
  such operation, so a reader of the report knows that another permitted
  NaN could have other bytes. Its bytes and its payload are not explored;
  of its sign only `printf`'s is, as for every NaN once the sign is lost
  (*Floating point*: a static initialiser's bytes are literal).

Tests: `tests/interp/progs/nan_bytes.c` (the bytes of fixed NaNs of
every type against GCC; also run against `gcc -mlong-double-64` by
tests/ldbl64/run.sh and against the AArch64 cross compiler by
tests/aarch64/run.sh), `tests/interp/floating/nan_payload.c`,
`nan_payload_convert.c`, `constexpr_skipped.c` and `x87_padding.c` (the
bytes of free NaNs, and of an x87 value's padding, reported free),
`tests/emitc/progs/minimal_math_nan.c` (`isnan` and `signbit` of the
minimal `<math.h>` on NaNs, on the three `long double` formats) and
`tests/interp/exact-nan.sh` (the exact operations on signalling NaNs and an
x87 pseudo-NaN, forced).

On the target `x86_64-linux-ldbl64` (GCC's `-mlong-double-64`,
`docs/INTERFACE.md`, *Targets*) `long double` is binary64: its values are
binary64 bit patterns, and its arithmetic, conversions and comparisons are
those of `double` (the AST's kind `double`), while it stays a type of its
own. The `printf` length modifier `L` stays `unsupported
printf-conversion` there: glibc's `printf` reads an x87 value for it,
which a program built with `-mlong-double-64` does not pass.

On `aarch64-linux` `long double` is IEEE binary128: its values are binary128
bit patterns, and its arithmetic (the AST's kind `longDouble`), conversions
(those to and from the 128-bit integers correctly rounded) and comparisons
are `lean-hardware-float`'s generic IEEE operations, correctly rounded to
nearest, with the NaN rules GCC's run-time library follows there (black-box
tests, `tests/ldbl128`): of NaN operands, the first signalling one,
quietened, else the first quiet one; an invalid operation gives
`0x7fffffffffffffffffffffffffffffff` (`FloatBits.softFloat128Policy`). Every
NaN result of an operation that is not exact is free, as for `double`.

On `x86_64-linux` `long double` is the x87 80-bit extended format: its
values are 80-bit patterns, and its arithmetic (the AST's kind
`longDouble`), conversions and comparisons are `lean-hardware-float`'s x87
model (`LeanCFrontend/Float/X87.lean`): the x87 instructions GCC uses (`fadd`,
`fsub`, `fmul`, `fdiv`, `fsqrt`, `fucomi`, `fld`, `fstp`, `fild`) under
Linux's default control word (64-bit significand, round to nearest even),
the library's correctly rounded `fma`, and correctly rounded conversions
from and to the integer types, `__int128` included. An invalid operation
gives the negative quiet NaN `0xffffc000000000000000` (the "real
indefinite"); of NaN operands, the one with the larger significand,
quietened. A pseudo-denormal is read as its value (the normal number of
biased exponent 1 with its fraction); an unsupported encoding (an
unnormal, a pseudo-infinity or a pseudo-NaN), which only a program writing
the bytes itself makes, is an invalid operand: arithmetic on it gives the
indefinite, it compares unordered, it is classified as a NaN, and an
operation on it that is not exact counts as free (*Free floating results*:
C leaves the encoding outside its model). Every NaN result of an operation that is not
exact is free, as for `double`.

### The host's floating-point environment

In compiled code, `lean-hardware-float` can compute binary32 and binary64
arithmetic in the default environment (`+ - * /`, `sqrt`, `fma` and the
conversions from integers) on the host FPU, through Lean core's `Float` and
`Float32` (its "native path"), behind `@[csimp]` lemmas that prove the
host's results are the model's bits. Those proofs assume the host rounds to
nearest and keeps subnormal results and operands. That is the state in
which Linux starts a process, but the controls belong to the process and
to each of its threads, not to the frontend: an `LD_PRELOAD` constructor
calling `fesetround`, a library built with `-ffast-math` (which sets flush
to zero), or an embedding process with native code changes them, and the
results would then follow the host's mode while being reported as the
model's (#128). The controls cannot be read without `@[extern]`, and
testing them by computing would raise the caller's exception flags, or
trap where it has enabled inexact traps.

So the frontend never uses the native path: `@[csimp]` lemmas in
`LeanCFrontend/Float/Host.lean`, which `LeanCFrontend/Float/CView.lean`
imports, send every C-view operation it calls that has one (on both
targets) to `lean-hardware-float`'s integer implementation
(`X86Float.Fast`, `AArch64Float.Fast`), which reads no host state. They
are the library's own lemmas that each C-view operation is the integer
one, so nothing proved changes. This covers the interpreter and the
elaborator's constant folding alike; the x87 `long double`, binary128 and
`FENV_ACCESS` operations never used the host FPU. The cost: the programs
of the interpreter suite take the same time (the interpreter's own work
dominates), and a loop of 1.4 million `double` and `float` operations runs
7% slower than on the native path. `tests/interp/host-fenv.sh` runs a
program, and the unit suite `host floating-point environment` (known
answers of every such operation, `fma` included, on both targets), under
an `LD_PRELOAD` library that sets each other rounding mode, flush to zero
and (on x86-64) denormals-are-zero, and requires the default results.

### The floating-point environment

The interpreter models the dynamic rounding mode and the exception flags of
C11 7.6, for the operations in the scope of `#pragma STDC FENV_ACCESS ON`,
which carry the `fenvAccess` flag (`docs/AST.md`, *The floating-point
environment*). A run's state has the mode (initially to nearest), the set
of raised exceptions (invalid, divide-by-zero, overflow, underflow,
inexact; initially none) and the set of unknown ones.

- An operation with the flag on `float`, `double`, binary128 `long
  double` (`aarch64-linux`) or x87 extended `long double` (`x86_64-linux`) values (`+`, `-`, `*`, `/`, `sqrt` (of `double`
  only: `__builtin_sqrt`; the `sqrt` of the other formats, x87 included,
  is in the model, `LeanCFrontend/Float/Fenv.lean`, but no C operation reaches
  it), the
  conversions between them and from the integer types, `__int128`
  included, the comparisons, the compound assignments and increments, the
  atomic compound assignments, the conversion of a K&R `float` parameter,
  and complex addition and subtraction, and multiplication and division by
  a real value, which are those operations on the parts) rounds in the
  mode, through `lean-hardware-float`'s operations with a rounding mode
  (`X86Float.F32/F64.addWith` and the others, and `AArch64Float`'s, in the
  mode of an FPCR whose only non-zero field is the rounding mode; for
  binary128 and the integers outside the 64-bit range, which GCC converts
  in its run-time library, the reference operations `IEEEFloat.Ref` at the
  policy of `long double` arithmetic; for x87 extended, the x87
  instructions with the rounding control set to the mode,
  `X86Float.X87.Ext.arithWith` and the others, whose status flags but
  the denormal-operand one are the exceptions;
  `LeanCFrontend/Float/Fenv.lean`), and adds the exceptions IEEE 754 gives it
  (underflow as the target's hardware detects it) to the raised set (GCC's
  run-time library rounds in the dynamic mode and raises as the
  instructions do: black-box tests, `tests/ldbl128/progs/fenv.c`): the relational operators raise
  invalid for a NaN operand, `==` and `!=` only for a signalling one (F.9.3),
  a conversion between `float` and `double` raises invalid for a
  signalling NaN, even widening. A conversion with the flag to an integer
  type (other than `_Bool`, which is a comparison with zero) truncates as
  without it; whether it raises inexact for a value that is not integral
  C leaves unspecified (F.4), so that exception becomes unknown.
- A complex product or quotient with the flag (of two complex values, or
  a real value divided by a complex one), which GCC computes by a call of
  its run-time library, is computed by the algorithms of *Complex
  multiplication and division* on the operations of the mode, and raises
  the exceptions of those operations (black-box tests against GCC 13 and
  15 and the AArch64 cross compiler, tests/interp/progs/fenv_complex.c;
  in a directed mode, Smith's algorithm computes `b - a·r`, not `(-a)·r +
  b`). For operands that are not all finite, whose results the
  algorithms' recovery computes, every exception also becomes unknown.
- An operation without the flag computes as before, rounding to nearest.
  If the mode is not to nearest, the run stops with `ub fenv-access-off`
  (7.6.1p2: the operation may have been evaluated at translation time, or
  in the default mode), for every floating-point operation: arithmetic,
  `sqrt`, comparisons and conversions (but to the operand's own type). The exceptions it would raise
  become unknown when the program can observe them (it declares one of
  `<fenv.h>`'s functions or has an operation with the flag): C leaves them
  undefined (the translator may have moved or removed it). So do those of
  a test of a signalling NaN for zero (`if (x)`, `!x`, which carry no
  flag), and of complex comparisons (two comparisons in GCC's code).
- `fesetround` (glibc's `FE_*` values of the target; any other value
  returns nonzero and changes nothing), `fegetround`, `feclearexcept`
  (which clears raised and unknown exceptions), `feraiseexcept` (which
  raises the exceptions given, and on AArch64 inexact with overflow or
  underflow, as glibc does there) and `fetestexcept`. `fetestexcept` of an exception that is
  unknown and not raised is `unsupported fenv-flags`: the interpreter does
  not guess. The other `<fenv.h>` functions (`fegetenv`, `feholdexcept`,
  ...) are not modelled (`unsupported external-call`).
- `printf` (and `fprintf`, `vprintf`, `vfprintf`) of a floating argument
  in a mode other than to nearest is `unsupported fenv-printf`: glibc
  rounds its conversions in the current mode, which is not modelled.
- Unsequenced operands: an operation with the flag (or, in a program that
  observes the environment, any floating-point operation) whose operands
  are flattened (*Unspecified orders*) is evaluated once the values it
  combines are, and before or after each later call among its siblings'
  evaluations, a choice that the exploration covers: in `(a() + b()) +
  c()`, `c()` may come between the two inner calls, and in `(int)x +
  (fetestexcept(FE_INEXACT) != 0)` the conversion may come before or after
  the test.

The other functions of the libc model and the builtins compute as before:
`__builtin_fabs`, `__builtin_copysign` (of every real floating type),
`creal`, `cimag` and `conj` are exact and raise nothing. Static initialisers are evaluated at translation time, rounding
to nearest, whatever the scope (F.8.2).

### Clang's elementwise builtins

`__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}` on `float`
and `double` (`Builtin.elementwise`, with `--elementwise-builtins`;
docs/AST.md, *Builtins*) are `lean-hardware-float`'s IEEE 754-2019
`minimum`, `maximum`, `minimumNumber` and `maximumNumber`
(`IEEEFloat.Spec.minMax754` and `minMaxNumber754`, at the policy of the
target, x86-64's or AArch64's, which choose the NaN returned;
`Float.Fenv.minMax`), which return the result and the exceptions: invalid
exactly when an operand is a signalling NaN. They are exact, so the mode
does not change the result. With the `fenvAccess` flag the exceptions are
raised; without it they become unknown when the program observes the
environment, and the operation is undefined in a mode other than the
default one (`ub fenv-access-off`), as for the other operations. Their two
operands are unsequenced with each other and are flattened into the
enclosing evaluation (*Unspecified orders*), as those of `+` are: in
`f(__builtin_elementwise_maximum(g(), g()), g())` the last call may run
between the other two. Their result is free (*Free floating
results*) only when it is a NaN: IEEE determines the number that
`minimumNumber` and `maximumNumber` return for a signalling NaN and a
number.

The interpreter follows IEEE where the bundled Clang (that of the pinned
Lean toolchain, at `-O0` with `FENV_ACCESS ON`) departs from it
(tests/elementwise, `flags.out` against `flags.clang`): Clang raises
invalid for a quiet NaN operand too, returns a signalling NaN operand of
`minimum` and `maximum` (and of `minimumNumber` and `maximumNumber` when
both are NaNs) without quietening it, and removes a call whose result is
discarded, raising nothing. On numbers and on NaNs outside the scope of
`FENV_ACCESS` the two agree.

### Rounding to an integral value

`__builtin_floor`, `__builtin_ceil`, `__builtin_trunc`, `__builtin_round`
and `__builtin_rint`, of `float`, `double` and `long double` (in every
format: binary128 and x87 extended too; `Builtin.toIntegral`, docs/AST.md,
*Builtins*), are computed by `FloatBits.roundIntegral`
(`LeanCFrontend/Float/CView.lean`): a finite operand's exact value
`(-1)^s × m × 2^e` (`toSigExp?`), when `e < 0`, has `m / 2^-e` rounded to
an integer in the operation's direction by `lean-hardware-float`'s
`IEEEFloat.Ref.roundDiv` (`floor` toward negative infinity, `ceil` toward
positive infinity, `trunc` toward zero, `round` to nearest with ties away
from zero, `rint` in the current mode), converted back exactly, with the
operand's sign; an integral operand is unchanged; an infinity or a NaN is
`x + x` in the target's arithmetic (a NaN quietened, an x87 encoding
outside the model the default NaN). Each raises invalid for a signalling
NaN operand. `rint` raises inexact exactly when the result differs from
the operand (C11 F.10.6.4); whether the other four raise it C17 leaves
unspecified (F.10p7; the host's glibc, which GCC calls at `-O0`, raises it
for `floor`, `ceil` and `trunc` of `2.5` and not for `round`), so with the
`fenvAccess` flag it becomes unknown (and `fetestexcept` of it
`unsupported fenv-flags`). Without the flag, they are undefined in a mode
other than the default one (`ub fenv-access-off`), as every floating-point
operation is, and their exceptions become unknown when the program
observes the environment. They are not exact operations (*Free floating
results*): a NaN result is free. Like an arithmetic operation, the
rounding is an environment event of its own, after its operand's
evaluation (`combinerKids?`, `envEvent`): a call of a sibling operand that
changes the mode may come before or after it, and the exploration tries
both (`__builtin_rint(f()) + g()`). `__builtin_copysign` and `__builtin_fabs`
are sign operations: exact, and raising nothing. Tests:
`tests/interp/progs/math_builtins.c` (every operation, type and edge case,
against GCC at `-O0`, which calls libm), `math_builtins_fenv.c` (`rint`
in the four modes, and the exceptions) and `math_builtins_fenv_order.c`
(the rounding's place among a sibling's calls).

### Free floating results

C does not always determine the result of a floating operation: when an
operand is a signalling NaN any result is permitted (C11 F.2.1), and when
a result is a NaN, any quiet NaN is (NaN payloads are unspecified). The
interpreter computes one of the permitted results (the target's hardware
result), and reports on the `floating:` line of the report whether any
run executed an operation with such a free result, and where the first
one was. An operation's result is free when it is not exact and one of
its operand parts is a signalling NaN or one of its result parts is a NaN
(`FloatBits.isFree`, `LeanCFrontend/Float/CView.lean`), as in
`lean-hardware-float`'s C view. The exact operations are the sign
operations (`-x`, `fabs`, `copysign`, `conj`) and a conversion to the
operand's own format: they are quiet operations (IEEE 754-2019 §5.5.1),
so C permits exactly one result for every operand, NaNs and signalling
NaNs included (`-sNaN` is the signalling NaN with the sign flipped), and
they are never free. The
operations counted are those that compute floating results: `+ - * /` of
real and complex operands, the conversions between the floating and
complex types, `-x`, `sqrt`, `fabs`, `copysign`, the roundings to an
integral value, the elementwise builtins (whose
results are free only when NaNs, above) and the modelled library calls
(`conj`). Of a complex operation only the parts it computes count: a
complex product or quotient counts every part of its operands and result,
but in the mixed real and complex operations (Annex G) a part copied from
the complex operand is not an operation (in `z + 2.0` the imaginary part
of `z` is copied; in `2.0 - z` it is negated, an exact operation).
Comparisons are not counted (their result is determined also for NaNs),
nor are conversions to integer types (undefined for NaNs) or from them
(never NaNs), nor floating constants, nor `va_arg`, which fetches the
argument unchanged (its type is compatible with the one asked for). A
typed static initialiser that evaluates such an operation counts too
(`static double x = 0.0/0.0;`), at program start, whether or not the
object is read: the elaborator's folding of the initialiser
(`Elab.evalArith`, with the address constants' conditions) records the
first one in the initialiser's `freeFloat` (`docs/AST.md`, *Objects*),
in the same pass that computes the value, in the same order as the
interpreter, and only for the operands it evaluates (of `&&`, `||` and
`?:`, the selected ones). In a function body the elaborator does not fold
an expression (a complex constructor, product or quotient of constants)
whose folding would evaluate an operation with a free result: it is left
for the run, which counts it.

`LeanCFrontend/Float/Free.lean` proves what `forced` means for the operations
it covers: when `isFree` is false, the result the interpreter computed is
the only one that `lean-hardware-float`'s permitted-result relation of
the C view allows (`IEEEFloat.C.BinOp.Permitted`, `UnOp.Permitted`,
`ConvertPermitted`), on both targets; for the exact operations, which
`isFree` never reports free (`isFree_exact`), it holds for every operand.
It covers `+ - * /` and `sqrt` of
`float` and `double` (`arith32_forced`, `arith64_forced`,
`sqrt32_forced`, `sqrt64_forced`), `-x` and `fabs` of both
(`neg32_forced`, `neg64_forced`, `fabs32_forced`, `fabs64_forced`), and the conversions
from `float` to `double`, from `double` to `float` and to the operand's
own format (`toDouble_forced`, `toFloat_forced`, `convertSelf_forced`),
from generic lemmas (`binOp_forced`, `unOp_forced`, `convert_forced`,
`unOp_exact_forced`) that hold in every format: a permitted result that
is not a NaN, of operands that are not signalling NaNs, is the only
permitted result, and so is the permitted result of an exact operation.
It does not cover complex multiplication and division, whose parts are
computed by several operations (`LeanCFrontend.Float.Complex`),
`copysign` or `conj`.
`LeanCFrontend/Float/FreeX87.lean` does the same for x87 `long double` `+ - *
/` (`arith80_forced`), and for the model's x87 `sqrt` and `fma`
(`sqrt80_forced`, `fma80_forced`), which no C operation reaches (the
builtin `sqrt` is `double`'s; `fma` serves only complex multiplication and
division, and `long double _Complex` values are rejected), all
on the C view of `X86Float.C.LongDouble`, which permits any encoding of a
permitted value: a result is permitted exactly when its value is the
interpreter's result's (an unsupported operand counts as a signalling
NaN, so is reported free). The run's report combines these per-operation tests:
`Interp.noteFloat_ok` and `noteFloat_none` (`LeanCFrontend/Interp/Basic.lean`)
state that recording an operation leaves `IState.freeFloat` unset exactly
when it was unset and the operation's `isFree` is false, so a run that
reports `forced` had `isFree` false for every operation it recorded; that
the interpreter records every floating operation it performs is
established by inspection and by the tests in `tests/interp/floating`
(tests/interp/run.sh), not proved. `tests/interp/exact-nan.sh` compares the
encodings the exact operations give on signalling NaNs and an x87
pseudo-NaN with GCC's, and runs the same program in the interpreter, which
must report it forced; the unit suite `exact operations on NaNs` checks
the frontend's encodings.

### Complex multiplication and division

A complex value is its two parts, each a binary32 (`float _Complex`) or
binary64 (`double _Complex`) value computed with the operations above.
Addition, subtraction, negation and the mixed real/complex operations are
part by part (`docs/AST.md`, *Complex arithmetic*). The product and the
quotient of two complex values, and a real value divided by a complex one
(as `x + 0i`), compute what GCC's generated code computes at `-O0`
without `-ffast-math`, `-fcx-limited-range` or `-fcx-fortran-rules`
(GCC 13 and 15 on x86-64, GCC 15 on AArch64; established by black-box
tests over millions of random and special operands, with no difference
apart from NaN payloads). This is the profile entry for complex `*` and
`/` that issue #11 asks for. Below, `fl` is the part format, and every
operation rounds in `fl` unless said otherwise; `fma(x, y, z)` is `x*y + z`
rounded once.

**Multiplication** `(a + bi)(c + di)`, both formats, both targets: `x =
ac - bd`, `y = ad + bc` (each product rounded, no fused multiply-add). If
`x` and `y` are both NaN, C11 G.5.1 Example 1 recovers infinities: if `a`
or `b` is infinite, they become `copysign(isinf ? 1 : 0, ·)` and a NaN `c`
or `d` becomes `copysign(0, ·)`; likewise with the roles swapped; if
neither applied but one of the four products `ac`, `bd`, `ad`, `bc`
overflowed to an infinity, every NaN among `a`, `b`, `c`, `d` becomes
`copysign(0, ·)`; and if any of these applied, `x = ∞·(ac - bd)`, `y =
∞·(ad + bc)` on the new values.

**`float _Complex` division**, both targets: `a`, `b`, `c`, `d` convert
to binary64; `x = (ac + bd)/(c² + d²)`, `y = (bc - ad)/(c² + d²)` in
binary64, and each part rounds to binary32; then the recovery below, in
binary32 on the original parts (so `(FLT_MAX + FLT_MAX i)/(∞ + ∞i)` has
the real part `0·(FLT_MAX + FLT_MAX)`, a NaN, where binary64 would give
`0`).

**`double _Complex` division** (binary64): with `BIG = DBL_MAX/2`, `S =
2^52`, `T = 2^-52`, and `CD` the divisor's larger part as Smith's branch
below picks it, `|d|` if `|c| < |d|` and `|c|` otherwise (so a NaN when
`c` is one, and then nothing is scaled): if `CD ≥ BIG`, all four are
halved; else if `CD < T`, or `CD < BIG/S` and one of `|a|`, `|b|` is `<
DBL_MIN` while the other is `< BIG/S`, all four are multiplied by `S` (a
NaN among them keeps its sign). Then, if `|c| < |d|`: `r = c/d`,
`den = c·r + d`, and if `|r| > DBL_MIN`, `x = (a·r + b)/den`, `y = (b·r -
a)/den`, else (also for a NaN `r`) `x = (c·(a/d) + b)/den`, `y = (c·(b/d)
- a)/den`. Otherwise: `r = d/c`, `den = d·r + c`, and if `|r| > DBL_MIN`,
`x = (b·r + a)/den`, `y = (b - a·r)/den`, else `x = (a + d·(b/c))/den`,
`y = (b - d·(a/c))/den`. (Issue #145 corrected three boundaries of an
earlier version of this entry: `|r| = DBL_MIN`, the scale-up condition,
and the part the scaling tests; a black-box comparison with GCC 13 and 15
at `-O0` on x86-64 over 20 million operand quadruples, and with GCC 15 on
AArch64 over 5 million, finds no difference apart from NaN payloads.) On x86-64 each `p·q + s` is a product then a sum; on
AArch64 GCC contracts each into a fused multiply-add: `den = fma(c, r,
d)`, `x = fma(a, r, b)/den`, `y = fma(b, r, -a)/den`, `x = fma(c, a/d,
b)/den`, `y = fma(c, b/d, -a)/den`, and in the other branch `den = fma(d,
r, c)`, `x = fma(b, r, a)/den`, `y = fma(-a, r, b)/den`, `x = fma(d, b/c,
a)/den`, `y = fma(-d, a/c, b)/den`. Then the recovery, on the scaled
values.

**Division recovery** (C11 G.5.1 Example 2), when `x` and `y` are both
NaN: if `c = d = 0` and `a` or `b` is not NaN, `x = copysign(∞, c)·a`, `y
= copysign(∞, c)·b`; else if `a` or `b` is infinite and `c` and `d` are
finite, `a` and `b` become `copysign(isinf ? 1 : 0, ·)` and `x =
∞·(ac + bd)`, `y = ∞·(bc - ad)`; else if `c` or `d` is infinite and `a`
and `b` are finite, `c` and `d` become `copysign(isinf ? 1 : 0, ·)` and
`x = 0·(ac + bd)`, `y = 0·(bc - ad)`.

GCC 11 (and so the host compiler of some test machines) computes `double
_Complex` division without the scaling and the `|r| < DBL_MIN`
alternative, and `float _Complex` division in binary32 the same way; the
differential tests that depend on the difference require GCC 12 or later.

## Resource limits

- **Fuel.** Every expression node and statement executed costs one step.
  When the budget runs out, the run ends with `out-of-fuel`.
- **Depth.** The interpreter's own recursion follows the program's calls
  and the nesting of its expressions and statements. Calls are bounded by
  `--max-depth` (default 100000, about 300 MB of memory); reaching it ends
  the run with `out-of-fuel`, never a crash. Expression and statement
  nesting is bounded by the source, which the elaborator has already
  traversed recursively.
- **Totality.** The evaluators are total functions: the mutually recursive
  `Fuel.evalRV`, `Fuel.exec`, `Fuel.callFunction` and the rest recurse
  structurally on a recursion budget, which `evalRV` and `callFunction`
  set to 8 times the remaining steps (plus 8). Every step is a tick, and
  at most 5 nested calls of these functions happen between two ticks (the
  comparator calls of `qsort`), so the budget outlasts the steps: running
  out of it would also end the run with `out-of-fuel`, and never happens
  before the steps run out.

## The constant-folding property

PLAN.md, *Proofs*, asks for: for a well-typed integer constant expression
whose evaluation is defined, `constEval e = some v` implies that the
interpreter evaluates `e` to `v` in any environment and memory state.
Besides the proof (*What is proved* below), `lean-cfront
--emit=constfold-check FILE` checks it as a property on the program, for

- every integer constant expression the elaborator folds where the
  language requires one (array sizes, enumerator values, case labels,
  bit-field widths, alignments, designators, offsetof indices, static
  assertions), recorded during elaboration (`Elab.State.folds`), and
- every integer-typed subexpression of every function body (other than a
  bare constant) that `Elab.evalIntConst` folds without overflow, with the
  program's named constants (C23 `constexpr` objects).

Each is evaluated by `Interp.evalRV` after the program's static objects
are laid out, and the values must agree. The elaborator folds only
expressions it finds defined (without overflow, division by zero or an
out-of-range shift; a left shift of a negative value counts as an
overflow), so an evaluation that the interpreter finds undefined is a
mismatch too. Expressions that name automatic objects (a block-scope
`constexpr` object) need a frame and are skipped. It prints

```
constfold: N checked, M mismatches
constfold: S of them where the elaborator folds a constant expression, K such expressions skipped (they name automatic constexpr objects)
```

and exits with status 1 if M > 0. `tests/interp/run.sh` runs the check on
every corpus program, and on the fixtures of `tests/interp/constfold`,
which give the least number of expressions to check.

### What is proved

The evaluators are total (*Resource limits*), and
`Interp/ConstFoldProof.lean` proves the theorem:

```lean
def constEval (s : Elab.State) (e : Expr) : Option Int :=
  match (Elab.evalIntConst s e).run false with
  | .ok (v, false) => some v
  | _ => none

theorem constFold (Γ : Check.Env) (s : Elab.State) (hs : Agrees Γ s) (ht : WidthsOK Γ.target)
    (e : Expr) (v : Int) (hwt : Check.ExprWT Γ e)
    (hdef : (Check.iceVal Γ.target Γ.prog e).isSome) (hc : constEval s e = some v)
    (st : IState) (hp : st.ctx.prog = Γ.prog) (htg : st.ctx.target = Γ.target)
    (hf : SizeOf.sizeOf e ≤ st.fuel) :
    ∃ c ≤ SizeOf.sizeOf e, evalRV e st = .ok (.int v) { st with fuel := st.fuel - c }
```

The terms of the PLAN.md statement:

- *Well-typed*: `Check.ExprWT` in the program and target of `Γ`.
- *Integer constant expression whose evaluation is defined*: the
  specification `Check.iceVal` gives `e` a value. It covers integer
  constants, the conversions between integer types, floating constants
  cast to integer types, and the integer operators, and gives no value
  where the behaviour is undefined (signed overflow, including
  `INT_MIN % -1`; division by zero; out-of-range shifts; a left shift of a
  negative value). An operand that is not evaluated (`&&`, `||`, `?:`)
  only needs the form of one (`Check.iceForm`), which may contain comma
  operators (C11 6.6p3: `1 || (0, 0)`, `iceVal_logOr_comma`).
- *`constEval e = some v`*: `Elab.evalIntConst` folds `e` to `v` without
  reporting overflow, as the elaborator uses it.
- *In any environment and memory state*: any interpreter state whose
  program and target are `Γ`'s, whatever its memory, objects, frame and
  access log, with at least `SizeOf.sizeOf e` steps left. The evaluation
  uses at most that many and changes nothing else.

The side conditions: the elaborator's state describes the same target and
enumerations (`Agrees`, as `--emit=constfold-check` sets it up), and every
integer type of the target has at least one byte (`WidthsOK`). A floating
constant carries its format (`FloatBits`), and the specification, the
interpreter and the elaborator all truncate it with
`lean-hardware-float`'s `toInt?`, so no hypothesis on the target's
floating formats is needed.

It is the composition of two halves:

- `evalRV_iceVal`, the interpreter's: where `Check.iceVal` gives `e` the
  value `v`, `evalRV` evaluates `e` to `v` (by strong induction on the size
  of `e`, through the interpreter's flattening and unsequenced evaluation of
  operands).
- `evalIntConstN_iceVal`, the elaborator's: where `Check.iceVal` gives `e`
  the value `v`, `evalIntConstN` folds `e` to `v`, if it folds it at all,
  and leaves the overflow flag as it was (`constEval_iceVal`).

`Interp/ConstFoldOps.lean` has one lemma per operator: the interpreter's
`arith`, `unaryOp`, `compare`, `truthOf` and `convert` compute the
specified value (`arith_signed`, `convert_float`, ...), and so do the
elaborator's `normArith`, `foldIntArith` (`foldIntArith_signed_ok`, ...),
`bitwise`, `wrapTo` (it is `Check.convertInt`, `wrapTo_eq`), `fitsIn` (it
is `Check.Representable`, `fitsIn_iff`) and the casts of floating
constants, from operands in range, without reporting overflow.

Two properties of the elaborator make the statement hold as written:

- **`INT_MIN % -1`** is undefined (C11 6.5.5p6: the quotient is not
  representable). `foldIntArith` reports it as an overflow, as it does
  `INT_MIN / -1` and as GCC does (`overflow in constant expression`), so
  `constEval` gives no value for it (`foldIntArith_rem_min_neg_one`).
- **Named constants** (C23 `constexpr` objects and their members) do not
  reach the evaluators as reads: the elaborator replaces every read of the
  value of one of arithmetic or `nullptr_t` type by its value
  (`docs/AST.md`, *Conversions*), so the expression does not depend on
  memory. A bit-field member's read is replaced by its value, of GCC's
  type of the field (an `IntKind.bits` type for one narrower than its
  declared type), which promotes by the field's width, so `s.a + 1` for a
  `constexpr` bit-field `s.a` is covered, and wraps at the field's width
  where GCC computes there.