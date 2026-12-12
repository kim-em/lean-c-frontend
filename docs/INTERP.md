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
| `Interp/ConstFold.lean` | the constant-folding property test |
| `Float/Arith.lean` | binary32/binary64 arithmetic (temporary stand-in, see *Floating point*) |

## Running it

```
lean-cfront --run [--fuel N] [--seed N] [--max-runs N] [--max-depth N] [options] FILE
```

`--emit=run` is a synonym of `--run`. The usual preprocessing and dialect
options apply; the program is elaborated first, and elaboration errors are
reported as usual (exit status 1).

### The report

The report goes to standard output (or `-o FILE`), in this format:

```
run: K observations from R runs (complete|truncated|seed S)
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

OUTCOME is one of:

| outcome | meaning |
|---|---|
| `exit N` | normal termination with status N (0–255): `main` returned or `exit` was called. The status is the value modulo 256, as the host sees it |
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
`use-after-free`, `dead-object` (an automatic object or temporary after its
lifetime), `misaligned-access`, `indeterminate-read`, `unsequenced`,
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
representation), `builtin-zero` (`__builtin_clz`/`ctz` of 0),
`ctype-domain` (a `<ctype.h>` function called with a value that is neither
`EOF` nor representable as `unsigned char`, C11 7.4p1).

### Unsupported

`external-call NAME` (a function neither defined in the translation unit
nor in the libc model), `external-object` (an access to an object declared
but not defined, such as `environ`, or to the opaque `FILE` object of a
standard stream), `stream` (output to `stdin` or to a stream other than the
standard ones), `printf-conversion` (`%n`, `L` and other unmodelled
conversions), `stmt-expr-jump` (`return`, `break`,
`continue` or `goto` out of a statement expression), `main-signature`,
`no-main`, and `internal` (an interpreter error; please report it).
Constructs the elaborator rejects (variable-length arrays, `long double`
values, atomics, threads, `asm`) never reach the interpreter.

## Memory model

- **Allocations.** Memory is a set of allocations, numbered in creation
  order and never reused: one per function, string literal, object with
  static storage duration, automatic object (each time its block is
  entered), `malloc`/`calloc` result and temporary. Each has a size, a
  kind, a liveness flag, a read-only flag and a numeric base address
  (increasing, aligned to at least 16, with a gap of at least 16 bytes
  between allocations, so one-past-the-end of one is never the start of
  another).
- **Bytes.** Each byte of an allocation is indeterminate, a literal value,
  or byte *i* of the representation of a pointer (a *pointer fragment*,
  which keeps the pointer's provenance). New automatic and allocated
  objects are indeterminate; `calloc` and static objects are initialised.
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
  allocation is a live object (not a function), bounds within the
  allocation, alignment (the type's alignment; 1 for members of packed
  structures), the effective type, and for stores the read-only flag.
  Bounds are those of the whole allocation, not of a subobject: `a[1][5]`
  in `int a[2][3]` is not reported.
- **Objects and lifetimes.** A block's objects are created on every entry
  to it (including by a jump into it) and die on every exit. Parameters
  live for the call. A block-scope compound literal is an object of its
  enclosing block, re-initialised each time the literal is evaluated. A
  structure or union rvalue whose member is accessed (`f().x`) is held in
  a temporary that dies at the end of the full expression. A dead
  allocation keeps its identity, so any later access, pointer arithmetic
  or `free` through a pointer to it is reported.
- **Read-only objects.** String literals, `const` objects with static
  storage duration (`GlobalVar.readOnly`), and automatic objects of
  `const`-qualified type after their initialisation, are read-only.
  `const` members of a non-`const` aggregate are not tracked.
- **Globals** are laid out from their flattened initialisers
  (`GlobalInit.flat`): zero runs, integers, float bit patterns, and
  addresses resolved to the allocation of their symbol (an object, a
  string literal or a function) plus the offset. Tentative definitions are
  zero. Aliases share their target's allocation. Thread-local objects
  have one instance (the interpreter runs one thread).
- **Functions** have one allocation each, so function pointers are
  distinct, comparable and callable; a call through a pointer finds the
  function from the allocation.
- **Bit-fields** are read and written through the composite table's
  `BitFieldLayout`, touching only the bytes that hold the field's bits. A
  store into a byte that is partly indeterminate takes the indeterminate
  bits as zero. The value of an assignment to a bit-field is the value
  the field then holds.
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
2. **Reading an object of character type** is never undefined: the value
   is the byte itself, indeterminate or a pointer fragment, and storing it
   into a character object copies it exactly. This makes byte-wise copies
   (C11 6.2.6.1p4) work.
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
   representation: reading it is `ub invalid-bool`.

### Effective types (C11 6.5p6–7), basic form

Each byte has an effective-type tag: none, any, character, `_Bool`,
`short`, `int`, `long`, `long long`, `float`, `double` or pointer.
Signedness and qualifiers are not part of the tag (6.5p7 allows the
signed and unsigned versions), an enumeration has the tag of its
compatible type, and all object pointer types share one tag.

- A declared object's tags come from its declared type, member by member,
  and never change. Union members and bit-field storage are tagged *any*;
  padding *none*.
- An allocated object starts untagged. A store of non-character scalar
  type sets the tags of its bytes; a character store, `memset`, or a
  structure store clears them; `memcpy`/`memmove` copy the source's tags.
- A scalar access through an lvalue of character type is always allowed.
  Any other scalar access (read, or store into a declared object) is
  `ub effective-type` unless every byte's tag is none, any, or that of the
  lvalue's type.

Accesses through structure or union lvalues are not checked, and `long`
and `long long` are distinct (as ISO C says).

## Undefined behaviour in operations

- Signed arithmetic is checked exactly; unsigned arithmetic wraps.
- Conversions to a signed integer type wrap modulo 2^N
  (implementation-defined; GCC's choice). Right shifts of negative values
  are arithmetic (GCC). Plain `char` is signed.
- Floating-to-integer conversion is undefined when the truncated value is
  not representable, and for infinities and NaNs (6.3.1.4p1).
- A call is `ub incompatible-call` when the function's type is not
  compatible with the type it is called through (6.5.2.2p9), or, for a
  call without a prototype, when the number of arguments differs from the
  number of parameters or a promoted argument type is not compatible with
  its parameter's. 6.5.2.2p6 allows two exceptions, and so does the
  interpreter: a signed integer type and the corresponding unsigned type
  when the value fits both, and two pointers to (qualified or unqualified)
  character types or `void`, so `count("hello")` may call
  `int count(s) const char *s; {...}`. For a K&R definition the
  parameters' promoted types are used; on entry each argument is converted
  to the declared type as if by assignment.
- `va_arg` is undefined with no argument left or with a type incompatible
  with the argument's (7.16.1.1p2; signed/unsigned versions with a
  representable value, and any two pointer types, are accepted). A
  `va_list` is a handle written into the `va_list` object by `va_start`
  and `va_copy`; it dies at `va_end` and when its function returns.
- Not detected: overlapping structure assignment, `restrict` violations,
  misaligned pointer conversions, modification of a `const` subobject of
  a non-`const` object, and use of a pointer to a dead object in an
  equality comparison.

## Sequencing

The sequencing rules of `docs/AST.md` are applied as follows.

- **Unsequenced conflicts.** Every memory access of the current full
  expression is logged (allocation, byte range, read or write). For each
  node with unsequenced operands (`arith`, `cmp`, `ptrAdd`, `ptrDiff`,
  `assign`, the compound assignments, and a call's designator and
  arguments), after evaluating the operands the interpreter checks that no
  two of them access overlapping bytes with at least one write; otherwise
  `ub unsequenced` (C11 6.5p2).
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

### Unspecified orders

Where the AST leaves an order open — the operands of the unsequenced
operators above, a call's designator and arguments, and the value
expressions of one initialisation (6.7.9p23) — the order is a *choice*.
A choice is made only where the order can matter: when, among the
non-trivial operands, one calls a function that is not *pure*, and it or
another one has an *effect*. The non-trivial operands are then permuted;
trivial ones keep their place.

- A *trivial* operand has no effect and reads no memory that another
  evaluation could change: a constant, an address computed from constants
  and named objects, or a read of an automatic object whose address is
  never taken in its function (no called function can reach it).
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
- Without a call of an impure function, every order gives the same result
  or every order is undefined (two conflicting accesses are reported
  whatever the order); without any effect, nothing an order could change
  is observable.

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
  The returned value is the number of bytes written.
- `fprintf`, `vprintf`, `vfprintf`, `fputs` (returns 1, as glibc does),
  `fputc`, `putc`, `fwrite` and `fflush` on `stdout`, `stderr` (written
  to but not observed) and `stdin` (`fflush` only). `stdin`, `stdout` and
  `stderr` are pointers to distinct opaque `FILE` objects. After
  `vprintf`/`vfprintf`, the `va_list` has consumed the arguments the
  format used, as with glibc (C11 makes its value indeterminate).
- `puts` (returns the number of bytes written), `putchar`.
- `malloc`, `calloc` (never fail below 2^40 bytes; `malloc(0)` returns a
  unique pointer to zero bytes), `free` (`ub invalid-free` for a pointer
  that is not the start of a `malloc`ed block, `ub double-free`).
- `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`, `strcmp`, `strcpy`.
  `memcmp` and `strcmp` return the difference of the first differing
  bytes (as `unsigned char`).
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
- `abort` (outcome `abort`), `exit` (outcome `exit N`).
- `main` is called with no arguments, or with `argc = 1` and
  `argv = { "a.out", NULL }`.

## Floating point

PLAN.md requires every floating-point operation to use `lean-x86-float`'s
C view. Until that package exists, `LeanCFrontend/Float/Arith.lean` is a
small stand-in with the same role: binary32 and binary64 addition,
subtraction, multiplication, division and square root, comparisons, and
conversions between the formats and to and from integers, all correctly
rounded to nearest, ties to even, with signed zeros, infinities and
subnormals, computed exactly on rationals. Every operation that produces
a NaN produces the default quiet NaN of x86 SSE (sign set, quiet bit set,
zero payload). NaN payloads are unspecified, so any payload is a
permitted observation; the interpreter explores this where the payload is
printed: `printf` of a NaN is a choice between `nan` and `-nan`. Code that
inspects a NaN's bits sees the default NaN only.

## Resource limits

- **Fuel.** Every expression node and statement executed costs one step.
  When the budget runs out, the run ends with `out-of-fuel`.
- **Depth.** The interpreter's own recursion follows the program's calls
  and the nesting of its expressions and statements. Calls are bounded by
  `--max-depth` (default 100000, about 300 MB of memory); reaching it ends
  the run with `out-of-fuel`, never a crash. Expression and statement
  nesting is bounded by the source, which the elaborator has already
  traversed recursively.

## The constant-folding property

PLAN.md, *Proofs*, asks for: for a well-typed integer constant expression
whose evaluation is defined, `constEval e = some v` implies that the
interpreter evaluates `e` to `v` in any environment and memory state.
Until the proof exists, `lean-cfront --emit=constfold-check FILE` checks it
as a property on the program: every integer-typed subexpression of every
function body (other than a bare constant) that `Elab.evalIntConst` folds
without division by zero or overflow is evaluated by `Interp.evalRV` in a
state with no objects, and the values must agree. It prints

```
constfold: N checked, M mismatches
constfold: U folded expressions have undefined evaluation
```

and exits with status 1 if M > 0. U counts expressions the elaborator
folds whose evaluation the interpreter finds undefined (for example
`-1 << 1`, which C11 6.5.7p4 leaves undefined); they are outside the
property. `tests/interp/run.sh` runs the check on every corpus program.

A proof would need: total versions of `evalIntConst` and the interpreter's
expression evaluation (structural recursion on `Expr`, fuel made
irrelevant for expressions without calls or loops); a lemma that an
expression `evalIntConst` accepts contains no `var`, `deref`, call,
assignment or other node that reads or writes memory, so its evaluation
is independent of the state; and one lemma per operator relating the
elaborator's `normArith`/`wrapTo`/`bitwise` to the interpreter's checked
arithmetic and conversions, with "no overflow flag and no division by
zero" matching the interpreter's absence of `signed-overflow` and
`division-by-zero` — and with the shift cases strengthened, since
`evalIntConst` currently folds left shifts of negative values that the
interpreter reports as undefined.
