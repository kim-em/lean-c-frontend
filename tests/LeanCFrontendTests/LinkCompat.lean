/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
# Unit tests of the linker's compatibility of composites across units (#636, #639, #645)

`Link.crossCompat` compares a pair of composites of two units and every
pair of composites their members reach. Below, each unit has a chain of
typedefs of function types, the k-th taking the one before twice and
returning a pointer to a structure of its own, `S{k}`, under a structure
`Top` declared first, so that its comparison is the first to reach the
pairs of structures. The pairs reached below each level are a tree whose
subtrees the memo of pairs of function types shares (`Link.crossT`), 40
deep here, about `2^40` paths, which the check adds to its worklist
visiting each node once (`Link.PairTree.addM`): every pair is found, and a
structure that differs deep in the chain makes `Top` differ.
-/

namespace LeanCFrontendTests.LinkCompatTests

open LeanCFrontend LeanCFrontend.Ast

/-- The chain, `n` deep, and `Top`; `S{bad}`, if given, has a member `w`
in place of `v`. -/
def chain (n : Nat) (bad : Option Nat := none) : String :=
  let s (k : Nat) := s!"struct S{k} \{ int {if bad == some k then "w" else "v"}; };\n"
  "struct Top;\n" ++ s 0 ++ "typedef struct S0 *(*T0)(void);\n" ++
    String.join (((List.range n).map (· + 1)).map fun k =>
      s k ++ s!"typedef struct S{k} *(*T{k})(T{k - 1}, T{k - 1});\n") ++
    s!"struct Top \{ T{n} m; struct Top *next; };\n"

/-- The two units: the second has a structure of its own first, so that
its entries are numbered differently. -/
def units (n : Nat) (bad : Option Nat := none) : Except String (Program × Program) := do
  let a := chain n ++ "struct Top top;\nint main(void) { return top.m != 0; }\n"
  let b := "struct X { char c; };\n" ++ chain n bad ++
    "extern struct Top top;\nstruct Top *pt = &top;\n"
  match elaborateOpts {} a, elaborateOpts {} b with
  | .ok pa, .ok pb => pure (pa, pb)
  | .error es, _ | _, .error es => throw s!"diagnostics: {es.toList.map (·.render)}"

/-- The entry of the composite of tag `t` in `p`. -/
def idOf (p : Program) (t : String) : Nat :=
  (p.composites.findIdx? (·.tag == some t)).getD 0

def depth : Nat := 40

/-- `crossCompat` of the two `Top`, with `strict` or not: whether it
succeeds, and the pairs it returns. -/
def compareTops (strict : Bool) (bad : Option Nat := none) :
    Except String (Program × Program × Bool × Std.HashSet (Nat × Nat)) := do
  let (pa, pb) ← units depth bad
  let (ok, s) := Link.crossCompat strict pa pb {} {} (idOf pa "Top") (idOf pb "Top")
  pure (pa, pb, ok, s)

/-- The pair of the structures of tag `t` of the two units. -/
def pairOf (pa pb : Program) (t : String) : Nat × Nat := (idOf pa t, idOf pb t)

def tests : List TestCase := [
  { name := "crossCompat finds every pair of a chain of structures, 40 deep, identical", run := pure <|
      match compareTops true with
      | .error e => some e
      | .ok (pa, pb, ok, s) =>
        let missing := ((List.range (depth + 1)).map (s!"S{·}")).filter
          fun t => !s.contains (pairOf pa pb t)
        if !ok then some "not identical"
        else if !missing.isEmpty then some s!"pairs missing: {missing}"
        else if !s.contains (pairOf pa pb "Top") then some "the pair of Top missing"
        else if s.size != depth + 2 then some s!"{s.size} pairs, not {depth + 2}"
        else none },
  { name := "crossCompat finds every pair of a chain of structures, 40 deep, compatible", run := pure <|
      match compareTops false with
      | .error e => some e
      | .ok (pa, pb, ok, s) =>
        if !ok then some "not compatible"
        else if s.size != depth + 2 then some s!"{s.size} pairs, not {depth + 2}"
        else if (List.range (depth + 1)).all fun k => s.contains (pairOf pa pb s!"S{k}") then none
        else some "a pair is missing" },
  { name := "a structure differing deep in the chain makes Top incompatible, and is returned", run := pure <|
      match compareTops false (some 3), compareTops true (some 3) with
      | .error e, _ | _, .error e => some e
      | .ok (pa, pb, ok, s), .ok (_, _, ok', s') =>
        if ok || ok' then some "compatible"
        else if !(s.contains (pairOf pa pb "S3") && s.contains (pairOf pa pb "Top")) then
          some "the pairs of S3 and Top are not among those returned"
        else if !(s'.contains (pairOf pa pb "S3") && s'.contains (pairOf pa pb "Top")) then
          some "the pairs of S3 and Top are not among those returned (strict)"
        else none },
  { name := "the link shares Top when the chains are identical, and not otherwise", run := pure <|
      match units depth, units depth (some 3) with
      | .error e, _ | _, .error e => some e
      | .ok (pa, pb), .ok (qa, qb) =>
        let tops (p : Program) := (p.composites.filter (·.tag == some "Top")).size
        match Link.link #[pa, pb], Link.link #[qa, qb] with
        | .ok p, .ok q =>
          if tops p != 1 then some s!"{tops p} entries of Top, identical chains"
          else if tops q != 2 then some s!"{tops q} entries of Top, chains differing"
          else none
        | .error e, _ | _, .error e => some e } ]

/-! A prototype of `w` parameters, each a pointer to a structure of its own,
`A{k}`, flat (`FunType.isFlatParts`), the type of three members of `Top`,
declared first: of more than `Link.linkDirectParams` parameters, it goes
through the memo, and its tree is shared by the members (issue #639); of
fewer, it is compared directly at each member. -/

/-- The structures, the typedef of the prototype and `Top`; `A{bad}`, if
given, has a member `w` in place of `v`. -/
def wide (w : Nat) (bad : Option Nat := none) : String :=
  let s (k : Nat) := s!"struct A{k} \{ int {if bad == some k then "w" else "v"}; };\n"
  "struct Top;\n" ++ String.join ((List.range w).map s) ++
    "typedef void (*F)(" ++ ", ".intercalate ((List.range w).map (s!"struct A{·} *")) ++ ");\n" ++
    "struct Top { F m0; F m1; F m2; struct Top *next; };\n"

def wideUnits (w : Nat) (bad : Option Nat := none) : Except String (Program × Program) := do
  let a := wide w ++ "struct Top top;\nint main(void) { return top.m0 != 0; }\n"
  let b := "struct X { char c; };\n" ++ wide w bad ++ "extern struct Top top;\nstruct Top *pt = &top;\n"
  match elaborateOpts {} a, elaborateOpts {} b with
  | .ok pa, .ok pb => pure (pa, pb)
  | .error es, _ | _, .error es => throw s!"diagnostics: {es.toList.map (·.render)}"

/-- `crossCompat` of the two `Top` of `wideUnits`: none if it finds every
pair (`bad` none), or if it fails and returns the pairs of `A{bad}` and
`Top` (`bad` given); otherwise what is wrong. -/
def checkWide (w : Nat) (strict : Bool) (bad : Option Nat := none) : Option String :=
  match wideUnits w bad with
  | .error e => some e
  | .ok (pa, pb) =>
    let (ok, s) := Link.crossCompat strict pa pb {} {} (idOf pa "Top") (idOf pb "Top")
    match bad with
    | none =>
      if !ok then some "not compatible"
      else if s.size != w + 1 then some s!"{s.size} pairs, not {w + 1}"
      else if (List.range w).all fun k => s.contains (pairOf pa pb s!"A{k}") then none
      else some "a pair is missing"
    | some k =>
      if ok then some "compatible"
      else if s.contains (pairOf pa pb s!"A{k}") && s.contains (pairOf pa pb "Top") then none
      else some s!"the pairs of A{k} and Top are not among those returned"

/-- `Top` of a unit whose `F` has no prototype, against `Top` of
`wideUnits`: compatible (the prototype's parameters are left unchanged by
the default argument promotions, 6.7.6.3p15), reaching no other pair, and
not identical (the Codex review of #639: the type without a prototype was
followed directly, checked against the wide prototype at each member). -/
def checkUnprototyped (w : Nat) : Option String :=
  let a := "struct Top;\ntypedef void (*F)();\nstruct Top { F m0; F m1; F m2; struct Top *next; };\n" ++
    "struct Top top;\nint main(void) { return top.m0 != 0; }\n"
  match elaborateOpts {} a, wideUnits w with
  | .error es, _ => some s!"diagnostics: {es.toList.map (·.render)}"
  | _, .error e => some e
  | .ok pa, .ok (_, pb) =>
    let (ok, s) := Link.crossCompat false pa pb {} {} (idOf pa "Top") (idOf pb "Top")
    let (same, _) := Link.crossCompat true pa pb {} {} (idOf pa "Top") (idOf pb "Top")
    if !ok then some "not compatible"
    else if s.size != 1 then some s!"{s.size} pairs, not 1"
    else if same then some "identical"
    else none

def wideTests : List TestCase :=
  ([Link.linkDirectParams + 8, Link.linkDirectParams].flatMap fun w =>
    [true, false].flatMap fun strict =>
      [ { name := s!"crossCompat finds every pair of a flat prototype of {w} parameters, strict {strict}",
          run := pure (checkWide w strict) },
        { name := s!"a structure differing in a flat prototype of {w} parameters is returned, strict {strict}",
          run := pure (checkWide w strict (some (w - 2))) } ]) ++
  [{ name := s!"a function type without a prototype is compatible with a flat prototype of {Link.linkDirectParams + 8} parameters",
     run := pure (checkUnprototyped (Link.linkDirectParams + 8)) }]

/-! Structures `S0` to `S{m-1}` of each unit, each with a member of a flat
prototype of `w` parameters (`F` of `wide`), checked in turn through one
cache of the two units (`Link.CrossCache`, `Link.crossCompatC`), as the
link checks them (issue #645): the first check finds the pairs of the `A`,
the others only their own pair, the cache's memo and nodes visited being
the first's; and after a check that fails (`A{bad}` differs), the pairs it
assumed are not known compatible, and the checks after it fail too. -/

def manyUnits (w m : Nat) (bad : Option Nat := none) : Except String (Program × Program) := do
  let ss := String.join ((List.range m).map fun k => s!"struct S{k} \{ F f; int k; };\n")
  let a := wide w ++ ss ++ "struct Top top;\nint main(void) { return top.m0 != 0; }\n"
  let b := "struct X { char c; };\n" ++ wide w bad ++ ss ++ "extern struct Top top;\n"
  match elaborateOpts {} a, elaborateOpts {} b with
  | .ok pa, .ok pb => pure (pa, pb)
  | .error es, _ | _, .error es => throw s!"diagnostics: {es.toList.map (·.render)}"

/-- The checks of `S0` to `S{m-1}`, in turn, through one cache: none if
each succeeds and the first finds the `w + 1` pairs of `S0` and the `A`,
the others one pair each (`bad` none); or, `bad` given, if each fails and
no pair of an `A` but `A{bad}` is known compatible or incompatible
after; otherwise what is wrong. -/
def checkMany (w m : Nat) (strict : Bool) (bad : Option Nat := none) : Option String :=
  match manyUnits w m bad with
  | .error e => some e
  | .ok (pa, pb) => Id.run do
    let mut C := Link.CrossCache.new strict pa pb
    for k in List.range m do
      let (ok, s, C') := Link.crossCompatC C (idOf pa s!"S{k}") (idOf pb s!"S{k}")
      C := C'
      match bad with
      | none =>
        if !ok then return some s!"S{k}: not compatible"
        let want := if k == 0 then w + 1 else 1
        if s.size != want then return some s!"S{k}: {s.size} pairs, not {want}"
        if !s.contains (pairOf pa pb s!"S{k}") then return some s!"S{k}: its pair is missing"
      | some _ => if ok then return some s!"S{k}: compatible"
    match bad with
    | none =>
      if (List.range w).all fun i => C.known.contains (pairOf pa pb s!"A{i}") then none
      else some "a pair of an A is not known compatible"
    | some b =>
      let assumed := (List.range w).filter fun i =>
        i != b && (C.known.contains (pairOf pa pb s!"A{i}") || C.failed.contains (pairOf pa pb s!"A{i}"))
      if !assumed.isEmpty then some s!"A{assumed.head!} is settled, from a check that failed"
      else if !C.failed.contains (pairOf pa pb s!"A{b}") then some s!"A{b} is not known incompatible"
      else
        -- A pair assumed by the checks that failed is compatible.
        let (ok, _, _) := Link.crossCompatC C (idOf pa "A0") (idOf pb "A0")
        if ok then none else some "A0: not compatible after the checks that failed"

def manyTests : List TestCase :=
  [true, false].flatMap fun strict =>
    [ { name := s!"checks through one cache share a flat prototype of {Link.linkDirectParams + 8} parameters, strict {strict}",
        run := pure (checkMany (Link.linkDirectParams + 8) 5 strict) },
      { name := s!"checks through one cache fail after one that fails, and settle only its pairs, strict {strict}",
        run := pure (checkMany (Link.linkDirectParams + 8) 5 strict (some 3)) } ]

def suites : List (String × List TestCase) :=
  [("link: compatibility across units", tests ++ wideTests ++ manyTests)]

end LeanCFrontendTests.LinkCompatTests
