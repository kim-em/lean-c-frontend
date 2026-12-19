/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# A stable merge sort

`Array.qsort` takes time quadratic in the size of its input on a sorted run
followed by a few smaller elements, on sorted runs one after the other, and
on runs of equal elements (issue #309), which are the shapes of several
arrays the frontend sorts. `Array.mergeSort` is stable and not quadratic,
but allocates an array at each leaf and each merge. `mergeSortBy` finds the
input's runs (maximal stretches in which no element is less than the one
before) and merges adjacent runs pairwise, between the array and one
buffer, each updated in place, specialised for its comparison. An input
already sorted is one run and is returned as it is, after one scan; one of
r runs takes about log2 r passes. It is stable, so its result is the one
sorted order where elements that compare equal (neither less than the
other) keep their order.

The loops are recursive functions of their indices, not `for` loops over
mutable variables: those box their state at each iteration (an allocation
per element merged, most of `--emit=reconstruct`'s time on two million
directives).
-/

namespace LeanCFrontend.ArraySort

/-- `dst` with `dst[k, hi)` the merge of `src[i, mid)` and `src[j, hi)`
(each sorted by `lt`), the first of two that compare equal taken first. -/
@[specialize] def mergeFrom {α : Type} [Inhabited α] (lt : α → α → Bool) (src : Array α)
    (mid hi : Nat) (dst : Array α) (k i j : Nat) : Array α :=
  if k < hi then
    if i < mid && (hi ≤ j || !lt src[j]! src[i]!) then
      mergeFrom lt src mid hi (dst.set! k src[i]!) (k + 1) (i + 1) j
    else
      mergeFrom lt src mid hi (dst.set! k src[j]!) (k + 1) i (j + 1)
  else dst
termination_by hi - k

/-- `dst` with `dst[lo, hi)` the merge of `src[lo, mid)` and `src[mid, hi)`
(each sorted by `lt`), the first of two that compare equal taken first. -/
@[inline] def mergeRuns {α : Type} [Inhabited α] (lt : α → α → Bool) (src dst : Array α)
    (lo mid hi : Nat) : Array α :=
  mergeFrom lt src mid hi dst lo lo mid

/-- `starts` followed by the starts of the runs of `a` from index `i` on
(each where an element is less than the one before), the run ending at `i`
started before. -/
@[specialize] def runStartsFrom {α : Type} [Inhabited α] (lt : α → α → Bool) (a : Array α)
    (starts : Array Nat) (i : Nat) : Array Nat :=
  if i < a.size then
    runStartsFrom lt a (if lt a[i]! a[i - 1]! then starts.push i else starts) (i + 1)
  else starts
termination_by a.size - i

/-- One pass: `dst` with the runs of `src` starting at `bounds[r]`,
`bounds[r + 2]`, ... merged each with the next (the last alone, copied,
when there is no next), and `out` followed by the bounds of the merged
runs. `bounds` holds the starts of the runs and then `src.size`. -/
@[specialize] def mergePass {α : Type} [Inhabited α] (lt : α → α → Bool) (src : Array α)
    (bounds : Array Nat) (dst : Array α) (out : Array Nat) (r : Nat) : Array α × Array Nat :=
  if r + 1 < bounds.size then
    let lo := bounds[r]!
    let mid := bounds[r + 1]!
    let hi := if r + 2 < bounds.size then bounds[r + 2]! else mid
    mergePass lt src bounds (mergeRuns lt src dst lo mid hi) (out.push lo) (r + 2)
  else (dst, out.push src.size)
termination_by bounds.size - r

/-- Passes until one run is left, between `src` and the buffer `dst` (of
the same size), `bounds` the starts of `src`'s runs and then its size.
Each pass leaves fewer runs than it found, so `fuel`, at least
`bounds.size`, does not run out. -/
@[specialize] def mergeAll {α : Type} [Inhabited α] (lt : α → α → Bool) (src dst : Array α)
    (bounds : Array Nat) : (fuel : Nat) → Array α
  | 0 => src
  | fuel + 1 =>
    if 2 < bounds.size then
      let (merged, bounds') := mergePass lt src bounds dst #[] 0
      mergeAll lt merged src bounds' fuel
    else src

/-- `a` sorted by `lt` (a strict order), stably: its runs merged pairwise
from `a` into a buffer and back. -/
@[specialize] def mergeSortBy {α : Type} [Inhabited α] (lt : α → α → Bool) (a : Array α) :
    Array α :=
  if a.size < 2 then a
  else
    let bounds := (runStartsFrom lt a #[0] 1).push a.size
    if bounds.size ≤ 2 then a else mergeAll lt a a bounds bounds.size

end LeanCFrontend.ArraySort
