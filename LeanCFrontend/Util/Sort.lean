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
but allocates an array at each leaf and each merge. `mergeSortBy` merges
bottom up between the array and one buffer, each updated in place,
specialised for its comparison. It is stable, so its result is the one
sorted order where elements that compare equal (neither less than the
other) keep their order.
-/

namespace LeanCFrontend.ArraySort

/-- `dst` with `dst[lo, hi)` the merge of `src[lo, mid)` and `src[mid, hi)`
(each sorted by `lt`), the first of two that compare equal taken first. -/
@[specialize] def mergeRuns {α : Type} [Inhabited α] (lt : α → α → Bool) (src dst : Array α)
    (lo mid hi : Nat) : Array α := Id.run do
  let mut dst := dst
  let mut i := lo
  let mut j := mid
  for k in [lo:hi] do
    if i < mid && (hi ≤ j || !lt src[j]! src[i]!) then
      dst := dst.set! k src[i]!
      i := i + 1
    else
      dst := dst.set! k src[j]!
      j := j + 1
  return dst

/-- `a` sorted by `lt` (a strict order), stably: by runs of 1, 2, 4, ...
merged pairwise from `a` into a buffer and back. -/
@[specialize] def mergeSortBy {α : Type} [Inhabited α] (lt : α → α → Bool) (a : Array α) :
    Array α := Id.run do
  let n := a.size
  if n < 2 then return a
  let mut src := a
  let mut dst := a
  let mut w := 1
  while w < n do
    let mut lo := 0
    while lo < n do
      let mid := min (lo + w) n
      let hi := min (lo + 2 * w) n
      dst := mergeRuns lt src dst lo mid hi
      lo := hi
    let t := src
    src := dst
    dst := t
    w := 2 * w
  return src

end LeanCFrontend.ArraySort
