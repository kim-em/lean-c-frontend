/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# SHA-256

SHA-256 (FIPS 180-4) of a byte array, in pure Lean, so that the pure entry
points and the IO ones (`LeanCFrontend.Pinned`) compute the same digests with
no dependency. Used for the file hashes of a pinned environment's record.
It has no `while` loop and no well-founded recursion, so the kernel
computes it too: a consumer decides by kernel reduction that the manifest
an `include_c` value freezes has the digest its record names (#463).
-/

namespace LeanCFrontend.Sha256

/-- The round constants (FIPS 180-4, 4.2.2). -/
private def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight words of a hash value, or of the working variables. -/
private structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- The initial hash value (FIPS 180-4, 5.3.3). -/
private def h0 : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[inline] private def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

@[inline] private def σ0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
@[inline] private def σ1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- The big-endian word at byte `off` of `m` (a byte past its end is 0). -/
@[inline] private def word (m : ByteArray) (off : Nat) : UInt32 :=
  (m.get! off).toUInt32 <<< 24 ||| (m.get! (off + 1)).toUInt32 <<< 16 |||
    (m.get! (off + 2)).toUInt32 <<< 8 ||| (m.get! (off + 3)).toUInt32

/-- The rounds from `i` on (FIPS 180-4, 6.2.2, steps 1 to 3), with the
working variables `a` to `h` and the 16 words of the message schedule from
word `i` on, `w0` to `w15`; each round also computes the word 16 after its
own (6.2.2, step 1). The words are arguments, not an array, so that the
compiled code keeps them unboxed and allocates nothing. -/
private def rounds (i : Nat) (a b c d e f g h : UInt32)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : State :=
  -- Structural recursion on the rounds left (`64 - i`), not well-founded
  -- recursion, so that the kernel unfolds it directly (#463).
  go (64 - i) i a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
where
  go : (n i : Nat) → (a b c d e f g h : UInt32) →
      (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) → State
  | 0, _, a, b, c, d, e, f, g, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨a, b, c, d, e, f, g, h⟩
  | n + 1, i, a, b, c, d, e, f, g, h, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 =>
    let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ (~~~e &&& g)
    let t1 := h + S1 + ch + k[i]! + w0
    let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let w16 := σ1 w14 + w9 + σ0 w1 + w0
    go n (i + 1) (t1 + S0 + maj) a b c (d + t1) e f g
      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16

/-- Process the 64-byte block of `m` at `off` (FIPS 180-4, 6.2.2). -/
private def block (m : ByteArray) (off : Nat) (s : State) : State :=
  let r := rounds 0 s.a s.b s.c s.d s.e s.f s.g s.h
    (word m off) (word m (off + 4)) (word m (off + 8)) (word m (off + 12))
    (word m (off + 16)) (word m (off + 20)) (word m (off + 24)) (word m (off + 28))
    (word m (off + 32)) (word m (off + 36)) (word m (off + 40)) (word m (off + 44))
    (word m (off + 48)) (word m (off + 52)) (word m (off + 56)) (word m (off + 60))
  ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩

/-- The SHA-256 digest of `msg`, 32 bytes. The whole blocks are read from
`msg` itself; only the last, padded ones are copied: the rest of the bytes,
`0x80`, zeros, and the length in bits as a 64-bit big-endian number, to a
multiple of 64 bytes (FIPS 180-4, 5.1.1). -/
def digest (msg : ByteArray) : ByteArray := Id.run do
  let n := msg.size
  let full := n / 64
  let mut s := h0
  for i in [0:full] do
    s := block msg (64 * i) s
  let mut t := (msg.extract (64 * full) n).push 0x80
  -- The zeros that bring `t`, of `n % 64 + 1` bytes, to 56 modulo 64: a
  -- bounded loop rather than a `while`, which the kernel cannot unfold
  -- (#463).
  for _ in [0:(119 - n % 64) % 64] do t := t.push 0
  let bits := n * 8
  for i in [0:8] do
    t := t.push ((bits >>> (8 * (7 - i))) % 256).toUInt8
  for i in [0:t.size / 64] do
    s := block t (64 * i) s
  let mut out := ByteArray.empty
  for x in [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h] do
    for j in [0:4] do
      out := out.push ((x >>> (8 * (3 - j)).toUInt32) &&& 0xff).toUInt8
  return out

/-- Lower-case hexadecimal. -/
def hex (b : ByteArray) : String := Id.run do
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  let mut s := ""
  for x in b do
    s := (s.push (d (x.toNat / 16))).push (d (x.toNat % 16))
  return s

/-- The SHA-256 digest of `msg`, as 64 lower-case hexadecimal digits. -/
def hexDigest (msg : ByteArray) : String := hex (digest msg)

end LeanCFrontend.Sha256
