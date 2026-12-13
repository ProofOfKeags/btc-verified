import Lean
import Mathlib.Data.UInt
/-!
  # Width-cast truncation inverses

  A recurring fact when serializing narrowed values: truncating a value to a
  smaller width and widening it back is the identity, *provided the value
  already fits in the smaller width*. This is the general shape behind the
  conversions in `CompactSize` (e.g. a `UInt64` count known to be below `2^16`
  round-trips through `UInt16`).

  The content is a single `BitVec`-level theorem (`setWidth_setWidth_eq_self`),
  proved once by `toNat`. Rather than restate it as one lemma per
  `(source, target)` integer-width pair — a quadratic pile — the `narrow_widen`
  tactic discharges any fixed-width roundtrip `x.toNarrow.toWide = x` by pushing
  the goal down to `BitVec` through Lean core's `int_toBitVec` simp set (which
  already supplies the per-pair `toBitVec`/order bridges) and closing with the
  one theorem. The only width-specific data left is the source type, which the
  tactic resolves by trying each in turn.

  `UInt*` power is `UInt*.pow`, so `(2 ^ k : UInt*).toNat` is not
  definitionally `2 ^ k`. The `toNat_two_pow*` lemmas prove that equality
  when the exponent is strictly below the bit width, and `narrow_widen` uses
  them.

  Checked claims:

  * `setWidth_setWidth_eq_self`: truncating a `BitVec` that already fits and
    widening back is the identity.
  * `toNat_two_pow`: `(2 ^ k : UInt64).toNat = 2 ^ k` when `k < 64`.
  * `toUInt16_toUInt32_eq_self`, `toUInt8_toUInt16_eq_self`,
    `toUInt8_toUInt32_eq_self`: the tactic discharges truncate-then-widen
    on `UInt32` and `UInt16` source widths (down to `UInt16`/`UInt8`).
-/

open Lean
open Lean.Elab.Tactic

namespace BtcVerified.Serialize

/-- Truncating `a : BitVec n` to `m` bits and widening back to `n` bits is the
identity whenever `a` already fits in `m` bits (`a.toNat < 2 ^ m`). -/
theorem setWidth_setWidth_eq_self {n m : Nat} {a : BitVec n} (h : a.toNat < 2 ^ m) :
    (a.setWidth m).setWidth n = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt a.isLt]

/-- Raising two to a power strictly below 64, as a `UInt64`, has `toNat` equal
to that same natural-number power. -/
theorem toNat_two_pow {k : Nat} (hk : k < 64) :
    (2 ^ k : UInt64).toNat = 2 ^ k := by
  rw [← UInt64.toNat_toBitVec, UInt64.toBitVec_pow, BitVec.toNat_pow, UInt64.toNat_toBitVec]
  rw [UInt64.toNat_ofNat_of_lt (by decide : 2 < UInt64.size)]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)

/-- Raising two to a power strictly below 32, as a `UInt32`, has `toNat` equal
to that same natural-number power. -/
theorem toNat_two_pow_uInt32 {k : Nat} (hk : k < 32) :
    (2 ^ k : UInt32).toNat = 2 ^ k := by
  rw [← UInt32.toNat_toBitVec, UInt32.toBitVec_pow, BitVec.toNat_pow, UInt32.toNat_toBitVec]
  rw [UInt32.toNat_ofNat_of_lt (by decide : 2 < UInt32.size)]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)

/-- Raising two to a power strictly below 16, as a `UInt16`, has `toNat` equal
to that same natural-number power. -/
theorem toNat_two_pow_uInt16 {k : Nat} (hk : k < 16) :
    (2 ^ k : UInt16).toNat = 2 ^ k := by
  rw [← UInt16.toNat_toBitVec, UInt16.toBitVec_pow, BitVec.toNat_pow, UInt16.toNat_toBitVec]
  rw [UInt16.toNat_ofNat_of_lt (by decide : 2 < UInt16.size)]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)

/-- Raising two to a power strictly below 8, as a `UInt8`, has `toNat` equal
to that same natural-number power. -/
theorem toNat_two_pow_uInt8 {k : Nat} (hk : k < 8) :
    (2 ^ k : UInt8).toNat = 2 ^ k := by
  rw [← UInt8.toNat_toBitVec, UInt8.toBitVec_pow, BitVec.toNat_pow, UInt8.toNat_toBitVec]
  rw [UInt8.toNat_ofNat_of_lt (by decide : 2 < UInt8.size)]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)

/-- If `x : UInt n` satisfies `x < 2^m` with `m < n`, then narrowing
to `UInt m` and widening back is the identity.
`int_toBitVec` is a simp attribute, not a declaration, so a quoted
constant splice fails. Lean 4.36 registers the Meta.SimpExtension
`int_toBitVec_meta` for that attribute; this tactic runs `simp` on
that extension, applies `setWidth_setWidth_eq_self`, and closes the
Nat bound with `toNat_two_pow*`. -/
syntax "narrow_widen " term : tactic

elab_rules : tactic
  | `(tactic| narrow_widen $h:term) => do
    let attr := mkIdent `int_toBitVec_meta
    evalTactic (← `(tactic|
      (simp only [$attr:ident]
       apply BtcVerified.Serialize.setWidth_setWidth_eq_self
       first
         | exact by
             simpa [BtcVerified.Serialize.toNat_two_pow] using
               UInt64.lt_iff_toNat_lt.mp $h
         | exact by
             simpa [BtcVerified.Serialize.toNat_two_pow_uInt32] using
               UInt32.lt_iff_toNat_lt.mp $h
         | exact by
             simpa [BtcVerified.Serialize.toNat_two_pow_uInt16] using
               UInt16.lt_iff_toNat_lt.mp $h
         | exact by
             simpa [BtcVerified.Serialize.toNat_two_pow_uInt8] using
               UInt8.lt_iff_toNat_lt.mp $h)))

/-- Truncating a `UInt32` already below `2 ^ 16` to `UInt16` and widening back
is the identity. -/
theorem toUInt16_toUInt32_eq_self {x : UInt32} (h : x < 2 ^ 16) :
    x.toUInt16.toUInt32 = x := by
  narrow_widen h

/-- Truncating a `UInt16` already below `2 ^ 8` to `UInt8` and widening back
is the identity. -/
theorem toUInt8_toUInt16_eq_self {x : UInt16} (h : x < 2 ^ 8) :
    x.toUInt8.toUInt16 = x := by
  narrow_widen h

/-- Truncating a `UInt32` already below `2 ^ 8` to `UInt8` and widening back
is the identity. -/
theorem toUInt8_toUInt32_eq_self {x : UInt32} (h : x < 2 ^ 8) :
    x.toUInt8.toUInt32 = x := by
  narrow_widen h

end BtcVerified.Serialize
