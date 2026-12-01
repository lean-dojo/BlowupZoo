/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedData
public import CAS.Numerics.SuffixSlots
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.RefinedDataRadial -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.RefinedDataSwirl -- shake: keep
meta import CAS.Numerics.Binary64Grid -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Suffix sums of the refined radial and swirl coefficients

Every radial and swirl word of the refined candidate is a multiple of `2 ^ -136` below `16` in
magnitude, so its grid numerator `refinedRadialNumerator m l` (`refinedSwirlNumerator m l`) is an
integer of at most `140` bits. The gradient certificate reads, for each angular index `l`, the
suffix sums `refinedRadialSuffix l n = ∑_{m ≥ n} refinedRadialNumerator m l` as one column of
`1209` biased slots, slot `r` holding the sum from `r - 3` on: radial columns in slots of `768`
bits and swirl columns in slots of `168` bits. The polar columns hold the suffix sums
`stencilSuffix (refinedRadialSuffix l) (r - 3)` of the polar stencil
`3 a_m + m a_(m-1) - (m + 1) a_(m+1)` in slots of `1216` bits (`refinedPolarSuffixColumn`). Each
width leaves room for the angular conversions computed from the columns. The columns are stored
in fifteen literals of ten columns each, computed from the words during elaboration.

The finite checks `refinedRadialSuffixBlockCheck` and `refinedRadialSuffixPaddingCheck` (and
their swirl versions) compare every word with two consecutive slots of its column; given them,
every slot is the suffix sum (`signedSlot_refinedRadialSuffixColumn`) and every coefficient of
the candidate is its numerator over `2 ^ 136` (`publishedCoefficient_refinedRadialWords_eq`).
`refinedPolarSuffixBlockCheck` and `refinedPolarSuffixPaddingCheck` compare every polar slot
with three radial slots (`signedSlot_refinedPolarSuffixColumn`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-! ### Numerators and suffix sums -/

/-- The grid numerator of the refined radial word `(m, l)` with `136` fractional bits, zero for
`m ≥ 1200`. -/
def refinedRadialNumerator (m l : ℕ) : ℤ :=
  if m < 1200 then decodeWordToGrid 136 (slot 64 l (refinedRadialWordRows.getNat m)) else 0

/-- The grid numerator of the refined swirl word `(m, l)` with `136` fractional bits, zero for
`m ≥ 1200`. -/
def refinedSwirlNumerator (m l : ℕ) : ℤ :=
  if m < 1200 then decodeWordToGrid 136 (slot 64 l (refinedSwirlWordRows.getNat m)) else 0

/-- `∑_{n ≤ m < 1200} refinedRadialNumerator m l`. -/
def refinedRadialSuffix (l n : ℕ) : ℤ := ∑ m ∈ Ico n 1200, refinedRadialNumerator m l

/-- `∑_{n ≤ m < 1200} refinedSwirlNumerator m l`. -/
def refinedSwirlSuffix (l n : ℕ) : ℤ := ∑ m ∈ Ico n 1200, refinedSwirlNumerator m l

/-- `4 σ k + k (σ (k - 1) - σ (k + 1))`: the suffix sums of the polar stencil
`3 y_m + m y_(m-1) - (m + 1) y_(m+1)` from the suffix sums `σ` of `y`. -/
def stencilSuffix {R : Type*} [CommRing R] (σ : ℕ → R) (k : ℕ) : R :=
  4 * σ k + k * (σ (k - 1) - σ (k + 1))

/-! ### Stored columns -/

/-- Packs, from the top slot down, the biased suffix sums `∑_{m ≥ r - 3} g m` of the slots
`r < n`, starting from the running sum `s` and the packed slots `acc` above. It only produces
the stored literals, which the finite checks verify. -/
def suffixColumnPackFrom (w : ℕ) (g : ℕ → ℤ) : ℕ → ℤ → ℕ → ℕ
  | 0, _, acc => acc
  | r + 1, s, acc =>
    suffixColumnPackFrom w g r (s + if 3 ≤ r then g (r - 3) else 0)
      ((acc <<< w) + ((slotBias w : ℤ) + (s + if 3 ≤ r then g (r - 3) else 0)).toNat)

/-- The column of the biased suffix sums of `g` in `n` slots of width `w`. -/
def suffixColumnPack (w n : ℕ) (g : ℕ → ℤ) : ℕ := suffixColumnPackFrom w g n 0 0

/-- The radial column `l` as computed from the words. -/
def refinedRadialSuffixValue (l : ℕ) : ℕ :=
  suffixColumnPack 768 1209 fun m ↦ refinedRadialNumerator m l

/-- The swirl column `l` as computed from the words. -/
def refinedSwirlSuffixValue (l : ℕ) : ℕ :=
  suffixColumnPack 168 1209 fun m ↦ refinedSwirlNumerator m l

/-- The column of the biased stencil suffix sums of `g` in `1209` slots of width `w`, slot `r`
holding `stencilSuffix` of the suffix sums of `g` at `r - 3`. It only produces the stored
literals. -/
def stencilColumnPack (w : ℕ) (g : ℕ → ℤ) : ℕ :=
  let s : Array ℤ := ((List.range 1200).foldr (fun m acc ↦ (g m + acc.headD 0) :: acc) []).toArray
  packSlots w 1209 fun r ↦ ((slotBias w : ℤ) + stencilSuffix (fun n ↦ s.getD n 0) (r - 3)).toNat

/-- The polar column `l` as computed from the words. -/
def refinedPolarSuffixValue (l : ℕ) : ℕ :=
  stencilColumnPack 1216 fun m ↦ refinedRadialNumerator m l

/-- The polar columns `10 k, …, 10 k + 9`. -/
def refinedPolarSuffixChunkValue (k : ℕ) : ℕ :=
  packSlots (1216 * 1209) 10 fun c ↦ refinedPolarSuffixValue (10 * k + c)

/-- The radial columns `10 k, …, 10 k + 9`. -/
def refinedRadialSuffixChunkValue (k : ℕ) : ℕ :=
  packSlots (768 * 1209) 10 fun c ↦ refinedRadialSuffixValue (10 * k + c)

/-- The swirl columns `10 k, …, 10 k + 9`. -/
def refinedSwirlSuffixChunkValue (k : ℕ) : ℕ :=
  packSlots (168 * 1209) 10 fun c ↦ refinedSwirlSuffixValue (10 * k + c)

/-- The radial columns `0, …, 9` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral0 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 0)

/-- The radial columns `10, …, 19` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral1 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 1)

/-- The radial columns `20, …, 29` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral2 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 2)

/-- The radial columns `30, …, 39` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral3 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 3)

/-- The radial columns `40, …, 49` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral4 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 4)

/-- The radial columns `50, …, 59` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral5 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 5)

/-- The radial columns `60, …, 69` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral6 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 6)

/-- The radial columns `70, …, 79` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral7 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 7)

/-- The radial columns `80, …, 89` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral8 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 8)

/-- The radial columns `90, …, 99` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral9 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 9)

/-- The radial columns `100, …, 109` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral10 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 10)

/-- The radial columns `110, …, 119` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral11 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 11)

/-- The radial columns `120, …, 129` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral12 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 12)

/-- The radial columns `130, …, 139` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral13 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 13)

/-- The radial columns `140, …, 149` as a literal, computed from the words during elaboration. -/
def refinedRadialSuffixLiteral14 : ℕ := nat_literal% (refinedRadialSuffixChunkValue 14)

/-- The swirl columns `0, …, 9` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral0 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 0)

/-- The swirl columns `10, …, 19` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral1 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 1)

/-- The swirl columns `20, …, 29` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral2 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 2)

/-- The swirl columns `30, …, 39` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral3 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 3)

/-- The swirl columns `40, …, 49` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral4 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 4)

/-- The swirl columns `50, …, 59` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral5 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 5)

/-- The swirl columns `60, …, 69` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral6 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 6)

/-- The swirl columns `70, …, 79` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral7 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 7)

/-- The swirl columns `80, …, 89` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral8 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 8)

/-- The swirl columns `90, …, 99` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral9 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 9)

/-- The swirl columns `100, …, 109` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral10 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 10)

/-- The swirl columns `110, …, 119` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral11 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 11)

/-- The swirl columns `120, …, 129` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral12 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 12)

/-- The swirl columns `130, …, 139` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral13 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 13)

/-- The swirl columns `140, …, 149` as a literal, computed from the words during elaboration. -/
def refinedSwirlSuffixLiteral14 : ℕ := nat_literal% (refinedSwirlSuffixChunkValue 14)

/-- The polar columns `0, …, 9` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral0 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 0)

/-- The polar columns `10, …, 19` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral1 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 1)

/-- The polar columns `20, …, 29` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral2 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 2)

/-- The polar columns `30, …, 39` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral3 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 3)

/-- The polar columns `40, …, 49` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral4 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 4)

/-- The polar columns `50, …, 59` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral5 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 5)

/-- The polar columns `60, …, 69` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral6 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 6)

/-- The polar columns `70, …, 79` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral7 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 7)

/-- The polar columns `80, …, 89` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral8 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 8)

/-- The polar columns `90, …, 99` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral9 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 9)

/-- The polar columns `100, …, 109` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral10 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 10)

/-- The polar columns `110, …, 119` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral11 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 11)

/-- The polar columns `120, …, 129` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral12 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 12)

/-- The polar columns `130, …, 139` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral13 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 13)

/-- The polar columns `140, …, 149` as a literal, computed from the words during elaboration. -/
def refinedPolarSuffixLiteral14 : ℕ := nat_literal% (refinedPolarSuffixChunkValue 14)

/-- The stored literal of the polar columns `10 k, …, 10 k + 9`. -/
def refinedPolarSuffixChunk (k : ℕ) : ℕ :=
  [refinedPolarSuffixLiteral0, refinedPolarSuffixLiteral1,
    refinedPolarSuffixLiteral2, refinedPolarSuffixLiteral3,
    refinedPolarSuffixLiteral4, refinedPolarSuffixLiteral5,
    refinedPolarSuffixLiteral6, refinedPolarSuffixLiteral7,
    refinedPolarSuffixLiteral8, refinedPolarSuffixLiteral9,
    refinedPolarSuffixLiteral10, refinedPolarSuffixLiteral11,
    refinedPolarSuffixLiteral12, refinedPolarSuffixLiteral13,
    refinedPolarSuffixLiteral14].getD k 0

/-- The stored literal of the radial columns `10 k, …, 10 k + 9`. -/
def refinedRadialSuffixChunk (k : ℕ) : ℕ :=
  [refinedRadialSuffixLiteral0, refinedRadialSuffixLiteral1,
    refinedRadialSuffixLiteral2, refinedRadialSuffixLiteral3,
    refinedRadialSuffixLiteral4, refinedRadialSuffixLiteral5,
    refinedRadialSuffixLiteral6, refinedRadialSuffixLiteral7,
    refinedRadialSuffixLiteral8, refinedRadialSuffixLiteral9,
    refinedRadialSuffixLiteral10, refinedRadialSuffixLiteral11,
    refinedRadialSuffixLiteral12, refinedRadialSuffixLiteral13,
    refinedRadialSuffixLiteral14].getD k 0

/-- The stored literal of the swirl columns `10 k, …, 10 k + 9`. -/
def refinedSwirlSuffixChunk (k : ℕ) : ℕ :=
  [refinedSwirlSuffixLiteral0, refinedSwirlSuffixLiteral1,
    refinedSwirlSuffixLiteral2, refinedSwirlSuffixLiteral3,
    refinedSwirlSuffixLiteral4, refinedSwirlSuffixLiteral5,
    refinedSwirlSuffixLiteral6, refinedSwirlSuffixLiteral7,
    refinedSwirlSuffixLiteral8, refinedSwirlSuffixLiteral9,
    refinedSwirlSuffixLiteral10, refinedSwirlSuffixLiteral11,
    refinedSwirlSuffixLiteral12, refinedSwirlSuffixLiteral13,
    refinedSwirlSuffixLiteral14].getD k 0

/-- The stored radial column `l`: slot `r` is `refinedRadialSuffix l (r - 3)` plus the bias. -/
def refinedRadialSuffixColumn (l : ℕ) : ℕ :=
  slot (768 * 1209) (l % 10) (refinedRadialSuffixChunk (l / 10))

/-- The stored polar column `l`: slot `r` is `stencilSuffix (refinedRadialSuffix l) (r - 3)` plus
the bias. -/
def refinedPolarSuffixColumn (l : ℕ) : ℕ :=
  slot (1216 * 1209) (l % 10) (refinedPolarSuffixChunk (l / 10))

/-- The stored swirl column `l`: slot `r` is `refinedSwirlSuffix l (r - 3)` plus the bias. -/
def refinedSwirlSuffixColumn (l : ℕ) : ℕ :=
  slot (168 * 1209) (l % 10) (refinedSwirlSuffixChunk (l / 10))

/-! ### Checks -/

/-- The words of the radial rows `64 b, …, 64 b + 63` against the stored columns. -/
def refinedRadialSuffixBlockCheck (b : ℕ) : Bool :=
  suffixBlockCheck 768 136 (2 ^ 140) 1200 150 refinedRadialSuffixColumn
    refinedRadialWordRows.getNat b

/-- The words of the swirl rows `64 b, …, 64 b + 63` against the stored columns. -/
def refinedSwirlSuffixBlockCheck (b : ℕ) : Bool :=
  suffixBlockCheck 168 136 (2 ^ 140) 1200 150 refinedSwirlSuffixColumn
    refinedSwirlWordRows.getNat b

/-- The padding slots of the stored radial column `l`. -/
def refinedRadialSuffixPaddingCheck (l : ℕ) : Bool :=
  suffixPaddingCheck 768 1200 (refinedRadialSuffixColumn l)

/-- The padding slots of the stored swirl column `l`. -/
def refinedSwirlSuffixPaddingCheck (l : ℕ) : Bool :=
  suffixPaddingCheck 168 1200 (refinedSwirlSuffixColumn l)

/-- The polar slot `r` against the radial slots `r - 1, r, r + 1` (read as `rm, r0, rp`): the
signed values satisfy `p = 4 a_r + (r - 3) (a_(r-1) - a_(r+1))`, in natural numbers. -/
def polarStencilSlotCheck (r p rm r0 rp : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add p (Nat.mul 4 (slotBias 768))) (Nat.mul (Nat.sub r 3) rp))
    (Nat.add (Nat.add (slotBias 1216) (Nat.mul 4 r0)) (Nat.mul (Nat.sub r 3) rm))

/-- The polar slots `64 b + 1, …, 64 b + 64` (below `1208`) of every column against the radial
slots `64 b, …, 64 b + 65`. -/
def refinedPolarSuffixBlockCheck (b : ℕ) : Bool :=
  natAll 150 fun l ↦
    let wp := slotWindow 1216 (64 * b + 1) 64 (refinedPolarSuffixColumn l)
    let wr := slotWindow 768 (64 * b) 66 (refinedRadialSuffixColumn l)
    natAll 64 fun k ↦
      Nat.ble 1208 (64 * b + k + 1) ||
        polarStencilSlotCheck (64 * b + k + 1) (slot 1216 k wp) (slot 768 k wr)
          (slot 768 (k + 1) wr) (slot 768 (k + 2) wr)

/-- The polar slot `0` repeats slot `1`, and slot `1208` is zero. -/
def refinedPolarSuffixPaddingCheck (l : ℕ) : Bool :=
  Nat.beq (slot 1216 0 (refinedPolarSuffixColumn l)) (slot 1216 1 (refinedPolarSuffixColumn l)) &&
    Nat.beq (slot 1216 1208 (refinedPolarSuffixColumn l)) (slotBias 1216)

/-! ### Consequences of the checks -/

section Checked

variable (hR : ∀ b < 19, refinedRadialSuffixBlockCheck b = true)
  (hRp : ∀ l < 150, refinedRadialSuffixPaddingCheck l = true)
  (hS : ∀ b < 19, refinedSwirlSuffixBlockCheck b = true)
  (hSp : ∀ l < 150, refinedSwirlSuffixPaddingCheck l = true)

include hR hRp in
/-- Given all 19 radial word checks and all 150 padding checks, signed slot `r ≤ 1208` of the
768-bit column `l < 150` equals the suffix numerator at natural index `r - 3`. -/
theorem signedSlot_refinedRadialSuffixColumn {l r : ℕ} (hl : l < 150) (hr : r ≤ 1208) :
    signedSlot 768 r (refinedRadialSuffixColumn l) = refinedRadialSuffix l (r - 3) := by
  rw [signedSlot_eq_sum_of_suffixChecks hR hRp hl hr, refinedRadialSuffix]
  rfl

include hS hSp in
/-- Given all 19 swirl word checks and all 150 padding checks, signed slot `r ≤ 1208` of the
168-bit column `l < 150` equals the suffix numerator at natural index `r - 3`. -/
theorem signedSlot_refinedSwirlSuffixColumn {l r : ℕ} (hl : l < 150) (hr : r ≤ 1208) :
    signedSlot 168 r (refinedSwirlSuffixColumn l) = refinedSwirlSuffix l (r - 3) := by
  rw [signedSlot_eq_sum_of_suffixChecks hS hSp hl hr, refinedSwirlSuffix]
  rfl

include hR hRp in
/-- Given the radial word and padding checks and the polar stencil and padding checks, the
1216-bit signed slot `r ≤ 1208` of column `l < 150` equals the polar stencil suffix at natural
index `r - 3`, including both padding endpoints. -/
theorem signedSlot_refinedPolarSuffixColumn
    (hP : ∀ b < 19, refinedPolarSuffixBlockCheck b = true)
    (hPp : ∀ l < 150, refinedPolarSuffixPaddingCheck l = true) {l r : ℕ} (hl : l < 150)
    (hr : r ≤ 1208) :
    signedSlot 1216 r (refinedPolarSuffixColumn l) =
      stencilSuffix (refinedRadialSuffix l) (r - 3) := by
  have hrad : ∀ r' ≤ 1208, signedSlot 768 r' (refinedRadialSuffixColumn l) =
      refinedRadialSuffix l (r' - 3) := fun r' hr' ↦
    signedSlot_refinedRadialSuffixColumn hR hRp hl hr'
  have hpad := hPp l hl
  simp only [refinedPolarSuffixPaddingCheck, Bool.and_eq_true] at hpad
  have hzero : ∀ n, 1200 ≤ n → refinedRadialSuffix l n = 0 := fun n hn ↦ by
    rw [refinedRadialSuffix, Ico_eq_empty_of_le hn, sum_empty]
  -- the slots `1 ≤ r ≤ 1207`
  have hmid : ∀ r, 1 ≤ r → r ≤ 1207 → signedSlot 1216 r (refinedPolarSuffixColumn l) =
      stencilSuffix (refinedRadialSuffix l) (r - 3) := by
    intro r h1 h2
    have hb := natAll_spec (natAll_spec (hP ((r - 1) / 64) (by omega)) hl)
      (Nat.mod_lt (r - 1) (by norm_num : 0 < 64))
    have hk : 64 * ((r - 1) / 64) + (r - 1) % 64 + 1 = r := by omega
    rw [hk, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    · have hc := Nat.eq_of_beq_eq_true hb
      rw [slot_slotWindow (by omega), slot_slotWindow (by omega), slot_slotWindow (by omega),
        slot_slotWindow (by omega)] at hc
      have e1 : (r - 1) % 64 + (64 * ((r - 1) / 64) + 1) = r := by omega
      have e2 : (r - 1) % 64 + 64 * ((r - 1) / 64) = r - 1 := by omega
      have e3 : (r - 1) % 64 + 1 + 64 * ((r - 1) / 64) = r := by omega
      have e4 : (r - 1) % 64 + 2 + 64 * ((r - 1) / 64) = r + 1 := by omega
      rw [e1, e2, e3, e4] at hc
      have hz : (signedSlot 1216 r (refinedPolarSuffixColumn l)) =
          4 * signedSlot 768 r (refinedRadialSuffixColumn l) + ((r - 3 : ℕ) : ℤ) *
            (signedSlot 768 (r - 1) (refinedRadialSuffixColumn l) -
              signedSlot 768 (r + 1) (refinedRadialSuffixColumn l)) := by
        simp only [signedSlot]
        have := congrArg (fun n : ℕ ↦ (n : ℤ)) hc
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at this
        push_cast at this
        linear_combination this
      rw [hz, hrad r (by omega), hrad (r - 1) (by omega), hrad (r + 1) (by omega), stencilSuffix]
      rcases Nat.lt_or_ge r 3 with h3 | h3
      · rw [show r - 3 = 0 by omega]
        simp
      · rw [show r - 1 - 3 = r - 3 - 1 by omega, show r + 1 - 3 = r - 3 + 1 by omega]
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    rw [signedSlot, Nat.eq_of_beq_eq_true hpad.1, ← signedSlot, hmid 1 le_rfl (by norm_num)]
  · rcases Nat.lt_or_ge r 1208 with h1 | h1
    · exact hmid r h0 (by omega)
    · have : r = 1208 := by omega
      subst this
      rw [signedSlot, Nat.eq_of_beq_eq_true hpad.2, sub_self, stencilSuffix,
        hzero _ (by norm_num), hzero _ (by norm_num), hzero _ (by norm_num)]
      simp

include hR in
/-- The 19 radial block checks bound every grid numerator in column `l < 150` by `2^140` in
absolute value. Rows `m ≥ 1200` have numerator zero by definition. -/
theorem natAbs_refinedRadialNumerator_le (m : ℕ) {l : ℕ} (hl : l < 150) :
    (refinedRadialNumerator m l).natAbs ≤ 2 ^ 140 := by
  unfold refinedRadialNumerator
  split_ifs with hm
  · exact natAbs_decodeWordToGrid_le_of_suffixChecks hR hm hl
  · simp

include hS in
/-- The 19 swirl block checks bound every grid numerator in column `l < 150` by `2^140` in
absolute value. Rows `m ≥ 1200` have numerator zero by definition. -/
theorem natAbs_refinedSwirlNumerator_le (m : ℕ) {l : ℕ} (hl : l < 150) :
    (refinedSwirlNumerator m l).natAbs ≤ 2 ^ 140 := by
  unfold refinedSwirlNumerator
  split_ifs with hm
  · exact natAbs_decodeWordToGrid_le_of_suffixChecks hS hm hl
  · simp

include hR in
/-- The radial block checks identify the rational coefficient of every word `m < 1200`, `l < 150`
with its signed grid numerator divided by `2^136`. -/
theorem publishedCoefficient_refinedRadialWords_eq (m : Fin 1200) (l : Fin 150) :
    publishedCoefficient refinedRadialWords m l = (refinedRadialNumerator m l : ℚ) / 2 ^ 136 := by
  rw [publishedCoefficient, Binary64WordTree.value, refinedRadialWords_get,
    ← Binary64WordTree.getNat_eq_get, binary64DyadicValue_eq_of_suffixChecks hR m.isLt l.isLt,
    refinedRadialNumerator, ite_eq_left m.isLt]

include hS in
/-- The swirl block checks identify the rational coefficient of every word `m < 1200`, `l < 150`
with its signed grid numerator divided by `2^136`. -/
theorem publishedCoefficient_refinedSwirlWords_eq (m : Fin 1200) (l : Fin 150) :
    publishedCoefficient refinedSwirlWords m l = (refinedSwirlNumerator m l : ℚ) / 2 ^ 136 := by
  rw [publishedCoefficient, Binary64WordTree.value, refinedSwirlWords_get,
    ← Binary64WordTree.getNat_eq_get, binary64DyadicValue_eq_of_suffixChecks hS m.isLt l.isLt,
    refinedSwirlNumerator, ite_eq_left m.isLt]

end Checked

end NavierStokes.SpectralProfile
