/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramSectors
public import NavierStokes.Nonuniqueness.Ball.QGram.QData
public import CAS.Numerics.PackedSpread

/-!
# The kernel at the nodes of the Gram rule

`oddOut p i` and `evenOut p i` are the outputs of the Gram kernel at node `i` of panel `p` of the
rule with `40` panels, `s = gramNodeU p i / gramNodeV 40 i`, with the node rows of the radial
values, the entry rows `gramQRows qMatLit`, the moment row `gramMomentZ` and the caps `2 ^ 57`,
`12 · 2 ^ 52`.

The weighted sums of the pairs over the nodes use the integer weights
`gramNodeWeight p i ≈ 2 ^ 64 · (32 / 40 / 2) · wᵢ · r²`, `r = 32 s` (`abs_gramNodeWeight_sub_le`:
within `2 ^ (-65)` after the division by `2 ^ 64`), and the pair slots of an output widened to
slots of `256` bits (`pairsWide`, `pairsWide_eq`), so that the sums of the products fit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- The moment row of the kernel from its literal. -/
def gramMomentZ : ℤ := Int.sub (momentLit : ℤ) (zBias 128 1597)

/-- Subtracting the common 128-bit bias from the stored moment literal gives the exact signed
packing of all 1,597 fixed 48-bit moment numerators. -/
theorem gramMomentZ_eq : gramMomentZ = zPack 128 1597 momentFixed48 := by
  unfold gramMomentZ
  rw [Int.Internal.Linear.sub_fold, momentLit_eq, Int.add_def, add_sub_cancel_right, momentRowZ,
    zSum_eq]
  unfold zPack
  exact sum_congr rfl fun r _ ↦ by rw [zUp_eq]

/-- The kernel at node `i` of panel `p`, odd sector. -/
def oddOut (p i : ℕ) : ℕ :=
  gramNodeOut oddGramData (gramQRows qMatLit (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
    (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260)) (2 ^ 57)
    (12 * 2 ^ 52)

/-- The kernel at node `i` of panel `p`, even sector. -/
def evenOut (p i : ℕ) : ℕ :=
  gramNodeOut evenGramData (gramQRows qMatLit (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
    (evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257)) (2 ^ 57)
    (12 * 2 ^ 52)

/-- The integer weight of node `i` of panel `p`: `2 ^ 64 · (2 / 5) · wᵢ · r²` with
`r = 32 u / v`, rounded half up. -/
def gramNodeWeight (p i : ℕ) : ℕ :=
  let w := radialRuleWeights.getD i 0
  let u := gramNodeU p i
  let v := gramNodeV 40 i
  Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.pow 2 76) w.num.toNat) (Nat.mul u u))
    (Nat.mul (Nat.mul 5 w.den) (Nat.mul v v))) (Nat.mul (Nat.mul 10 w.den) (Nat.mul v v))

/-- The pair slots `0, …, n - 1` (width `128`, biased) of an output at the slots of width `256`,
as a signed row. -/
def pairsWide (n out : ℕ) : ℤ :=
  Int.sub (Int.ofNat (spread 128 256 10 (Nat.land out (slotMask (Nat.mul 128 n)))))
    (Int.ofNat (constSlots 256 n (Nat.pow 2 127)))

/-- Widening at most 1,024 output digits from 128 to 256 bits and removing their original bias gives
the signed packing of the decoded pair values. Higher output data are masked away. -/
theorem pairsWide_eq {n : ℕ} (hn : n ≤ 1024) (out : ℕ) :
    pairsWide n out = zPack 256 n fun j ↦ signedSlot 128 j out := by
  have hmask : Nat.land out (slotMask (Nat.mul 128 n)) =
      packSlots 128 1024 fun k ↦ if k < n then slot 128 k out else 0 := by
    have h1 : Nat.land out (slotMask (Nat.mul 128 n)) = out % 2 ^ (128 * n) := by
      change out &&& slotMask (128 * n) = _
      rw [slotMask_eq, Nat.and_two_pow_sub_one_eq_mod]
    rw [h1, packSlots_of_zero hn (fun q hq _ ↦ by rw [ite_eq_right (by omega)])]
    rw [← packSlots_slot (w := 128) (n := n) (Nat.mod_lt _ (by positivity))]
    refine packSlots_congr fun k hk ↦ ?_
    rw [ite_eq_left hk, slot_mod_two_pow hk]
  have hsp : spread 128 256 10 (Nat.land out (slotMask (Nat.mul 128 n))) =
      packSlots 256 n fun k ↦ slot 128 k out := by
    rw [hmask, show (1024 : ℕ) = 2 ^ 10 from rfl,
      spread_packSlots (by norm_num) (fun k ↦ by
        split_ifs
        · exact slot_lt _ _ _
        · positivity),
      packSlots_of_zero (n := n) (by norm_num; omega)
        (fun q hq _ ↦ by rw [ite_eq_right (by omega)])]
    exact packSlots_congr fun k hk ↦ by rw [ite_eq_left hk]
  unfold pairsWide
  rw [hsp, constSlots_eq (by norm_num)]
  simp only [Int.Internal.Linear.sub_fold, Int.ofNat_eq_natCast, packSlots_eq_sum, Nat.pow_eq]
  push_cast
  rw [zPack, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold signedSlot
  rw [show slotBias 128 = 2 ^ 127 from slotBias_succ 127]
  push_cast
  ring

/-- The weights are within `2 ^ (-65)` of `(32 / 40 / 2) wᵢ r²` after the division by
`2 ^ 64`. -/
theorem abs_gramNodeWeight_sub_le (p i : ℕ) (hi : i < 32) :
    |(gramNodeWeight p i : ℝ) / 2 ^ 64 - 32 / 40 / 2 * (radialRule.weight ⟨i, hi⟩ : ℝ) *
      (32 * gramNodeU p i / gramNodeV 40 i) ^ 2| ≤ 1 / 2 ^ 65 := by
  have hwq : radialRule.weight ⟨i, hi⟩ = radialRuleWeights.getD i 0 := rfl
  have hpos : 0 < radialRuleWeights.getD i 0 := hwq ▸ radialRule_weight_pos ⟨i, hi⟩
  set w := radialRuleWeights.getD i 0 with hw
  have hnum : 0 < w.num := Rat.num_pos.mpr hpos
  have hden : 0 < w.den := w.den_pos
  have hwR : (radialRule.weight ⟨i, hi⟩ : ℝ) = (w.num.toNat : ℝ) / w.den := by
    rw [hwq, Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
  set u := gramNodeU p i with hu
  set v := gramNodeV 40 i with hv
  have hv0 : 0 < v := by
    rw [hv]; unfold gramNodeV; have := (radialRuleNodes.getD i 0).den_pos; positivity
  set A := w.num.toNat with hA
  set B := w.den with hB
  set D := 10 * B * (v * v) with hD
  have hD0 : 0 < D := by positivity
  set X := 2 ^ 76 * A * (u * u) with hX
  have hc : gramNodeWeight p i = (X + 5 * B * (v * v)) / D := by
    have hdiv (a b : ℕ) : Nat.div a b = a / b := rfl
    unfold gramNodeWeight
    simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, hdiv]
    rw [← hw, ← hu, ← hv, ← hA, ← hB]
  have h2 : 2 * (5 * B * (v * v)) = D := by rw [hD]; ring
  have hlo := Nat.div_mul_le_self (X + 5 * B * (v * v)) D
  have hhi := Nat.lt_mul_div_succ (X + 5 * B * (v * v)) hD0
  rw [← hc] at hlo hhi
  set c := gramNodeWeight p i
  have hloR : (c : ℝ) * D ≤ X + 5 * B * (v * v) := by exact_mod_cast hlo
  have hhiR : (X : ℝ) + 5 * B * (v * v) < D * (c + 1) := by exact_mod_cast hhi
  have hD0R : (0 : ℝ) < D := by exact_mod_cast hD0
  have hv0R : (0 : ℝ) < v := by exact_mod_cast hv0
  have hB0R : (0 : ℝ) < B := by exact_mod_cast hden
  have key : (32 / 40 / 2 : ℝ) * ((A : ℝ) / B) * (32 * u / v) ^ 2 = X / D / 2 ^ 64 := by
    rw [hX, hD]
    push_cast
    field_simp
    ring
  rw [hwR, key]
  have h2R : (2 : ℝ) * (5 * B * (v * v)) = D := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · rw [← sub_nonneg]
    have : (c : ℝ) / 2 ^ 64 - X / D / 2 ^ 64 + 1 / 2 ^ 65 =
        ((c : ℝ) * D - X + D / 2) / (D * 2 ^ 64) := by field_simp
    rw [sub_neg_eq_add, this]
    apply div_nonneg _ (by positivity)
    nlinarith
  · have : 1 / 2 ^ 65 - ((c : ℝ) / 2 ^ 64 - X / D / 2 ^ 64) =
        ((X : ℝ) - c * D + D / 2) / (D * 2 ^ 64) := by field_simp; ring
    rw [← sub_nonneg, this]
    apply div_nonneg _ (by positivity)
    nlinarith

/-- The weighted pair rows of the `32` nodes of panel `p`, odd sector. -/
def oddPanelSum (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide 650 (oddOut p i)

/-- The weighted pair rows of the `32` nodes of panel `p`, even sector. -/
def evenPanelSum (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide 380 (evenOut p i)

end NavierStokes.Nonuniqueness.Ball
