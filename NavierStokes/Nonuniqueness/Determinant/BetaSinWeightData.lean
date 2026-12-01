/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable1806
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806
public import CAS.Numerics.SinWeightBounds
public import CAS.Numerics.SinWeightLowerBounds
public import CAS.Numerics.TrigTableQuadrature

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806 -- shake: keep
meta import CAS.Numerics.SinWeightBounds -- shake: keep
meta import CAS.Numerics.SinWeightLowerBounds -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Two-sided bounds of the sine weights at the `β` nodes

The sine-rule weights at the `1807` nodes `n π / 3612` are bounded above and below by natural
numbers over `1806 · 2^100`, computed from the stored cosines of `trigTableWords1806`
(`sinWeightUpper`, `sinWeightLower`) and stored in slots of `128` bits
(`betaWeightUpperLiteral`, `betaWeightLowerLiteral`). With the table error of
`trigTableWords1806`, every weight lies between the two computed bounds
(`quarterSinWeight_le_sinWeightUpper_betaCosWord`,
`le_quarterSinWeight_of_sinWeightLower_betaCosWord`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile

/-- The biased cosine word of `trigTableWords1806` at index `m` modulo `7224`. -/
def betaCosWord (m : ℕ) : ℕ := slot 64 (2 * (m % (4 * 1806))) trigTableLiteral1806

/-- The numerators of the upper weight bounds at the nodes `n ≤ 1806`, over `1806 · 2 ^ 100`,
computed with the cosine words read once into an array. -/
def betaWeightUpperLiteral : ℕ :=
  nat_literal% (let w := Array.ofFn (n := 4 * 1806) fun i ↦ slot 64 (2 * i.val) trigTableLiteral1806
    packSlots 128 1807 (sinWeightUpper 1806 100 fun m ↦ w[m % (4 * 1806)]!))

/-- The numerators of the lower weight bounds at the nodes `n ≤ 1806`, over `1806 · 2 ^ 100`,
computed with the cosine words read once into an array. -/
def betaWeightLowerLiteral : ℕ :=
  nat_literal% (let w := Array.ofFn (n := 4 * 1806) fun i ↦ slot 64 (2 * i.val) trigTableLiteral1806
    packSlots 128 1807 (sinWeightLower 1806 100 fun m ↦ w[m % (4 * 1806)]!))

/-- The stored upper bound at node `n`. -/
def betaWeightUpper (n : ℕ) : ℕ := slot 128 n betaWeightUpperLiteral

/-- The stored lower bound at node `n`. -/
def betaWeightLower (n : ℕ) : ℕ := slot 128 n betaWeightLowerLiteral

/-- The stored cosines of `trigTableWords1806` are within `2^-62` of the exact ones, so the
approximate weight is within `2 / (1806 · 2^62)` of the sine weight. -/
theorem abs_quarterSinWeight_sub_approx_betaCosWord (n : ℕ) :
    |quarterSinWeight 1806 n -
      quarterSinWeightApprox 1806 n (fun m ↦ ((betaCosWord m : ℝ) - 2 ^ 63) / 2 ^ 62)| ≤
        2 / (1806 * 2 ^ 62) := by
  have h := abs_quarterSinWeight_sub_pairedWordEntry_le (N := 1806) (p := 62) (by norm_num)
    trigTableWords1806_eq n
  convert h using 4
  · funext m
    rw [pairedWordEntry_trigTableWords1806, signedSlot, slotBias_succ, betaCosWord]
    push_cast
    norm_num

/-- Every sine-rule weight is at most its computed upper bound. -/
theorem quarterSinWeight_le_sinWeightUpper_betaCosWord (n : ℕ) :
    quarterSinWeight 1806 n ≤
      (sinWeightUpper 1806 100 betaCosWord n : ℝ) / (1806 * 2 ^ 100) := by
  apply quarterSinWeight_le_sinWeightUpper 1806 100 (by norm_num) (by norm_num)
  exact abs_quarterSinWeight_sub_approx_betaCosWord n

/-- Every sine-rule weight is at least its computed lower bound, when that bound is positive. -/
theorem le_quarterSinWeight_of_sinWeightLower_betaCosWord (n : ℕ)
    (hpos : 0 < sinWeightLower 1806 100 betaCosWord n) :
    (sinWeightLower 1806 100 betaCosWord n : ℝ) / (1806 * 2 ^ 100) ≤ quarterSinWeight 1806 n :=
  le_quarterSinWeight_of_sinWeightLower 1806 100 (by norm_num) (by norm_num) betaCosWord n
    (abs_quarterSinWeight_sub_approx_betaCosWord n) hpos

end NavierStokes.Nonuniqueness.Determinant
