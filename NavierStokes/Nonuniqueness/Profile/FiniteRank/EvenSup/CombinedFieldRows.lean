/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck20
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck21
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck22
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck23
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck24
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck25
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedCheck26
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Fields

/-!
# The data rows of the combined even fields

The stored rows of the combined fields are the combinations of the rows of the fields
(`supRow_eq_*`), hence `FieldRows` of every combined field (`fieldRows_combinedEvenField`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

set_option maxRecDepth 100000 in
/-- All entries of the 19 by 19 integer coordinate matrix `supZ` have absolute value at most `2^43`.
-/
theorem supZ_check : natAll 19 (fun k ↦ natAll 19 fun j ↦ decide (|supZ k j| ≤ 2 ^ 43)) =
    true := by
  decide +kernel

/-- A passing batch equality check identifies every stored row with its coordinate combination for
`k < 19` and `m0 ≤ m < m0 + cnt`. -/
theorem supRow_eq_of_check {A m0 cnt : ℕ} (h : natAll 19 (fun k ↦ natAll cnt (fun i ↦
    Nat.beq (supRow k A (m0 + i)) (supCombinedRow k A (m0 + i)))) = true) {k m : ℕ}
    (hk : k < 19) (hm0 : m0 ≤ m) (hm : m < m0 + cnt) :
    supRow k A m = supCombinedRow k A m := by
  have h' := natAll_spec (natAll_spec h hk) (j := m - m0) (by omega)
  rw [show m0 + (m - m0) = m by omega] at h'
  exact Nat.eq_of_beq_eq_true h'

/-- For `k < 19` and `m < 300`, the stored radial row is the coordinate combination
`supCombinedRow k 0 m`. -/
theorem supRow_eq_rad {k m : ℕ} (hk : k < 19) (hm : m < 300) :
    supRow k 0 m = supCombinedRow k 0 m := by
  rcases (by omega : (0 ≤ m ∧ m < 48) ∨ (48 ≤ m ∧ m < 96) ∨ (96 ≤ m ∧ m < 144) ∨ (144 ≤ m ∧ m < 192)
      ∨ (192 ≤ m ∧ m < 240) ∨ (240 ≤ m ∧ m < 288) ∨ (288 ≤ m ∧ m < 300)) with h | h | h | h | h | h
      | h
  · exact supRow_eq_of_check supRows00_check hk h.1 h.2
  · exact supRow_eq_of_check supRows01_check hk h.1 h.2
  · exact supRow_eq_of_check supRows02_check hk h.1 h.2
  · exact supRow_eq_of_check supRows03_check hk h.1 h.2
  · exact supRow_eq_of_check supRows04_check hk h.1 h.2
  · exact supRow_eq_of_check supRows05_check hk h.1 h.2
  · exact supRow_eq_of_check supRows06_check hk h.1 h.2

/-- For `k < 19` and `m < 301`, the stored overwritten polar row is the coordinate combination
`supCombinedRow k 1 m`. -/
theorem supRow_eq_pol {k m : ℕ} (hk : k < 19) (hm : m < 301) :
    supRow k 1 m = supCombinedRow k 1 m := by
  rcases (by omega : (0 ≤ m ∧ m < 48) ∨ (48 ≤ m ∧ m < 96) ∨ (96 ≤ m ∧ m < 144) ∨ (144 ≤ m ∧ m < 192)
      ∨ (192 ≤ m ∧ m < 240) ∨ (240 ≤ m ∧ m < 288) ∨ (288 ≤ m ∧ m < 301)) with h | h | h | h | h | h
      | h
  · exact supRow_eq_of_check supRows10_check hk h.1 h.2
  · exact supRow_eq_of_check supRows11_check hk h.1 h.2
  · exact supRow_eq_of_check supRows12_check hk h.1 h.2
  · exact supRow_eq_of_check supRows13_check hk h.1 h.2
  · exact supRow_eq_of_check supRows14_check hk h.1 h.2
  · exact supRow_eq_of_check supRows15_check hk h.1 h.2
  · exact supRow_eq_of_check supRows16_check hk h.1 h.2

/-- For `k < 19` and `m < 300`, the stored swirl row is the coordinate combination
`supCombinedRow k 2 m`. -/
theorem supRow_eq_sw {k m : ℕ} (hk : k < 19) (hm : m < 300) :
    supRow k 2 m = supCombinedRow k 2 m := by
  rcases (by omega : (0 ≤ m ∧ m < 48) ∨ (48 ≤ m ∧ m < 96) ∨ (96 ≤ m ∧ m < 144) ∨ (144 ≤ m ∧ m < 192)
      ∨ (192 ≤ m ∧ m < 240) ∨ (240 ≤ m ∧ m < 288) ∨ (288 ≤ m ∧ m < 300)) with h | h | h | h | h | h
      | h
  · exact supRow_eq_of_check supRows20_check hk h.1 h.2
  · exact supRow_eq_of_check supRows21_check hk h.1 h.2
  · exact supRow_eq_of_check supRows22_check hk h.1 h.2
  · exact supRow_eq_of_check supRows23_check hk h.1 h.2
  · exact supRow_eq_of_check supRows24_check hk h.1 h.2
  · exact supRow_eq_of_check supRows25_check hk h.1 h.2
  · exact supRow_eq_of_check supRows26_check hk h.1 h.2

/-- The combined even fields have their stored radial, polar and swirl rows at scale `2^76`, in
175-bit slots with numerator bound `19 * (2^43 * 2^44)`. -/
theorem fieldRows_combinedEvenField {k : ℕ} (hk : k < 19) :
    FieldRows (combinedEvenField k) (36 + 40) 175 (19 * (2 ^ 43 * 2 ^ 44)) (supRad k) (supPol k)
      (supSw k) :=
  DecayingCoefficients.fieldRows_combine (fun j ↦ fieldRows j) (Z := supZ k) (z := 40)
    (depth := 8) (by norm_num) (by norm_num)
    (fun j hj ↦ of_decide_eq_true (natAll_spec (natAll_spec supZ_check hk) hj))
    (by norm_num) le_rfl (fun m hm ↦ supRow_eq_rad hk hm) (fun m hm ↦ supRow_eq_pol hk hm)
    (fun m hm ↦ supRow_eq_sw hk hm) 22

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
