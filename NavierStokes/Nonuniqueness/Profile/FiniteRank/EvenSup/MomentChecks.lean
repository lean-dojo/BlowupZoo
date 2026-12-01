/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Moments
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentData
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Cells

/-!
# Checks of the moment bounds of the combined even fields

The moment `j` of the table of `cos β` times the velocity `i` of the combined field `k`, of
orders `(momA j, momB j)`, is at most `momQ k i j / 2^30` when the checks `momRadCheck k`,
`momPolCheck k 0`, `momPolCheck k 1` and `momSwCheck k` hold (`moment_physTrig_le`). Then the
second derivatives of the sum of the squared tables are bounded by `supA / 2^60` in `β` and by
`supC / 2^60` in `θ` (`sqSumβBound_supTables_le`, `sqSumθBound_supTables_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open Finset PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The `β` order of the moment `j`. -/
def momA (j : ℕ) : ℕ := [0, 1, 2, 0, 0].getD j 0

/-- The `θ` order of the moment `j`. -/
def momB (j : ℕ) : ℕ := [0, 0, 0, 1, 2].getD j 0

/-- The stored bound of the moment `j` of the part `c` of the combined field `k`: the radial
table, the polar table over the rows `m < 151` and over `151 ≤ m < 302`, the swirl table. -/
def momBound (k c j : ℕ) : ℕ := momBoundList.getD (20 * k + 5 * c + j) 0

/-- The moments of the radial table of the combined field `k` are at most the stored bounds. -/
def momRadCheck (k : ℕ) : Bool :=
  natAll 5 fun j ↦ Nat.ble (momNatRad k (momA j) (momB j) * 2 ^ 30) (momBound k 0 j * 2 ^ 677)

/-- The rows `151 h ≤ m < 151 (h + 1)` of the polar moments of the combined field `k` are at
most the stored bounds. -/
def momPolCheck (k h : ℕ) : Bool :=
  natAll 5 fun j ↦ Nat.ble (natSumFrom (151 * h) 151 (momTermPol k (momA j) (momB j)) * 2 ^ 30)
    (momBound k (1 + h) j * (4 * polarScale * 2 ^ 676))

/-- The moments of the swirl table of the combined field `k` are at most the stored bounds. -/
def momSwCheck (k : ℕ) : Bool :=
  natAll 5 fun j ↦ Nat.ble (momNatSw k (momA j) (momB j) * 2 ^ 30) (momBound k 3 j * 2 ^ 77)

/-- The four moment checks of the combined field `k`. -/
def momChecks (k : ℕ) : Prop :=
  momRadCheck k = true ∧ momPolCheck k 0 = true ∧ momPolCheck k 1 = true ∧ momSwCheck k = true

/-- The bound of the moment `j` of the table `i` of the combined field `k`, times `2^30`. -/
def momQ (k i j : ℕ) : ℕ :=
  cond (Nat.beq i 0) (momBound k 0 j)
    (cond (Nat.beq i 1) (momBound k 1 j + momBound k 2 j) (momBound k 3 j))

/-- The five selected physical-component moments are bounded by the checked integers `momQ` at scale
`2^30`. -/
theorem moment_physTrig_le {k : ℕ} (hk : k < 19) (h : momChecks k) (i : Fin 3) {j : ℕ}
    (hj : j < 5) :
    ((combinedEvenField k).physTrig i).moment (momA j) (momB j) ≤ (momQ k i j : ℝ) / 2 ^ 30 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  fin_cases i
  · have e := Nat.le_of_ble_eq_true (natAll_spec h₀ hj)
    change ((combinedEvenField k).physTrig 0).moment _ _ ≤ (momBound k 0 j : ℝ) / 2 ^ 30
    rw [moment_physTrig_radial_combined hk, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast e
  · have e₁ := Nat.le_of_ble_eq_true (natAll_spec h₁ hj)
    have e₂ := Nat.le_of_ble_eq_true (natAll_spec h₂ hj)
    rw [Nat.mul_zero] at e₁
    rw [Nat.mul_one] at e₂
    change ((combinedEvenField k).physTrig 1).moment _ _ ≤
      ((momBound k 1 j + momBound k 2 j : ℕ) : ℝ) / 2 ^ 30
    have hS : (0 : ℝ) < polarScale := by exact_mod_cast polarScale_pos
    rw [moment_physTrig_polar_combined hk, momNatPol_eq_halves,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have e := Nat.add_le_add e₁ e₂
    rw [← Nat.add_mul, show 1 + 0 = 1 from rfl, show 1 + 1 = 2 from rfl, ← Nat.add_mul] at e
    exact_mod_cast e
  · have e := Nat.le_of_ble_eq_true (natAll_spec h₃ hj)
    change ((combinedEvenField k).physTrig 2).moment _ _ ≤ (momBound k 3 j : ℝ) / 2 ^ 30
    rw [moment_physTrig_swirl_combined hk, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast e

/-- The tables of `cos β` times the velocities of the combined fields. -/
def supTables (p : Fin 19 × Fin 3) : TrigPoly2 (1 + (2 * 300 + 2)) (0 + 2 * 150) ℝ :=
  (combinedEvenField p.1).physTrig p.2

/-- The numerator of the bound of `sqSumβBound supTables`. -/
def supA : ℕ :=
  2 * natSum 19 fun k ↦ natSum 3 fun i ↦ momQ k i 1 ^ 2 + momQ k i 0 * momQ k i 2

/-- The numerator of the bound of `sqSumθBound supTables`. -/
def supC : ℕ :=
  2 * natSum 19 fun k ↦ natSum 3 fun i ↦ momQ k i 3 ^ 2 + momQ k i 0 * momQ k i 4

/-- The checked moments bound a quadratic expression in three moments of the 57 supremum tables. If
`momChecks k` holds for all `k < 19`, then twice the sum over the tables of `m₁² + m₀ m₂`, for the
moments `m₁`, `m₀`, `m₂` of any indices `j₁, j₀, j₂ < 5`, is at most the same expression in the
stored bounds `momQ`, divided by `2^60`. The proof bounds each moment by `momQ k i j / 2^30` with
`moment_physTrig_le`, uses that the moments are nonnegative, and sums over the 19 fields and their 3
components. -/
private theorem sqSum_supTables_le (h : ∀ k < 19, momChecks k) {j₁ j₀ j₂ : ℕ} (h₁ : j₁ < 5)
    (h₀ : j₀ < 5) (h₂ : j₂ < 5) :
    2 * ∑ p, ((supTables p).moment (momA j₁) (momB j₁) ^ 2 +
      (supTables p).moment (momA j₀) (momB j₀) * (supTables p).moment (momA j₂) (momB j₂)) ≤
    ((2 * natSum 19 fun k ↦ natSum 3 fun i ↦ momQ k i j₁ ^ 2 + momQ k i j₀ * momQ k i j₂ : ℕ) :
      ℝ) / 2 ^ 60 := by
  rw [Nat.cast_mul, natSum_eq_sum, Nat.cast_sum, Nat.cast_ofNat, mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun k _ ↦ ?_
  rw [natSum_eq_sum, Nat.cast_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun i _ ↦ ?_
  have hb := fun {j : ℕ} (hj : j < 5) ↦ moment_physTrig_le k.isLt (h k k.isLt) i hj
  have n := fun j ↦ ((combinedEvenField k).physTrig i).moment_nonneg (momA j) (momB j)
  have e₁ := hb h₁
  have e₀ := hb h₀
  have e₂ := hb h₂
  have q : (((momQ k i j₁ ^ 2 + momQ k i j₀ * momQ k i j₂ : ℕ) : ℝ) / 2 ^ 60) =
      ((momQ k i j₁ : ℝ) / 2 ^ 30) ^ 2 +
        (momQ k i j₀ : ℝ) / 2 ^ 30 * ((momQ k i j₂ : ℝ) / 2 ^ 30) := by
    push_cast
    ring
  rw [q]
  exact add_le_add (pow_le_pow_left₀ (n j₁) e₁ 2) (mul_le_mul e₀ e₂ (n j₂) ((n j₀).trans e₀))

/-- The checked physical moments bound the β interpolation constant of the 57 supremum tables by
`supA / 2^60`. -/
theorem sqSumβBound_supTables_le (h : ∀ k < 19, momChecks k) :
    sqSumβBound supTables ≤ (supA : ℝ) / 2 ^ 60 :=
  sqSum_supTables_le h (j₁ := 1) (j₀ := 0) (j₂ := 2) (by norm_num) (by norm_num) (by norm_num)

/-- The checked physical moments bound the θ interpolation constant of the 57 supremum tables by
`supC / 2^60`. -/
theorem sqSumθBound_supTables_le (h : ∀ k < 19, momChecks k) :
    sqSumθBound supTables ≤ (supC : ℝ) / 2 ^ 60 :=
  sqSum_supTables_le h (j₁ := 3) (j₀ := 0) (j₂ := 4) (by norm_num) (by norm_num) (by norm_num)

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
