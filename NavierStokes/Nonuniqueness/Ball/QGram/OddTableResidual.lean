/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableGram
public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualRule
public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualTraceCheck

/-!
# The residual field of the frozen odd fields from the odd table kernel

The bounds `ballRuleBound` of the ball energies `∫_{B(0,32)} ‖Q ψ̄_a - P_a‖²` from the odd node
data are at most `oddTabCenterNum a / 2 ^ 60 + 3.3 · 10 ^ (-9)` (`oddTab_ballRuleBound_le`), and
their sum weighted with `ampKHi a a` is below `3.9 · 10 ^ (-6)` (`oddTab_hsum`, from a kernel
check of the weighted centres), which gives the `residual` field of the odd eigenvalue
certificates through `Eigenvalue.frozen_residual_field_of_rule`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset NavierStokes.Nonuniqueness.Eigenvalue
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Selfsimilar
open CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open scoped Sobolev RealInnerProductSpace Matrix

/-- Each odd ball-energy rule bound is at most its `2^-60` center plus `3.3 * 10^-9`, including
quadrature, node and radial-remainder errors. -/
theorem oddTab_ballRuleBound_le (a : Fin 25) :
    ballRuleBound (oddTabY a a) (oddTabE a a) ≤
      (oddTabCenterNum a : ℝ) / 2 ^ 60 + 33 / 10 ^ 10 := by
  have hV := (abs_le.mp (oddTab_value_mem a)).2
  have hE := oddTab_errSum_le a
  have hπ : π < 3.15 := pi_lt_d2
  unfold ballRuleBound
  have : 2 * π * (2 / 10 ^ 11 : ℝ) ≤ 2 * 3.15 * (2 / 10 ^ 11) := by nlinarith
  nlinarith

/-- Every diagonal amplitude weight used in the odd residual trace bound is nonnegative, allowing
individual energy bounds to be summed with these weights. -/
theorem ampKHi_diag_nonneg (a : Fin 25) : (0 : ℝ) ≤ (ampKHi a a : ℝ) := by
  have : (0 : ℚ) ≤ ampKHi a a := by
    unfold ampKHi
    exact div_nonneg (by positivity) (mul_self_nonneg _)
  exact_mod_cast this

/-- The amplitude-weighted sum of the 25 odd residual-energy center numerators is at most `2^41`;
the weights and centers are compared exactly as rationals. -/
theorem oddTab_ampCenter_le :
    ∑ a : Fin 25, ampKHi a a * (oddTabCenterNum a : ℚ) ≤ 2 ^ 41 := by
  unfold oddTabCenterNum
  decide +kernel

/-- **The weighted sum of the ball energy bounds.** -/
theorem oddTab_hsum :
    ∑ a, (ampKHi a a : ℝ) * ballRuleBound (oddTabY a a) (oddTabE a a) ≤ 39 / 10 ^ 7 := by
  have hK : ∑ a : Fin 25, ampKHi a a ≤ 26 := of_decide_eq_true resKSumOk_eq
  have hK' : ∑ a : Fin 25, (ampKHi a a : ℝ) ≤ 26 := by exact_mod_cast hK
  have hC : ∑ a : Fin 25, (ampKHi a a : ℝ) * (oddTabCenterNum a : ℝ) ≤ 2 ^ 41 := by
    exact_mod_cast oddTab_ampCenter_le
  have h1 : ∑ a, (ampKHi a a : ℝ) * ballRuleBound (oddTabY a a) (oddTabE a a) ≤
      ∑ a, (ampKHi a a : ℝ) * ((oddTabCenterNum a : ℝ) / 2 ^ 60 + 33 / 10 ^ 10) :=
    sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (oddTab_ballRuleBound_le a)
      (ampKHi_diag_nonneg a)
  have h2 : ∑ a, (ampKHi a a : ℝ) * ((oddTabCenterNum a : ℝ) / 2 ^ 60 + 33 / 10 ^ 10) =
      (∑ a, (ampKHi a a : ℝ) * (oddTabCenterNum a : ℝ)) / 2 ^ 60 +
        33 / 10 ^ 10 * ∑ a, (ampKHi a a : ℝ) := by
    rw [sum_div, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  have h3 : (∑ a, (ampKHi a a : ℝ) * (oddTabCenterNum a : ℝ)) / 2 ^ 60 ≤ 2 ^ 41 / 2 ^ 60 :=
    div_le_div_of_nonneg_right hC (by positivity)
  have h4 : 33 / 10 ^ 10 * ∑ a, (ampKHi a a : ℝ) ≤ 33 / 10 ^ 10 * 26 :=
    mul_le_mul_of_nonneg_left hK' (by positivity)
  have h5 : (2 : ℝ) ^ 41 / 2 ^ 60 + 33 / 10 ^ 10 * 26 ≤ 39 / 10 ^ 7 := by norm_num
  linarith

end NavierStokes.Nonuniqueness.Ball
