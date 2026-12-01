/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableExteriorBound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OutsideForm
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Values
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.CoefSums
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorChecks
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The stored table of the inverse residuals outside the ball

## Motivation

The reduction of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs, for each of the
`18` stored table fields `P_j`, a number `p_j` with `∫_{|y| ≥ 32} |P_j|² ≤ p_j²` (the hypothesis
`hout` of `even_residual_le_of_outside`). Which numbers does the certificate give?

## The idea

The energy outside the ball is `22³ · 4π` times a quadratic form of the stored coefficients
(`integral_compl_ball_tableField_inverseTable`). The form is at most
`∑_k (v_k + 2 ^ 59 S_k²) / 2 ^ 194`, with `v_k` the value of the exterior program and `S_k` the
sum of the absolute values of the coefficients (`tableExterior_form_le` at the layout
`⟨18, 34, 40⟩`). The kernel has the `54` values `v_k` (`inverseExtTable`) and the bound
`S_k ≤ 362838837166`. With `π < 3.15` this is a rational number for each field, and the kernel
compares it with the square of a rational `p_j` with denominator `10 ^ 7`.

## Main results

All for one example, the stored table.

* `inverseOutsideNum`, `inverseOutsideBound`: the numbers `p_j`, between `2.4 · 10⁻⁶` and
  `3.01 · 10⁻⁵`.
* `inverseOutside_check`: the comparison of the `18` rational bounds with `p_j²`, by the kernel.
* `inverseTable_hout`: `∫_{|y| ≥ 32} |P_j|² ≤ p_j²` for every `j`, the hypothesis `hout` of
  `even_residual_le_of_outside` with `p = inverseOutsideBound`.
* `inverseOutsideBound_nonneg`: its hypothesis `hp0`.

## Relations

`tableExterior_form_le` (`Exact/InverseResidual/TableExteriorBound.lean`),
`inverseTable_hout_of_form` (`Exact/InverseResidual/OutsideForm.lean`),
`tableExtValue_inverseTable_le` (`Values.lean` of this folder), `inverseTableCoefAbs_check`
(`ExactCert/InverseResidualTable/CoefSums.lean`), level 8's `exteriorLiterals_check`,
`abs_jHat_sub_le`, `abs_muHat_sub_le` (`Profile/FiniteRank/ExteriorChecks.lean`) and
`arctan_div_ballAngle`. Level 8's twin is `FiniteRank.integral_compl_ball_intermediateField_le`
(`Profile/FiniteRank/ExteriorBound.lean`).

## What stays open

Nothing for `hout`. The operator part `hX` and the final inequality `hfinal` of
`even_residual_le_of_outside` are proved in later modules, and (4.77) itself is `even_residual_le`
(`ExactCert/OperatorRows/EvenResidualBound.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Real CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (natAll natAll_eq_true)
open NavierStokes.Nonuniqueness.FiniteRank (tableField exteriorLiterals exteriorLiterals_check
  abs_jHat_sub_le abs_muHat_sub_le arctan_div_ballAngle)

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The numerators, over `10 ^ 7`, of the bounds of the norms outside the ball of radius `32` of
the `18` stored table fields. Each is the least natural number that passes
`inverseOutside_check`. -/
def inverseOutsideNum : Fin 18 → ℕ :=
  ![301, 154, 93, 119, 73, 91, 118, 113, 79, 39, 58, 69, 61, 42, 32, 49, 65, 24]

/-- The bound `p_j` of the norm outside the ball of radius `32` of the stored table field `j`:
`inverseOutsideNum j / 10 ^ 7`. -/
def inverseOutsideBound (j : Fin 18) : ℝ := inverseOutsideNum j / 10 ^ 7

/-- The bounds `p_j` are nonnegative. -/
theorem inverseOutsideBound_nonneg (j : Fin 18) : 0 ≤ inverseOutsideBound j := by
  unfold inverseOutsideBound
  positivity

/-- **The kernel compares the rational bounds with `p_j²`**: for every field `j`,
`22³ · 4 · 3.15 · (∑_k v_k + 3 · 2 ^ 59 · 362838837166²) / 2 ^ 194 ≤ (inverseOutsideNum j / 10⁷)²`,
with the denominators cleared. -/
theorem inverseOutside_check : ∀ j : Fin 18,
    22 ^ 3 * 4 * 315 * (inverseExtTable j 0 + inverseExtTable j 1 + inverseExtTable j 2 +
      3 * 2 ^ 59 * 362838837166 ^ 2) * 10 ^ 14 ≤ 100 * 2 ^ 194 * inverseOutsideNum j ^ 2 := by
  cega

/-- The rational bound of the energy outside the ball of the field `j`, with `3.15` in place of
`π`, is at most `p_j²`. -/
theorem inverseOutside_rat_le (j : Fin 18) :
    22 ^ 3 * (4 * (315 / 100) * ∑ k : Fin 3,
        ((inverseExtTable j k : ℝ) + 2 ^ 59 * 362838837166 ^ 2) / 2 ^ 194) ≤
      inverseOutsideBound j ^ 2 := by
  have e1 : 22 ^ 3 * (4 * (315 / 100) * ∑ k : Fin 3,
        ((inverseExtTable j k : ℝ) + 2 ^ 59 * 362838837166 ^ 2) / 2 ^ 194) =
      22 ^ 3 * 4 * 315 * ((inverseExtTable j 0 : ℝ) + inverseExtTable j 1 +
        inverseExtTable j 2 + 3 * 2 ^ 59 * 362838837166 ^ 2) * 10 ^ 14 /
          (100 * 2 ^ 194 * 10 ^ 14) := by
    rw [Fin.sum_univ_three]
    ring
  have e2 : inverseOutsideBound j ^ 2 =
      100 * 2 ^ 194 * (inverseOutsideNum j : ℝ) ^ 2 / (100 * 2 ^ 194 * 10 ^ 14) := by
    unfold inverseOutsideBound
    ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast inverseOutside_check j

/-- **The stored table fields outside the ball** (the hypothesis `hout` of
`even_residual_le_of_outside`): for every `j`, the integral of `|P_j|²` over the complement of
the ball of radius `32` is at most `p_j²`, with `p_j = inverseOutsideBound j` between
`2.4 · 10⁻⁶` and `3.01 · 10⁻⁵`. The energy is `22³ · 4π` times a quadratic form of the stored
coefficients; the form is at most the value of the exterior program plus its rounding term, and
the kernel has the values, the sums of the coefficients and the final comparison. This closes
the part of (4.77) outside the ball for the stored table. -/
theorem inverseTable_hout (j : Fin 18) :
    ∫ y in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖tableField 22 (inverseTable j) y‖ ^ 2 ≤
      inverseOutsideBound j ^ 2 := by
  refine inverseTable_hout_of_form (p := inverseOutsideBound) (fun j ↦ ?_) j
  rw [arctan_div_ballAngle]
  have hform := tableExterior_form_le exteriorLiterals exteriorLiterals_check
    (fun n hn ↦ abs_jHat_sub_le hn) (fun e he ↦ abs_muHat_sub_le he) inverseTableLayout
    (by decide) inverseTableRow j
  have hg : 2 * inverseTableLayout.grid + 114 = 194 := rfl
  rw [hg] at hform
  have hsum : ∑ k : Fin 3,
      ((tableExtValue exteriorLiterals inverseTableLayout inverseTableRow j k : ℝ) +
        2 ^ 59 * (tableCoefAbsNat inverseTableLayout (inverseTableRow k) j : ℝ) ^ 2) / 2 ^ 194 ≤
      ∑ k : Fin 3, ((inverseExtTable j k : ℝ) + 2 ^ 59 * 362838837166 ^ 2) / 2 ^ 194 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hv : (tableExtValue exteriorLiterals inverseTableLayout inverseTableRow j k : ℝ) ≤
        (inverseExtTable j k : ℝ) := by
      exact_mod_cast tableExtValue_inverseTable_le j k
    have hN : tableCoefAbsNat inverseTableLayout (inverseTableRow k) j ≤ 362838837166 :=
      Nat.le_of_ble_eq_true (natAll_eq_true.mp (inverseTableCoefAbs_check k) (j : ℕ) j.isLt)
    have hs : (tableCoefAbsNat inverseTableLayout (inverseTableRow k) j : ℝ) ≤ 362838837166 := by
      exact_mod_cast hN
    gcongr
  have hπ : π ≤ 315 / 100 := by
    have := Real.pi_lt_d2
    linarith
  have hnn : (0 : ℝ) ≤ ∑ k : Fin 3,
      ((inverseExtTable j k : ℝ) + 2 ^ 59 * 362838837166 ^ 2) / 2 ^ 194 :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hform.trans hsum) (by positivity)) (by norm_num)).trans ?_
  refine le_trans ?_ (inverseOutside_rat_le j)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) hnn) (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November
