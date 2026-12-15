/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.TwoPointBounds
public import EulerBlowup.Boundary.Stability.FiniteRankBounds
public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import EulerBlowup.Boundary.Stability.PlanarTables
public import BoussinesqBlowup.Boundary.FiniteRank.LocalResidualOperator
public import BoussinesqBlowup.Boundary.Stability.SplitNonlinearBounds
public import BoussinesqBlowup.Boundary.Stability.PoissonError
public import PDE.FDeriv.Laplacian.Congruence

/-!
# The Boussinesq right side beyond the active disc

## Motivation

The Euler solution is supported in a disc, the Boussinesq right side is not. A Hölder component
compares two points, and one of them may lie outside the disc, where the Euler right side is
zero. How large is the Boussinesq right side there, in the Hölder weight? (step 4 of the Euler
outline, Part I, Sections 6.4.8 and 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

On the pairs of the two-point estimates that leave the active disc `|x| ≤ 2 S(t) + 2 L + 1`, the
Euler right side `R^E` vanishes at the exterior point, so the comparison needs the Boussinesq
right side `R^B = B_mod + N_{W₁} + N_{Ŵ₂} + F̄_loc - R_loc` there in the Hölder weight. Beyond the
active disc `W₁` vanishes (`SplitHistory.IsSupportedHistory.remainder_eq_zero`), `Ŵ₂` vanishes
near the point and the ranges of the nonlinear modes vanish (their cutoff is supported in
`[0, 10]²`), so `N_{W₁} = N_{Ŵ₂} = 0` and `R^B = B_mod + F̄_loc - R_loc`. Each of the three
pieces is bounded in the growing weight `φ_{g,j}` uniformly in the history:

* `B_mod`, the action of the velocity remainders `u_A(ω₁) + u_A(ε̄₁)` on the profile, by the
  nonlocal allowance extracted from the combined growing margin at `E = E_*`, with
  the remainder table of `ω₁` under `E₃(ω₁, 0, 0) ≤ E_{4,m} ≤ E_*` and the localized bound of
  `u_A(ε̄₁)`;
* `F̄_loc`, a fixed function of the numerical profile (the residual of the approximate steady
  state), by the frozen residual comparison and the growing margin;
* `R_loc`, by its table for `|b_m| ≤ (1 + K δ) c_m E_*`, converted to the growing weight at the
  observation. All other residual charges there are nonnegative, so the same growing margin pays
  for this converted table (`FarFieldCertificates.growPieces_le`).

Since `ψⱼ ≤ 600 |x|^{-1/32} φ_{g,j}` beyond the unit circle and `|x| ≥ 2ν` there,
`μ_{h,j} |R^B ψⱼ| ≤ K ν^{-1/32}`.

## Main results

* `exists_planarTailComparison`: the field `planarTail` of `TwoPointComparisons`. For
  `γ ≤ 1/32` there are `K ≥ 0` and `ν₁ ≥ 1` such that at the points of the quadrant beyond the
  active disc `μ_{h,j} |R^B_j ψⱼ| ≤ K (δ + ν^{-γ})` (all profiles with `P.Spec`, all data and
  budgets with the bundle, all `χ`, `ν₂`, all split histories and times with the bootstrap
  premise for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, all half-plane streams of `ω₁` and of `ω`).
* `holderWeight_le_mul_rpow_mul_growWeight`: `ψⱼ ≤ 600 |x|^{-1/32} φ_{g,j}` for `|x| ≥ 1`;
  `holderWeight_le_mul_growWeight`: `ψⱼ ≤ 600 φ_{g,j}` on the quadrant;
  `holderWeight_two_le_mul_farWeight`: `ψ₃ ≤ 300 p₉₂ |x|^{α_{g,n}}` for `|x| ≥ 1` (all points
  of the stated region).
* `nonlinearRange_component_eq_zero`, `jetCorrectedVelocityTerm_component_eq_zero`,
  `stretchTerm_component_eq_zero`: the ranges of the nonlinear modes vanish beyond `|x| = 20`,
  and the nonlinear terms of a state that vanishes near a point vanish there.

## Relations

The vanishing of `W₁` beyond the active disc is
`SplitHistory.IsSupportedHistory.remainder_eq_zero` (`RemainderTendency.lean`). The bound of the
coefficients is `exists_abs_coefficient_le_mul`, and the table of the local residual operator at
a point is `SplitHistory.IsBootstrapTime.abs_localResidualOperator_mul_decayWeight_le`, both of
`PlanarTables.lean`; the latter is the envelope of Part I (5.90)
(`BoussinesqBlowup/Boundary/FiniteRank/LocalResidualOperator.lean`). The far-field tables are
fields of `Budgets` (`B.farField`), and the inequalities are taken from the bundle.

`InnerInputs.lean` uses `exists_planarTailComparison` for the field `planarTail` of
`TwoPointComparisons`. `TwoPointTendency.lean` uses `holderWeight_le_mul_growWeight` and
`holderWeight_two_le_mul_farWeight`.

## What stays open

The far-field inequalities, the residual bounds and the hypotheses on the modes are taken from
the bundle. The constant `600` is not sharp; `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.103), (D.7)-(D.9), Sections 6.4.8
  and 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE
open scoped Topology ENNReal

set_option linter.missingDocs true

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν : ℝ}

/-! ### The weights -/

/-- **The Hölder weights against the growing weights at infinity**: on the quadrant beyond the
unit circle, `ψⱼ ≤ 600 |x|^{-1/32} φ_{g,j}`. Here `ψ₁ ≤ 1.7 |x|^{-1/6}` against
`φ_{g,1} ≥ |x|^{1/16}`, and `ψ₂ = ψ₃ ≤ 1.117 |x|^{1/6}` against `φ_{g,j} ≥ p |x|^{α_{g,n}}` with
`p ≥ 0.002`. -/
theorem holderWeight_le_mul_rpow_mul_growWeight (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant)
    (h1 : 1 ≤ ‖x‖) : holderWeight j x ≤ 600 * ‖x‖ ^ (-(1 / 32) : ℝ) * growWeight j x := by
  have hr : 0 < ‖x‖ := zero_lt_one.trans_le h1
  have hd := (decayWeight_pos j hx).le
  -- for `|x| ≥ 1` a power of `|x|` grows with its exponent
  have mono : ∀ a b : ℝ, a ≤ b → ‖x‖ ^ a ≤ ‖x‖ ^ b := fun a b hab ↦
    Real.rpow_le_rpow_of_exponent_le h1 hab
  have hpos : ∀ a : ℝ, 0 ≤ ‖x‖ ^ a := fun a ↦ Real.rpow_nonneg hr.le a
  have hmul : ∀ a b : ℝ, ‖x‖ ^ a * ‖x‖ ^ b = ‖x‖ ^ (a + b) := fun a b ↦
    (Real.rpow_add hr a b).symm
  have hρ : 0 ≤ 600 * ‖x‖ ^ (-(1 / 32) : ℝ) * decayWeight j x :=
    mul_nonneg (mul_nonneg (by norm_num) (hpos _)) hd
  -- for each weight: every power of `|x|` in `ψⱼ` is at most `|x|^{-1/32}` times a power of the
  -- growing part of `φ_{g,j}`, and the coefficients are compared
  fin_cases j
  · simp only [holderWeight, growWeight, Fin.sum_univ_four, Fin.sum_univ_two, holderWeightCoeff,
      holderWeightExponent, growCoeff, growWeightExponent, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hρ ⊢
    push_cast
    have e1 := mono (-2) (-(1 / 6)) (by norm_num)
    have e2 := mono (-(1 / 2)) (-(1 / 6)) (by norm_num)
    have e3 := hmul (-(1 / 32)) (1 / 16)
    have e4 := mono (-(1 / 6)) (-(1 / 32) + 1 / 16) (by norm_num)
    have h0 : ‖x‖ ^ (0 : ℝ) = 1 := Real.rpow_zero _
    rw [h0]
    nlinarith [hpos (-2), hpos (-(1 / 2)), hpos (-(1 / 6)), hpos (-(1 / 32)), hpos (1 / 16)]
  · simp only [holderWeight, growWeight, Fin.sum_univ_four, Fin.sum_univ_two, holderWeightCoeff,
      holderWeightExponent, growCoeff, growWeightExponent, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hρ ⊢
    push_cast
    have hα : (1 / 6 : ℝ) ≤ -(1 / 32) + (growExponent : ℝ) := by norm_num [growExponent]
    have e1 := mono (-(5 / 2)) (1 / 6) (by norm_num)
    have e2 := mono (-1) (1 / 6) (by norm_num)
    have e3 := mono (-(1 / 2)) (1 / 6) (by norm_num)
    have e4 := hmul (-(1 / 32)) (growExponent : ℝ)
    have e5 := mono (1 / 6) (-(1 / 32) + (growExponent : ℝ)) hα
    nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6), hpos (-(1 / 32)),
      hpos (1 / 4), hpos (growExponent : ℝ), mul_nonneg (hpos (-(1 / 32))) (hpos (1 / 4))]
  · simp only [holderWeight, growWeight, Fin.sum_univ_four, Fin.sum_univ_two, holderWeightCoeff,
      holderWeightExponent, growCoeff, growWeightExponent, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hρ ⊢
    push_cast
    have hα : (1 / 6 : ℝ) ≤ -(1 / 32) + (growExponent : ℝ) := by norm_num [growExponent]
    have e1 := mono (-(5 / 2)) (1 / 6) (by norm_num)
    have e2 := mono (-1) (1 / 6) (by norm_num)
    have e3 := mono (-(1 / 2)) (1 / 6) (by norm_num)
    have e4 := hmul (-(1 / 32)) (growExponent : ℝ)
    have e5 := mono (1 / 6) (-(1 / 32) + (growExponent : ℝ)) hα
    nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6), hpos (-(1 / 32)),
      hpos (1 / 4), hpos (growExponent : ℝ), mul_nonneg (hpos (-(1 / 32))) (hpos (1 / 4))]


/-- **The Hölder weights against the growing weights** on the quadrant: `ψⱼ ≤ 600 φ_{g,j}`. Beyond
the unit circle this is `holderWeight_le_mul_rpow_mul_growWeight`; inside it
`ψⱼ ≤ (Σ coefficients) |x|^{e_min}` with `e_min = -2, -5/2`, while
`φⱼ ≥ |x₀|^{-1/2} p₁ |x|^{e₁} ≥ p₁ |x|^{e₁ - 1/2}` with `e₁ - 1/2 = -29/10, -3`. -/
theorem holderWeight_le_mul_growWeight (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    holderWeight j x ≤ 600 * growWeight j x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  rcases le_total 1 ‖x‖ with h1 | h1
  · have h := holderWeight_le_mul_rpow_mul_growWeight j hx h1
    have hρ : ‖x‖ ^ (-(1 / 32) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hg := (growWeight_pos j hx).le
    nlinarith [Real.rpow_nonneg hr.le (-(1 / 32) : ℝ)]
  · -- inside the unit circle
    have mono : ∀ a b : ℝ, a ≤ b → ‖x‖ ^ b ≤ ‖x‖ ^ a := fun a b hab ↦
      Real.rpow_le_rpow_of_exponent_ge hr h1 hab
    have hpos : ∀ a : ℝ, 0 ≤ ‖x‖ ^ a := fun a ↦ Real.rpow_nonneg hr.le a
    have hx0 : 0 < |x 0| := abs_pos.2 hx.1.ne'
    have hx0r : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hax : ‖x‖ ^ (-(1 / 2) : ℝ) ≤ |x 0| ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx0 hx0r (by norm_num)
    have hmul : ∀ a b : ℝ, ‖x‖ ^ a * ‖x‖ ^ b = ‖x‖ ^ (a + b) := fun a b ↦
      (Real.rpow_add hr a b).symm
    have hg : ∀ i, decayWeight i x ≤ growWeight i x := fun i ↦ by
      have : 0 ≤ ∑ k : Fin 2, (growCoeff i k : ℝ) * ‖x‖ ^ (growWeightExponent i k : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by fin_cases i <;> fin_cases k <;>
          norm_num [growCoeff]) (hpos _)
      simp only [growWeight]
      linarith
    refine (le_trans ?_ (mul_le_mul_of_nonneg_left (hg j) (by norm_num)))
    have hA0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    fin_cases j
    · have hψ : holderWeight 0 x =
          ‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
        simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
        norm_num
      have hd : decayWeight 0 x = |x 0| ^ (-(1 / 2) : ℝ) *
          (‖x‖ ^ (-(12 / 5) : ℝ) + 3 / 5 * ‖x‖ ^ (-(1 / 2) : ℝ)) +
            3 / 10 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
        simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
        norm_num
      simp only [Fin.zero_eta]
      rw [hψ, hd]
      have e1 := mono (-2) (-(1 / 2)) (by norm_num)
      have e2 := mono (-2) (-(1 / 6)) (by norm_num)
      have e3 := hmul (-(1 / 2)) (-(12 / 5))
      have e4 := mono (-(1 / 2) + -(12 / 5)) (-2) (by norm_num)
      have e5 := mul_le_mul_of_nonneg_right hax (hpos (-(12 / 5)))
      nlinarith [hpos (-2), hpos (-(1 / 6)), hpos (-(1 / 2)),
        mul_nonneg hA0 (hpos (-(1 / 2))), mul_nonneg hA0 (hpos (-(12 / 5)))]
    · have hψ : holderWeight 1 x = 46 / 100 * ‖x‖ ^ (-(5 / 2) : ℝ) + 49 / 200 * ‖x‖ ^ (-1 : ℝ) +
          3 / 10 * ‖x‖ ^ (-(1 / 2) : ℝ) + 14 / 125 * ‖x‖ ^ (1 / 6 : ℝ) := by
        simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
        norm_num
      have hd : decayWeight 1 x = |x 0| ^ (-(1 / 2) : ℝ) *
          (42 / 100 * (917 / 1000) * ‖x‖ ^ (-(5 / 2) : ℝ) +
            144 / 1000 * (917 / 1000) * ‖x‖ ^ (-(3 / 2) : ℝ) +
            198 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 6) : ℝ)) +
          (172 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 4) : ℝ) +
            383 / 10000 * (917 / 1000) * ‖x‖ ^ (1 / 7 : ℝ)) := by
        simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
        norm_num
      simp only [Fin.mk_one]
      rw [hψ, hd]
      have e1 := mono (-(5 / 2)) (-1) (by norm_num)
      have e2 := mono (-(5 / 2)) (-(1 / 2)) (by norm_num)
      have e2' := mono (-(5 / 2)) (1 / 6) (by norm_num)
      have e3 := hmul (-(1 / 2)) (-(5 / 2))
      have e4 := mono (-(1 / 2) + -(5 / 2)) (-(5 / 2)) (by norm_num)
      have e5 := mul_le_mul_of_nonneg_right hax (hpos (-(5 / 2)))
      nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6), hpos (-(3 / 2)),
        hpos (-(1 / 6)), hpos (-(1 / 4)), hpos (1 / 7), mul_nonneg hA0 (hpos (-(3 / 2))),
        mul_nonneg hA0 (hpos (-(1 / 6))), mul_nonneg hA0 (hpos (-(5 / 2)))]
    · have hψ : holderWeight 2 x = 46 / 100 * ‖x‖ ^ (-(5 / 2) : ℝ) + 49 / 200 * ‖x‖ ^ (-1 : ℝ) +
          3 / 10 * ‖x‖ ^ (-(1 / 2) : ℝ) + 14 / 125 * ‖x‖ ^ (1 / 6 : ℝ) := by
        simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
        norm_num
      have hd : decayWeight 2 x = |x 0| ^ (-(1 / 2) : ℝ) *
          (19257 / 20000 * ‖x‖ ^ (-(5 / 2) : ℝ) + 8253 / 31250 * ‖x‖ ^ (-(3 / 2) : ℝ) +
            1724877 / 2500000 * ‖x‖ ^ (-(1 / 6) : ℝ)) +
          (6742701 / 25000000 * ‖x‖ ^ (-(1 / 4) : ℝ) +
            83939429 / 1000000000 * ‖x‖ ^ (1 / 7 : ℝ)) := by
        simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
        norm_num
      simp only [Fin.reduceFinMk]
      rw [hψ, hd]
      have e1 := mono (-(5 / 2)) (-1) (by norm_num)
      have e2 := mono (-(5 / 2)) (-(1 / 2)) (by norm_num)
      have e2' := mono (-(5 / 2)) (1 / 6) (by norm_num)
      have e3 := hmul (-(1 / 2)) (-(5 / 2))
      have e4 := mono (-(1 / 2) + -(5 / 2)) (-(5 / 2)) (by norm_num)
      have e5 := mul_le_mul_of_nonneg_right hax (hpos (-(5 / 2)))
      nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6), hpos (-(3 / 2)),
        hpos (-(1 / 6)), hpos (-(1 / 4)), hpos (1 / 7), mul_nonneg hA0 (hpos (-(3 / 2))),
        mul_nonneg hA0 (hpos (-(1 / 6))), mul_nonneg hA0 (hpos (-(5 / 2)))]

/-- **The Hölder weight of `ξ` against its far growing weight**: beyond the unit circle,
`ψ₃ ≤ 300 p₉₂ |x|^{α_{g,n}}` (`farWeight 1`), since `ψ₃ ≤ 1.117 |x|^{1/6}` and
`300 p₉₂ = 1.32`. -/
theorem holderWeight_two_le_mul_farWeight {x : ℝ^2} (h1 : 1 ≤ ‖x‖) :
    holderWeight 2 x ≤ 300 * farWeight 1 x := by
  have hr : 0 < ‖x‖ := zero_lt_one.trans_le h1
  have mono : ∀ a b : ℝ, a ≤ b → ‖x‖ ^ a ≤ ‖x‖ ^ b := fun a b hab ↦
    Real.rpow_le_rpow_of_exponent_le h1 hab
  have hpos : ∀ a : ℝ, 0 ≤ ‖x‖ ^ a := fun a ↦ Real.rpow_nonneg hr.le a
  simp only [holderWeight, farWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent,
    growCoeff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  have hα : (1 / 6 : ℝ) ≤ (growExponent : ℝ) := by norm_num [growExponent]
  have e1 := mono (-(5 / 2)) (growExponent : ℝ) (by linarith)
  have e2 := mono (-1) (growExponent : ℝ) (by linarith)
  have e3 := mono (-(1 / 2)) (growExponent : ℝ) (by linarith)
  have e4 := mono (1 / 6) (growExponent : ℝ) hα
  nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6), hpos (growExponent : ℝ)]

/-! ### The pieces beyond the active disc -/

/-- **The ranges of the nonlinear modes vanish beyond `|x| = 20`** on the quadrant: there one
coordinate exceeds `10`, where the cutoff `χ_NF` vanishes near the point. -/
theorem nonlinearRange_component_eq_zero {y : ℝ^2} (hy : y ∈ quadrant) (h20 : 20 < ‖y‖)
    (j : Fin 3) : (nonlinearRange j).component j y = 0 := by
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using EuclideanSpace.real_norm_sq_eq y
  have h10 : (nonlinearCutoffScale 1 : ℝ) = 10 := by norm_num [nonlinearCutoffScale]
  have hcut : ∀ z : ℝ^2, (10 < z 0 ∨ 10 < z 1) → nonlinearCutoff z = 0 := fun z hz ↦ by
    rcases hz with hz | hz
    · rw [nonlinearCutoff, nearCutoff_eq_zero (ν₁ := (nonlinearCutoffScale 0 : ℝ))
        (ν₂ := (nonlinearCutoffScale 1 : ℝ)) (t := z 0) (by rw [h10]; norm_num)
        (by rw [h10]; exact hz.le.trans (le_abs_self _)), zero_mul]
    · rw [nonlinearCutoff, nearCutoff_eq_zero (ν₁ := (nonlinearCutoffScale 0 : ℝ))
        (ν₂ := (nonlinearCutoffScale 1 : ℝ)) (t := z 1) (by rw [h10]; norm_num)
        (by rw [h10]; exact hz.le.trans (le_abs_self _)), mul_zero]
  have hfar : 10 < y 0 ∨ 10 < y 1 := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    have := hy.1
    have := hy.2
    nlinarith [norm_nonneg y]
  have hopen : IsOpen {z : ℝ^2 | 10 < z 0 ∨ 10 < z 1} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).union
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)
  fin_cases j
  · have hev : (fun x : ℝ^2 ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x) =ᶠ[𝓝 y]
        fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (hopen.mem_nhds hfar) fun z (hz : 10 < z 0 ∨ 10 < z 1) ↦ by
        change z 0 * z 1 ^ 3 / 6 * nonlinearCutoff z = 0
        rw [hcut z hz, mul_zero]
    change laplacian (fun x : ℝ^2 ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x) y = 0
    rw [EuclideanLaplacian.laplacian_congr_nhds hev]
    exact laplacian_const 0 y
  · change y 0 * y 1 * nonlinearCutoff y = 0
    rw [hcut y hfar, mul_zero]
  · change y 0 ^ 2 / 2 * nonlinearCutoff y = 0
    rw [hcut y hfar, mul_zero]

/-- **The jet-corrected velocity term of a state vanishing near a point**: if every component of
`G` vanishes near a point `y` of the open upper half-plane and the ranges of the nonlinear modes
vanish at `y`, then `N_G(y) = 0`. -/
theorem jetCorrectedVelocityTerm_component_eq_zero (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    {G : PerturbationState} {y : ℝ^2} (hy : 0 < y 1) (hG : ∀ j, G.component j =ᶠ[𝓝 y] 0)
    (hF : ∀ j, (nonlinearRange j).component j y = 0) (j : Fin 3) :
    (jetCorrectedVelocityTerm U c G).component j y = 0 := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy)
  have hd : ∀ k, ∀ i : Fin 2, partialDerivWithin i (G.component k) {z | 0 ≤ z 1} y = 0 :=
    fun k i ↦ by
      rw [partialDerivWithin_of_mem_nhds i hH, partialDeriv_congr_nhds i (hG k)]
      exact partialDeriv_const (0 : ℝ)
  have hv : ∀ k, G.component k y = 0 := fun k ↦ (hG k).self_of_nhds
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at h0 h1 h2 d0 d1 d2
  rw [jetCorrectedVelocityTerm, PerturbationState.sub_component, Pi.sub_apply,
    sum_smul_nonlinearRange_component (fun k ↦ c * G.originJet k), hF j, mul_zero, sub_zero]
  fin_cases j <;>
    simp [velocityTerm, transportTerm, PerturbationState.component, h0, h1, h2, d0, d1, d2]

/-- The stretching of a state vanishing at a point vanishes there. -/
theorem stretchTerm_component_eq_zero (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    {G : PerturbationState} {y : ℝ^2} (hG : ∀ j, G.component j y = 0) (j : Fin 3) :
    (stretchTerm U c G).component j y = 0 := by
  have h0 := hG 0
  have h1 := hG 1
  have h2 := hG 2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at h0 h1 h2
  fin_cases j <;> simp [stretchTerm, PerturbationState.component, h0, h1, h2]

/-! ### The field `planarTail` -/

/-- **The field `planarTail` of `TwoPointComparisons`**, Part I, Sections 6.4.8 and 6.4.9: from
`P.Spec` and the bundle, for `γ ≤ 1/32`, under the bootstrap premise on `[0, t]`, for all
half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω`, at the points of the quadrant beyond the active
disc, `μ_{h,j} |R^B_j ψⱼ| ≤ K (δ + ν^{-γ})`. The two-point estimates use it for the pairs with
one point outside the support of the Euler solution. Proof: there
`R^B = B_mod + F̄_loc - R_loc`, each piece is bounded in `φ_{g,j}` by numbers of the far-field
budgets (`R_loc` by its table at the point with the coefficient bounds `(1 + K δ) c_m E_*` of
the Euler split, `δ ≤ 1`), and `ψⱼ ≤ 600 |x|^{-1/32} φ_{g,j}` with `|x| ≥ 2ν`. -/
theorem exists_planarTailComparison (hP : P.Spec) (C : Certificates P D B) {ν₂ γ : ℝ}
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ₁ ψ,
        IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ y ∈ quadrant, S.activeRadius B t < ‖y‖ →
          (holderScale j : ℝ) * |S.planarTendency P D χ ν ψ₁ ψ j y t * holderWeight j y| ≤
            K * (δ + ν ^ (-γ)) := by
  obtain ⟨K₁, νA, hK₁, hνA, hA⟩ := exists_abs_coefficient_le_mul hP C (χ := χ) (ν₂ := ν₂)
  let cap (i : Fin 3) := P.exteriorAllowance i (growDegree i) B.rate (growScale i)
  set M : ℝ := ∑ j, (|cap j| + (2 + K₁) * |cap j|)
    with hMdef
  have hMj : ∀ j, |cap j| + (2 + K₁) * |cap j| ≤ M :=
    fun j ↦ Finset.single_le_sum (f := fun j ↦ |cap j| +
      (2 + K₁) * |cap j|)
      (fun k _ ↦ by positivity) (Finset.mem_univ j)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ by positivity
  set μ : ℝ := ∑ j, (holderScale j : ℝ) with hμdef
  have hμj : ∀ j, (holderScale j : ℝ) ≤ μ := fun j ↦ Finset.single_le_sum
    (f := fun j ↦ (holderScale j : ℝ)) (fun k _ ↦ by fin_cases k <;> norm_num [holderScale])
    (Finset.mem_univ j)
  have hμ0 : 0 ≤ μ := (by norm_num [holderScale] : (0 : ℝ) ≤ holderScale 0).trans (hμj 0)
  refine ⟨μ * 600 * M, max (max νA 10) (max (4 * B.spaceTime.support + 1) B.boxEdge),
    by positivity, (by norm_num : (1 : ℝ) ≤ 10).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun ν hν δ hδ S t ht ψ₁ ψ hψ₁ hψ j y hy hyR ↦ ?_⟩
  -- the thresholds
  have hνA' : νA ≤ ν := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hν10 : 10 ≤ ν := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  have hνL : 4 * B.spaceTime.support < ν := by
    have := (le_max_left (4 * B.spaceTime.support + 1) B.boxEdge).trans
      ((le_max_right _ _).trans hν)
    linarith
  have hνY : B.boxEdge ≤ ν :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hν
  have hν0 : 0 < ν := by linarith
  have hδA : δ ≤ νA⁻¹ := hδ.trans (inv_anti₀ (by linarith)
    ((le_max_left _ _).trans (le_max_left _ _)))
  have hs := ht.history.toIsSupportedHistory
  have hνS : ν ≤ S.support t := hs.support_ge.trans (S.support_zero_le t)
  have hRS : 2 * S.support t + 1 ≤ S.activeRadius B t := by
    have := le_max_right B.spaceTime.support 0
    simp only [SplitHistory.activeRadius]
    linarith
  have hy2S : 2 * S.support t < ‖y‖ := by linarith
  have hy1 : 1 ≤ ‖y‖ := by linarith
  -- the energy at `t` and on `[0, t]`
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hEs : ∀ s ∈ Icc 0 t, S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold := fun s hs' ↦
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) s hs').trans ht.energy_lt.le
  have hEt := hEs t ⟨ht.mem.1, le_rfl⟩
  have hodd := (hs.exists_isHalfPlaneStream hP C hν0 ht.mem hEt).1
  have hω : energy₃ ⟨(S.remainder t).omega, 0, 0⟩ ≤ ENNReal.ofReal energyThreshold :=
    (energy₃_vorticity_le_modifiedEnergy₄ ν _ _).trans hEt
  -- the vanishing pieces
  have hW : ∀ k, (S.remainder t).component k y = 0 := fun k ↦
    hs.remainder_eq_zero C.spaceTime hνL hν0 ht.mem hy.2 hy2S k
  have hW₂ : ∀ k, (S.finiteRankPart P D χ ν t).component k =ᶠ[𝓝 y] 0 := fun k ↦
    SplitHistory.finiteRankPart_eventuallyEq_zero (S := S) (χ := χ) (ν := ν) C.spaceTime
      ht.mem.1 k hy.2 (by linarith)
  have hF : ∀ k, (nonlinearRange k).component k y = 0 := fun k ↦
    nonlinearRange_component_eq_zero hy (by linarith) k
  have hJ := jetCorrectedVelocityTerm_component_eq_zero (P.modifiedVelocity ψ)
    (P.modifiedStrain ψ) hy.2 hW₂ hF j
  have hst := stretchTerm_component_eq_zero (P.modifiedVelocity ψ) (P.modifiedStrain ψ) hW j
  -- the far region
  have hfar : y ∈ farRegion B.boxEdge := by
    refine ⟨hy, ?_⟩
    have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
        EuclideanSpace.real_norm_sq_eq y
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    have := hy.1
    have := hy.2
    have hY0 : 0 ≤ B.boxEdge := hy.1.le.trans hcon.1
    nlinarith [norm_nonneg y]
  -- the bad term
  have hK : ∀ f, |f.supWeight y * P.modifiedRemainder D.approx (S.remainder t).omega ψ₁ f y| ≤
      B.forcing.remainderBound energyThreshold y f := by
    intro f
    have he : P.modifiedRemainder D.approx (S.remainder t).omega ψ₁ f y =
        D.approx.remainder (S.remainder t).omega ψ₁ f y +
          D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f y := rfl
    rw [he, mul_add]
    exact (abs_add_le _ _).trans (add_le_add
      (C.velocityRemainder ⟨(S.remainder t).omega, 0, 0⟩ ψ₁ _ hE0 hodd hψ₁ hω y hy f)
      (C.nonlinearTableInputs.poissonVelocity f y hy))
  have hρ := growWeight_pos j hy
  obtain ⟨hprice, hrest⟩ := C.farField.growPieces_le (C.profileVelocity_bounds hP)
    C.forcing_nonneg j hfar ((mul_nonneg (abs_nonneg _) hρ.le).trans (C.residual.grow j y hy))
  unfold ResidualBudget.exteriorGrowRest at hrest
  have hBmod : |(P.modifiedBadTerm D.approx (S.remainder t) ψ₁).component j y| * growWeight j y ≤
      cap j :=
    (P.abs_modifiedBadTerm_mul_le D.approx (S.remainder t) ψ₁ hy hρ.le (X := 0)
      (fun k ↦ by rw [hW k, abs_zero, zero_mul]; rfl) hK j).trans
      hprice
  -- the local residual
  have hFl : |(P.localResidual D.approx).component j y| * growWeight j y ≤
      cap j := by
    have h1 := C.residual.grow j y hy
    have h3 := ((C.forcing_nonneg y hy).2.2.2.2 j)
    have h4 : 0 ≤ growWeight j y / decayWeight j y *
        (B.forcing.finiteRankNonlinear j y + B.forcing.residualOperator j y) :=
      mul_nonneg (div_nonneg hρ.le (decayWeight_pos j hy).le) (add_nonneg h3.1 h3.2)
    linarith
  -- the local residual operator: with `|b_m| ≤ q c_m E_*` on `[0, t]`, `q = 1 + K₁ δ ≤ 1 + K₁`,
  -- its table at `y` and the far-field row of the remainders
  have hRl : |(P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
      (S.finiteRankPart P D χ ν t)).component j y| * growWeight j y ≤
      (1 + K₁) * |cap j| := by
    have hq0 : 0 ≤ 1 + K₁ * δ := add_nonneg zero_le_one (mul_nonneg hK₁ hs.delta_pos.le)
    have hqK : 1 + K₁ * δ ≤ 1 + K₁ := add_le_add le_rfl
      (mul_le_of_le_one_right hK₁ (hδA.trans (inv_le_one_of_one_le₀ hνA)))
    have hRd := ht.abs_localResidualOperator_mul_decayWeight_le hP C hq0
      (hA ν hνA' δ hδA S t ht) j hy
    set c := (P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
      (S.finiteRankPart P D χ ν t)).component j y
    have hd' : decayWeight j y ≠ 0 := (decayWeight_pos j hy).ne'
    have hg : 0 ≤ growWeight j y / decayWeight j y :=
      div_nonneg hρ.le (decayWeight_pos j hy).le
    have h2 := (C.forcing_nonneg y hy).2.2.2.2 j
    have h4 : 0 ≤ (B.residual P).grow j y :=
      (mul_nonneg (abs_nonneg _) hρ.le).trans (C.residual.grow j y hy)
    have h6 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h2.1 :
      B.forcing.residualOperator j y ≤
        B.forcing.finiteRankNonlinear j y + B.forcing.residualOperator j y) hg
    have h5 : growWeight j y / decayWeight j y * B.forcing.residualOperator j y ≤
        cap j := by
      linarith only [hrest, h4, h6]
    calc |c| * growWeight j y = growWeight j y / decayWeight j y * (|c| * decayWeight j y) := by
          rw [show growWeight j y / decayWeight j y * (|c| * decayWeight j y) =
            |c| * (growWeight j y / decayWeight j y * decayWeight j y) by ring,
            div_mul_cancel₀ _ hd']
      _ ≤ growWeight j y / decayWeight j y * ((1 + K₁ * δ) * B.forcing.residualOperator j y) :=
          mul_le_mul_of_nonneg_left hRd hg
      _ = (1 + K₁ * δ) * (growWeight j y / decayWeight j y * B.forcing.residualOperator j y) := by
          ring
      _ ≤ (1 + K₁ * δ) * |cap j| :=
          mul_le_mul_of_nonneg_left (h5.trans (le_abs_self _)) hq0
      _ ≤ _ := mul_le_mul_of_nonneg_right hqK (abs_nonneg _)
  -- the sum
  have hsum : |S.planarTendency P D χ ν ψ₁ ψ j y t| * growWeight j y ≤ M := by
    have e : S.planarTendency P D χ ν ψ₁ ψ j y t =
        (P.modifiedBadTerm D.approx (S.remainder t) ψ₁).component j y +
          (P.localResidual D.approx).component j y -
          (P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
            (S.finiteRankPart P D χ ν t)).component j y := by
      rw [SplitHistory.planarTendency, hst, hJ]
      ring
    rw [e]
    set a := (P.modifiedBadTerm D.approx (S.remainder t) ψ₁).component j y
    set b := (P.localResidual D.approx).component j y
    set c := (P.localResidualOperator (residualOperator P D (S.coefficient P D χ ν) t)
      (S.finiteRankPart P D χ ν t)).component j y
    have hab : |a + b - c| ≤ |a| + |b| + |c| :=
      (abs_sub (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
    calc |a + b - c| * growWeight j y ≤ (|a| + |b| + |c|) * growWeight j y :=
          mul_le_mul_of_nonneg_right hab hρ.le
      _ = |a| * growWeight j y + |b| * growWeight j y + |c| * growWeight j y := by ring
      _ ≤ cap j + cap j +
            (1 + K₁) * |cap j| := add_le_add (add_le_add hBmod hFl) hRl
      _ ≤ M := by
          linarith only [hMj j, le_abs_self (cap j)]
  -- the weights
  have hψw := holderWeight_le_mul_rpow_mul_growWeight j hy hy1
  have hr : ‖y‖ ^ (-(1 / 32) : ℝ) ≤ ν ^ (-γ) :=
    (Real.rpow_le_rpow_of_nonpos hν0 (by linarith) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hσ : ν ^ (-γ) ≤ δ + ν ^ (-γ) := le_add_of_nonneg_left hs.delta_pos.le
  have hψ0 : 0 ≤ holderWeight j y := (holderWeight_pos j (ne_zero_of_mem_quadrant hy)).le
  have hμj0 : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hr0 : 0 ≤ ‖y‖ ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  rw [abs_mul, abs_of_nonneg hψ0]
  calc (holderScale j : ℝ) * (|S.planarTendency P D χ ν ψ₁ ψ j y t| * holderWeight j y)
      ≤ (holderScale j : ℝ) * (|S.planarTendency P D χ ν ψ₁ ψ j y t| *
          (600 * ‖y‖ ^ (-(1 / 32) : ℝ) * growWeight j y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψw (abs_nonneg _)) hμj0
    _ = (holderScale j : ℝ) * 600 * ‖y‖ ^ (-(1 / 32) : ℝ) *
          (|S.planarTendency P D χ ν ψ₁ ψ j y t| * growWeight j y) := by ring
    _ ≤ μ * 600 * ν ^ (-γ) * M := by
        have h2 : (holderScale j : ℝ) * 600 * ‖y‖ ^ (-(1 / 32) : ℝ) ≤ μ * 600 * ν ^ (-γ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hμj j) (by norm_num)) hr hr0 (by positivity)
        exact mul_le_mul h2 hsum (mul_nonneg (abs_nonneg _) hρ.le) (by positivity)
    _ = μ * 600 * M * ν ^ (-γ) := by ring
    _ ≤ μ * 600 * M * (δ + ν ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ μ * 600 * M)

end Euler.BoundaryBlowup
