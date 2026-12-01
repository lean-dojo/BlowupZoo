/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.RawScaling

/-!
# The bounds (4.68) and (4.69) from bounds of the raw field

## Motivation

(4.68) and (4.69) of arXiv:2509.25116v3 (p. 42) bound the normalized eigenfunction `v̄` at every
point and its gradient away from the origin: `‖v̄‖_∞ ≤ 0.0319` and `‖∇v̄‖_∞ ≤ 0.0432`. A
computation works with the
stored field `v_raw` of `up_eig.mat`, and `v̄ = v_raw / ‖v_raw‖_{L²}`. Which bounds of the raw
field give the two statements?

## The idea

Two for each: a number `c` with `0 < c ≤ ‖v_raw‖_{L²}`, and the pointwise bound
`|v_raw(x)| ≤ 0.0319 c`, or `|∇v_raw(x)| ≤ 0.0432 c` in the Frobenius norm away from the
origin. Dividing by the norm divides both sides, and the derivative of a constant multiple is
the multiple of the derivative, with no hypothesis on the field. In the form that a certificate
proves, `c = √m` for a lower bound `m` of the mass `∫ |v_raw|²`.

## Main results

All for one example, the November eigenfunction.

* `November.sqrt_le_rawNorm`: `√m ≤ ‖v_raw‖_{L²}` from `m ≤ ∫ |v_raw|²`.
* `November.norm_vbar_le_of_bounds`, `November.norm_vbar_le_of_mass`: (4.68) from the pointwise
  bound of `v_raw` and a lower bound of its norm, or of its mass.
* `November.fderiv_vbar`: `∇v̄ = ∇v_raw / ‖v_raw‖_{L²}` at every point.
* `November.norm_grad_vbar_le_of_bounds`, `November.norm_grad_vbar_le_of_mass`: (4.69) from a bound
  of the Frobenius norm of `∇v_raw(x)` at every `x ≠ 0` and a lower bound of the norm, or of the
  mass, of `v_raw`.

## Relations

`November.NormVbarLe`, `NormGradVbarLe`, `vbar` and `rawNorm` are those of
`Candidates/Eigenpair.lean`. The lower bound of the norm is
`PDE.Analysis.sqrt_le_toReal_eLpNorm_two` (staged in
`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/Normalize.lean`), and the derivative of a multiple is
Mathlib's `fderiv_const_smul_field`. `Candidates/RawScaling.lean` has the twin for (4.66),
`rawResidualBound_of_integrals`. For the November field the lower bound of the mass comes from the
row checks of the (4.66) certificate (`le_integral_inner_rawVelocity_of_rowChecks`,
`ExactCert/EigenResidual/Final.lean`), and `ExactCert/EigenResidual/SupNorms.lean` states the two
bounds from the row checks and one pointwise bound each.

## What stays open

The two pointwise bounds of the raw field are not proved here. The one of the field is
`EigenResidual.norm_rawVelocity_le` (`ExactCert/EigenResidual/SupBound.lean`), which gives
(4.68) from the row checks. The one of the gradient is
`EigenResidual.sqrt_sum_norm_sq_fderiv_rawVelocity_le` (`ExactCert/EigenResidual/GradBound.lean`),
which gives (4.69) from the row checks. A float survey of the node values
(`Computation/Exact/check-eigen-sup.py`, not a proof) finds `|v_raw| ≤ 0.028461` at the nodes of
the grid of the (4.66) certificate and `|∇v_raw| ≤ 0.038317` at its nodes off the axis
(`0 < β < π/2`, `θ > 0`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory SpectralProfile
open scoped ENNReal RealInnerProductSpace

/-- **The norm of the raw field from its mass.** If `m ≤ ∫ |v_raw|²` for a real number `m`, then
`√m ≤ ‖v_raw‖_{L²}`. -/
theorem sqrt_le_rawNorm {m : ℝ}
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫) :
    √m ≤ rawNorm :=
  PDE.Analysis.sqrt_le_toReal_eLpNorm_two memLp_rawEigenfunction.aestronglyMeasurable
    memLp_rawEigenfunction.eLpNorm_ne_top (by
      rw [lintegral_sq_eq_ofReal_integral_inner memLp_rawEigenfunction]
      exact ENNReal.ofReal_le_ofReal hmass)

/-- **(4.68) from two bounds of the raw field.** If `0 < c ≤ ‖v_raw‖_{L²}` and
`|v_raw(x)| ≤ 0.0319 c` at every point `x`, then `|v̄(x)| ≤ 0.0319` at every point, which is
(4.68) of arXiv:2509.25116v3 (p. 42). -/
theorem norm_vbar_le_of_bounds {c : ℝ} (hc : 0 < c) (hmass : c ≤ rawNorm)
    (hsup : ∀ x : ℝ^3, ‖rawEigenfunction.cartesianVelocity x‖ ≤ 319 / 10000 * c) : NormVbarLe := by
  intro x
  have hpos : 0 < rawNorm := hc.trans_le hmass
  rw [vbar, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos]
  refine (hsup x).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hmass (by norm_num)

/-- **(4.68) from the mass and a pointwise bound of the raw field.** If `m ≤ ∫ |v_raw|²` for a
number `m > 0` and `|v_raw(x)| ≤ 0.0319 √m` at every point, then (4.68) holds. This is the form
that the certificate proves: the mass is a node sum, and the pointwise bound is a bound at the
nodes of a grid with a remainder (`EigenResidual.norm_rawVelocity_le`). -/
theorem norm_vbar_le_of_mass {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫)
    (hsup : ∀ x : ℝ^3, ‖rawEigenfunction.cartesianVelocity x‖ ≤ 319 / 10000 * √m) : NormVbarLe :=
  norm_vbar_le_of_bounds (Real.sqrt_pos.2 hm) (sqrt_le_rawNorm hmass) hsup

/-- **The gradient of the normalized field**: `∇v̄(x) = ∇v_raw(x) / ‖v_raw‖_{L²}` at every
point `x`, with no hypothesis on the field at `x`. -/
theorem fderiv_vbar (x : ℝ^3) :
    fderiv ℝ vbar x = rawNorm⁻¹ • fderiv ℝ rawEigenfunction.cartesianVelocity x := by
  have h : vbar = rawNorm⁻¹ • rawEigenfunction.cartesianVelocity := rfl
  rw [h, fderiv_const_smul_field]
  rfl

/-- **(4.69) from two bounds of the raw field.** If `0 < c ≤ ‖v_raw‖_{L²}` and the Frobenius
norm of `∇v_raw(x)` is at most `0.0432 c` at every point `x ≠ 0`, then the Frobenius norm of
`∇v̄(x)` is at most `0.0432` there, which is (4.69) of arXiv:2509.25116v3 (p. 42). -/
theorem norm_grad_vbar_le_of_bounds {c : ℝ} (hc : 0 < c) (hmass : c ≤ rawNorm)
    (hsup : ∀ x : ℝ^3, x ≠ 0 → √(∑ i : Fin 3,
      ‖fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2) ≤
        432 / 10000 * c) : NormGradVbarLe := by
  intro x hx
  have hpos : 0 < rawNorm := hc.trans_le hmass
  have e : ∀ i : Fin 3, ‖fderiv ℝ vbar x (EuclideanSpace.single i 1)‖ ^ 2 = rawNorm⁻¹ ^ 2 *
      ‖fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2 :=
    fun i ↦ by
      rw [fderiv_vbar, smul_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hpos.le), mul_pow]
  rw [Finset.sum_congr rfl fun i _ ↦ e i, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos]
  refine (hsup x hx).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hmass (by norm_num)

/-- **(4.69) from the mass and a pointwise bound of the gradient of the raw field.** If
`m ≤ ∫ |v_raw|²` for a number `m > 0` and the Frobenius norm of `∇v_raw(x)` is at most
`0.0432 √m` at every point `x ≠ 0`, then (4.69) holds. -/
theorem norm_grad_vbar_le_of_mass {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫)
    (hsup : ∀ x : ℝ^3, x ≠ 0 → √(∑ i : Fin 3,
      ‖fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2) ≤
        432 / 10000 * √m) : NormGradVbarLe :=
  norm_grad_vbar_le_of_bounds (Real.sqrt_pos.2 hm) (sqrt_le_rawNorm hmass) hsup

end NavierStokes.Nonuniqueness.Exact.November
