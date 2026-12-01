/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsSlice
import PDE.Analysis.Complex.Definitions

/-!
# The trilinear form under dilation

Besides pairings with test fields, the weak form contains the trilinear form on the diagonal, tested
with a field `ψ`, and the dilation to physical variables has to pass through it as well.
`Breakdown.WeakProfile.trilinearDilate_holds` moves the dilation to the test field: for `μ > 0` and
`x` in `X`, `trilinear (dilX μ x) (dilX μ x) ψ = trilinear x x ψ_μ` with `ψ_μ(y) = ψ(y / √μ)`. The
proposition `TrilinearDilate` has `VelocityWeakGradient` as a hypothesis, which the proof does not
use. `NavierStokes.Unforced.Weak.Main` and `NavierStokes.Unforced.CertTorus.TopStatements` use it.

## Motivation

The change from self-similar variables to physical variables dilates the curve in the Hilbert
space. The weak form contains the trilinear form on the diagonal, tested with a field. This
module moves the dilation from the curve to the test field. It serves the step from a weak
profile to an orbit, for the breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

The trilinear form of `x`, `x` and `ψ` is `∫ ∑ⱼ vⱼ (∂ⱼx · ψ)`, with `v` the velocity of `x`. For
the dilated element `D(μ) x` the velocity is `√μ v(√μ y)` and the partial derivatives are
`μ (∂ⱼx)(√μ y)`. The change of variables `z = √μ y` has the Jacobian `μ^{-3/2}`, which cancels
the factor `μ^{3/2}` of the integrand, and `ψ` becomes `ψ(z / √μ)`.

## Main results

* **all** `Breakdown.WeakProfile.trilinearDilate_holds`: for every `μ > 0`, every `x` in `X` and
  every test field `ψ`, the trilinear form of `D(μ) x`, `D(μ) x` and `ψ` equals the trilinear form
  of `x`, `x` and `ψ_μ`, with `ψ_μ(y) = ψ(y / √μ)`. The proposition `TrilinearDilate` states this
  under the hypothesis `VelocityWeakGradient`.

## Relations

Uses the proposition `Breakdown.WeakProfile.TrilinearDilate` of
`NavierStokes.Unforced.Weak.StatementsSlice` and the covariance of the velocity and of the
partial derivatives under dilation, from the folder `FreqTr`. Used by
`NavierStokes.Unforced.Weak.Main` and `NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

Nothing: the identity is proved for every element of `X`.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.WeakProfile

open Freq

/-- If `VelocityWeakGradient` holds, the trilinear form on the diagonal of a dilated element equals
that of the element with the test field rescaled. That is,
`trilinear (dilX μ x) (dilX μ x) ψ = trilinear x x ψ_μ` with `ψ_μ(y) = ψ(y / √μ)`, for every
`μ > 0`, every `x` in `X` and every test field `ψ`. This is the proposition `TrilinearDilate`, and
`VelocityWeakGradient` says that `partialX j x` is the weak derivative `∂ⱼ` of `velocity x`. -/
theorem trilinearDilate_holds : TrilinearDilate := by
  intro _ μ hμ x ψ _
  have hc : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have h3 : Real.sqrt μ ^ 3 = μ * Real.sqrt μ := by rw [pow_succ, Real.sq_sqrt hμ.le]
  unfold trilinear
  have hU := velocityCov_holds.2 μ hμ x
  have hV : ∀ᵐ y ∂volume, ∀ j : Fin 3, (partialX j (dilX μ x) : Space → Space) y =
      μ • (partialX j x : Space → Space) (Real.sqrt μ • y) :=
    ae_all_iff.2 (fun j =>
      Internal.BilinDilate.partialX_dilX dilation_holds Breakdown.Freq.fieldOpRealized hμ j x)
  let G : Space → ℝ := fun z => ∑ j : Fin 3, (velocity x : Space → Space) z j *
    inner ℝ ((partialX j x : Space → Space) z) (spaceScale (Real.sqrt μ)⁻¹ ψ z)
  have e1 : (fun y => ∑ j : Fin 3, (velocity (dilX μ x) : Space → Space) y j *
      inner ℝ ((partialX j (dilX μ x) : Space → Space) y) (ψ y)) =ᵐ[volume]
      fun y => Real.sqrt μ ^ 3 * G (Real.sqrt μ • y) := by
    filter_upwards [hU, hV] with y h1 h2
    simp only [G, spaceScale, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h1, h2 j, dilateField, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left, h3]
    ring
  have e2 : ∫ y, Real.sqrt μ ^ 3 * G (Real.sqrt μ • y) = ∫ z, G z := by
    rw [integral_const_mul, Measure.integral_comp_smul, finrank_euclideanSpace, Fintype.card_fin,
      smul_eq_mul, abs_of_pos (by positivity)]
    field_simp
  exact (integral_congr_ae e1).trans e2

end Breakdown.WeakProfile
