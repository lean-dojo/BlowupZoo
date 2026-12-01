/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.EnergyDefs

/-!
# Two integrations by parts for the local energy identity

## Motivation

The local energy identity for a difference of solutions moves derivatives from the field to
the cutoff in the Laplacian term and in the transport term (question `unforced`). This
module proves the two identities, for the uniqueness step of the chain `space`.

## The idea

Let `φ` be smooth with compact support and `w` smooth. The integrand `φ w·Δw` equals
`-φ |∇w|² + (1/2) |w|² Δφ` plus the divergence of a smooth compactly supported vector field,
and the integral of such a divergence over `ℝ³` is zero. In the same way, for a smooth
divergence-free `v`, the integrand `φ w·(v·∇)w` equals `-(1/2) |w|² v·∇φ` plus a divergence.

## Main results

* **general lemma** `Breakdown.integral_mul_inner_sumSecondPartialsAt`: for `φ` smooth with compact
  support and `w` smooth,
  `∫ φ w·Δw = -∫ φ ∑ᵢ |∂ᵢw|² + (1/2) ∫ |w|² Δφ`.
* **general lemma** `Breakdown.integral_mul_inner_fderiv_transport`: if moreover `v` is smooth and
  divergence free, `∫ φ w·(v·∇)w = -(1/2) ∫ |w|² v·∇φ`.

Eighteen private lemmas define the two flux fields and verify the pointwise identities.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Uniqueness.EnergyDefs`.
`NavierStokes.Unforced.Uniqueness.LocalEnergy` uses both lemmas, and
`NavierStokes.Unforced.Frac.SpaceEnergy` reuses the second.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private theorem ibp_integrable_of_vanish {F : Type*} [NormedAddCommGroup F] {φ : Space → ℝ}
    {f : Space → F} (hφc : HasCompactSupport φ) (hf : Continuous f)
    (h : ∀ x, x ∉ tsupport φ → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hφc h)

private theorem ibp_iteratedFDeriv_out {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} {x : Space} (n : ℕ) (hx : x ∉ tsupport f) : iteratedFDeriv ℝ n f x = 0 := by
  by_contra h
  exact hx (support_iteratedFDeriv_subset n h)

private theorem ibp_fderiv_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} (hf : ContDiff ℝ ∞ f) (x e : Space) :
    fderiv ℝ (fun y => fderiv ℝ f y e) x e = iteratedFDeriv ℝ 2 f x ![e, e] := by
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x) (differentiableAt_const e)]
  simp

private def sspFlux (φ : Space → ℝ) (w : Space → Space) (i : Fin 3) (y : Space) : ℝ :=
  φ y * inner ℝ (w y) (fderiv ℝ w y (unitVector i)) - 1 / 2 * (‖w y‖ ^ 2 * fderiv ℝ φ y (unitVector i))

private theorem ibp_sspFlux_smooth {φ : Space → ℝ} {w : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (i : Fin 3) : ContDiff ℝ ∞ (sspFlux φ w i) :=
  (hφ.mul (hw.inner ℝ (contDiff_partial hw _))).sub
    (contDiff_const.mul ((hw.norm_sq ℝ).mul (contDiff_partial hφ _)))

private theorem ibp_sspFlux_deriv {φ : Space → ℝ} {w : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (i : Fin 3) (x : Space) :
    fderiv ℝ (sspFlux φ w i) x (unitVector i)
      = φ x * ‖fderiv ℝ w x (unitVector i)‖ ^ 2
        + φ x * inner ℝ (w x) (iteratedFDeriv ℝ 2 w x ![unitVector i, unitVector i])
        - 1 / 2 * (‖w x‖ ^ 2 * iteratedFDeriv ℝ 2 φ x ![unitVector i, unitVector i]) := by
  have hφ' := (hφ.differentiable (by simp) x).hasFDerivAt
  have hw' := (hw.differentiable (by simp) x).hasFDerivAt
  have hA' := ((contDiff_partial hw (unitVector i)).differentiable (by simp) x).hasFDerivAt
  have hB' := ((contDiff_partial hφ (unitVector i)).differentiable (by simp) x).hasFDerivAt
  have H : HasFDerivAt (sspFlux φ w i) _ x :=
    (hφ'.mul (hw'.inner ℝ hA')).sub ((hw'.norm_sq.mul hB').const_mul (1 / 2 : ℝ))
  rw [H.fderiv, ← ibp_fderiv_fderiv_apply hw, ← ibp_fderiv_fderiv_apply hφ]
  simp [fderivInnerCLM_apply]
  ring

private theorem ibp_ssp_pointwise {φ : Space → ℝ} {w : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (x : Space) :
    ∑ i, fderiv ℝ (sspFlux φ w i) x (unitVector i)
      = φ x * ∑ i, ‖fderiv ℝ w x (unitVector i)‖ ^ 2 + φ x * inner ℝ (w x) (sumSecondPartialsAt w x)
        - 1 / 2 * (‖w x‖ ^ 2 * FundSol.scalarSumSecondPartials φ x) := by
  simp only [ibp_sspFlux_deriv hφ hw, sumSecondPartialsAt, FundSol.scalarSumSecondPartials, FundSol.secondPartial,
    inner_sum, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem ibp_continuous_scalarSumSecondPartials {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (FundSol.scalarSumSecondPartials φ) := by
  have e : FundSol.scalarSumSecondPartials φ = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (unitVector i)) x (unitVector i) := by
    funext x
    simp [FundSol.scalarSumSecondPartials, FundSol.secondPartial, ibp_fderiv_fderiv_apply hφ]
  rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((contDiff_partial hφ _).continuous_fderiv (by simp)).clm_apply continuous_const

/-- For `φ` smooth with compact support and `w` smooth,
`∫ φ w·Δw = -∫ φ ∑ᵢ |∂ᵢw|² + (1/2) ∫ |w|² Δφ`. -/
theorem integral_mul_inner_sumSecondPartialsAt {φ : Space → ℝ} {w : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hw : ContDiff ℝ ∞ w) :
    ∫ x, φ x * inner ℝ (w x) (sumSecondPartialsAt w x) =
      -(∫ x, φ x * ∑ i, ‖fderiv ℝ w x (unitVector i)‖ ^ 2)
        + (1 / 2) * ∫ x, ‖w x‖ ^ 2 * FundSol.scalarSumSecondPartials φ x := by
  have hsum := integral_sum_fderiv_eq_zero (h := sspFlux φ w) (ibp_sspFlux_smooth hφ hw)
    (fun i => HasCompactSupport.intro hφc (fun x hx => by
      simp [sspFlux, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]))
  simp only [ibp_ssp_pointwise hφ hw] at hsum
  have hP : Integrable (fun x => φ x * ∑ i, ‖fderiv ℝ w x (unitVector i)‖ ^ 2) :=
    ibp_integrable_of_vanish hφc (hφ.continuous.mul (continuous_finsetSum _ fun i _ =>
      ((contDiff_partial hw _).continuous.norm.pow 2)))
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hQ : Integrable (fun x => φ x * inner ℝ (w x) (sumSecondPartialsAt w x)) :=
    ibp_integrable_of_vanish hφc (hφ.continuous.mul (hw.continuous.inner (continuous_sumSecondPartialsAt hw)))
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hR : Integrable (fun x => ‖w x‖ ^ 2 * FundSol.scalarSumSecondPartials φ x) :=
    ibp_integrable_of_vanish hφc ((hw.continuous.norm.pow 2).mul (ibp_continuous_scalarSumSecondPartials hφ))
      (fun x hx => by
        simp [FundSol.scalarSumSecondPartials, FundSol.secondPartial, ibp_iteratedFDeriv_out 2 hx])
  have hPQ : Integrable (fun x => φ x * ∑ i, ‖fderiv ℝ w x (unitVector i)‖ ^ 2
      + φ x * inner ℝ (w x) (sumSecondPartialsAt w x)) := hP.add hQ
  rw [integral_sub hPQ (hR.const_mul _), integral_add hP hQ, integral_const_mul] at hsum
  linarith

private def transFlux (φ : Space → ℝ) (w v : Space → Space) (i : Fin 3) (y : Space) : ℝ :=
  φ y * ‖w y‖ ^ 2 * v y i

private theorem ibp_transFlux_smooth {φ : Space → ℝ} {w v : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    ContDiff ℝ ∞ (transFlux φ w v i) :=
  (hφ.mul (hw.norm_sq ℝ)).mul (by exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hv)

private theorem ibp_transFlux_deriv {φ : Space → ℝ} {w v : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (i : Fin 3) (x e : Space) :
    fderiv ℝ (transFlux φ w v i) x e
      = φ x * ‖w x‖ ^ 2 * (fderiv ℝ v x e) i
        + v x i * (φ x * (2 * inner ℝ (w x) (fderiv ℝ w x e)) + ‖w x‖ ^ 2 * fderiv ℝ φ x e) := by
  have hφ' := (hφ.differentiable (by simp) x).hasFDerivAt
  have hw' := (hw.differentiable (by simp) x).hasFDerivAt
  have hv' := (hv.differentiable (by simp) x).hasFDerivAt
  have hvi : HasFDerivAt (fun y => v y i) ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ v x)) x :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hv'
  have H : HasFDerivAt (transFlux φ w v i) _ x := (hφ'.mul hw'.norm_sq).mul hvi
  rw [H.fderiv]
  simp
  ring

private theorem ibp_trans_pointwise {φ : Space → ℝ} {w v : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (x : Space) :
    ∑ i, fderiv ℝ (transFlux φ w v i) x (unitVector i)
      = φ x * ‖w x‖ ^ 2 * divergenceAt v x
        + (2 * (φ x * inner ℝ (w x) (fderiv ℝ w x (v x)))
          + ‖w x‖ ^ 2 * inner ℝ (v x) (gradientAt φ x)) := by
  have e1 : fderiv ℝ w x (v x) = ∑ i, v x i • fderiv ℝ w x (unitVector i) := by
    conv_lhs => rw [← sum_coord (v x)]
    simp [map_sum, map_smul]
  have e2 : inner ℝ (v x) (gradientAt φ x) = ∑ i, v x i * fderiv ℝ φ x (unitVector i) := by
    simp only [gradientAt, inner_sum, inner_smul_right, unitVector, EuclideanSpace.inner_single_right]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  rw [e1, e2, divergenceAt, inner_sum]
  simp only [inner_smul_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [ibp_transFlux_deriv hφ hw hv]; ring

/-- For `φ` smooth with compact support, `w` smooth and `v` smooth and divergence free,
`∫ φ w·(v·∇)w = -(1/2) ∫ |w|² v·∇φ`. -/
theorem integral_mul_inner_fderiv_transport {φ : Space → ℝ} {v w : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, divergenceAt v x = 0) (hw : ContDiff ℝ ∞ w) :
    ∫ x, φ x * inner ℝ (w x) (fderiv ℝ w x (v x)) =
      -(1 / 2) * ∫ x, ‖w x‖ ^ 2 * inner ℝ (v x) (gradientAt φ x) := by
  have hsum := integral_sum_fderiv_eq_zero (h := transFlux φ w v) (ibp_transFlux_smooth hφ hw hv)
    (fun i => HasCompactSupport.intro hφc (fun x hx => by
      simp [transFlux, image_eq_zero_of_notMem_tsupport hx]))
  simp only [ibp_trans_pointwise hφ hw hv, hdiv, mul_zero, zero_add] at hsum
  have hP : Integrable (fun x => φ x * inner ℝ (w x) (fderiv ℝ w x (v x))) :=
    ibp_integrable_of_vanish hφc (hφ.continuous.mul (hw.continuous.inner
      ((hw.continuous_fderiv (by simp)).clm_apply hv.continuous)))
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hG : Continuous (gradientAt φ) := continuous_finsetSum _ fun i _ =>
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const
  have hR : Integrable (fun x => ‖w x‖ ^ 2 * inner ℝ (v x) (gradientAt φ x)) :=
    ibp_integrable_of_vanish hφc ((hw.continuous.norm.pow 2).mul (hv.continuous.inner hG))
      (fun x hx => by simp [gradientAt, fderiv_of_notMem_tsupport ℝ hx])
  have hP2 : Integrable (fun x => 2 * (φ x * inner ℝ (w x) (fderiv ℝ w x (v x)))) := hP.const_mul _
  rw [integral_add hP2 hR, integral_const_mul] at hsum
  linarith

end Breakdown
