/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveNodes
public import NavierStokes.Unforced.Space.Measure

/-!
# A weak second derivative is symmetric

The weak second derivative `HW` of a model profile is symmetric almost everywhere, which the energy
identity and the vorticity equation need.
`Breakdown.CoerciveWeak.weakSecondDerivSymmetricHolds_proof` shows that, for every model with
`IsWeakSecondDerivState W HW D` and every time `σ`, `HW σ y a b = HW σ y b a` for almost every `y`
and all vectors `a`, `b`. The proof integrates by parts twice against a test function, whose second
derivative is symmetric. `NavierStokes.Unforced.Cert.ExtendedCoerciveMain` gets the energy identity
from it, and `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsModeIdentity` and
`NavierStokes.Unforced.Solution` use it too.

## Motivation

The model profile of an extended certificate has a second derivative `HW` only in the weak
sense: `HW` is a field of bilinear maps whose columns are weak gradients of the columns of
`∇W`. The energy identity and the vorticity equation need `HW(a, b) = HW(b, a)`. This module
proves it almost everywhere. It serves the coercive estimate of a certificate (question
`unforced`); the chains coercive, cell and fractional reach it.

## The idea

Fix a time and a test function `φ`. By the definition of the weak gradient, the integral of
`φ HW(eᵢ, eⱼ)` is minus the integral of `∂ᵢφ ∂ⱼW`. The profile is continuously
differentiable, so a second integration by parts gives the integral of `∂ᵢ∂ⱼφ W`. This is
symmetric in `i` and `j` because the second derivative of a smooth function is symmetric. So
`HW(eᵢ, eⱼ)` and `HW(eⱼ, eᵢ)` have the same integral against every test function, and they
are locally integrable; hence they agree almost everywhere. A bilinear map that is symmetric
on the basis vectors is symmetric.

## Main results

* **all** `Breakdown.CoerciveWeak.weakSecondDerivSymmetricHolds_proof`: the proposition
  `WeakSecondDerivSymmetricHolds`. For every model `W` with weak second derivative `HW`
  (`IsWeakSecondDerivState W HW D`) and every time `σ`, for almost every `y` and all vectors
  `a`, `b`: `HW σ y a b = HW σ y b a`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.SecondDerivSymm.pairing_eq`: for a test
  function `φ` and a continuously differentiable field `f` on `ℝ³`, the integral of `∂ᵢφ ∂ⱼf` is
  minus the integral of `∂ᵢ∂ⱼφ f`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.SecondDerivSymm.integral_smul_fderiv_of_test`:
  for a smooth `ψ` with compact support and a continuously differentiable `f`, the integral
  of `ψ ∂_e f` is minus the integral of `∂_e ψ f`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.SecondDerivSymm.bilinear_symm_of_basis`: a
  bilinear map on `ℝ³` that is symmetric on the coordinate vectors is symmetric.

And 2 further lemmas.

## Relations

The proposition is defined in `NavierStokes.Unforced.Cert.ExtendedCoerciveNodes`. The theorem
is the headline theorem `Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm` of
`NavierStokes.Unforced.Solution`, gives the energy identity in
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain`, and is used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsModeIdentity`. Lemmas of the module are
used by `NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuPressure` and
`NavierStokes.Unforced.FracCell.ModelFormParts`.

## What stays open

Nothing: the statement holds for every model with a weak second derivative. The symmetry is
almost everywhere, at each time.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.SecondDerivSymm

/-- For a smooth `ψ` with compact support and a continuously differentiable `f`, the integral of
`ψ ∂_e f` is minus the integral of `∂_e ψ f`. -/
theorem integral_smul_fderiv_of_test {f : Space → Space} (hf : ContDiff ℝ 1 f)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (e : Space) :
    ∫ y, ψ y • fderiv ℝ f y e = -∫ y, fderiv ℝ ψ y e • f y := by
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · apply Continuous.integrable_of_hasCompactSupport
    · exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hf.continuous
    · exact (hc.fderiv_apply (𝕜 := ℝ) e).smul_right
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hψ.continuous.smul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact hc.smul_right
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hψ.continuous.smul hf.continuous
    · exact hc.smul_right
  · exact fun x _ => (hψ.differentiable (by simp)) x
  · exact fun x _ => (hf.differentiable (by simp)) x

theorem fderiv_fderiv_apply {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (e v y : Space) :
    fderiv ℝ (fun x => fderiv ℝ φ x e) y v = fderiv ℝ (fderiv ℝ φ) y v e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

/-- For a test function `φ` and a continuously differentiable field `f` on `ℝ³`, the integral of
`∂ᵢφ ∂ⱼf` is minus the integral of `∂ᵢ∂ⱼφ f`. -/
theorem pairing_eq {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {f : Space → Space} (hf : ContDiff ℝ 1 f) (i j : Fin 3) :
    ∫ y, fderiv ℝ φ y (unitVector i) • fderiv ℝ f y (unitVector j) =
      -∫ y, fderiv ℝ (fderiv ℝ φ) y (unitVector i) (unitVector j) • f y := by
  have hψ : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (unitVector i)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [integral_smul_fderiv_of_test hf hψ (hc.fderiv_apply (𝕜 := ℝ) (unitVector i)) (unitVector j)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [fderiv_fderiv_apply hφ, (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (unitVector j) (unitVector i)]

/-- A bilinear map on `ℝ³` that is symmetric on the coordinate vectors is symmetric. -/
theorem bilinear_symm_of_basis {A : Space →L[ℝ] Space →L[ℝ] Space}
    (h : ∀ i j : Fin 3, A (unitVector i) (unitVector j) = A (unitVector j) (unitVector i))
    (a b : Space) : A a b = A b a := by
  have hx : ∀ x : Space, x = ∑ i : Fin 3, x i • unitVector i := fun x => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    simp [unitVector]
  rw [hx a, hx b]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h, mul_comm]

end Internal.SecondDerivSymm

open Internal.SecondDerivSymm in
/-- The weak second derivative `HW` of a model `W` is symmetric: at every time `σ`,
`HW σ y a b = HW σ y b a` for almost every `y` and all vectors `a`, `b`. Here
`IsWeakSecondDerivState W HW D` holds, and this is the proposition `WeakSecondDerivSymmetricHolds`.
-/
theorem weakSecondDerivSymmetricHolds_proof : WeakSecondDerivSymmetricHolds := by
  intro W HW D hW σ
  have hf : ContDiff ℝ 1 (W σ) :=
    hW.smooth.comp ((contDiff_const (c := σ)).prodMk contDiff_id)
  have hij : ∀ i j : Fin 3,
      ∀ᵐ y, HW σ y (unitVector i) (unitVector j) = HW σ y (unitVector j) (unitVector i) := by
    intro i j
    obtain ⟨-, hLj, hj⟩ := hW.secondDeriv_weak σ j
    obtain ⟨-, hLi, hi⟩ := hW.secondDeriv_weak σ i
    refine ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_apply hLj (unitVector i))
      (locallyIntegrable_apply hLi (unitVector j)) fun φ hφ hc => ?_
    have e1 := hj φ ⟨hφ, hc⟩ i
    have e2 := hi φ ⟨hφ, hc⟩ j
    simp only [ContinuousLinearMap.flip_apply] at e1 e2
    rw [e1, e2, pairing_eq hφ hc hf i j, pairing_eq hφ hc hf j i]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [(hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (unitVector i) (unitVector j)]
  have hall : ∀ᵐ y, ∀ i j : Fin 3,
      HW σ y (unitVector i) (unitVector j) = HW σ y (unitVector j) (unitVector i) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hij i
  filter_upwards [hall] with y hy a b
  exact bilinear_symm_of_basis hy a b

end CoerciveWeak

end Breakdown
