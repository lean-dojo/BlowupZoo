/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolKernel

/-!
# The Newtonian potential of a smooth compactly supported function is smooth

For a smooth function `g` with compact support, the Newtonian potential of `g` is smooth, and
derivatives commute with it. `Breakdown.FundSol.contDiff_potential` gives the smoothness and
`Breakdown.FundSol.secondPartial_potential` the rule `∂ᵢ∂ⱼ (potential g) = potential (∂ᵢ∂ⱼ g)`. On
such functions the potential is also additive, and it commutes with real multiples. The smoothness
is used in 18 other modules, among them `NavierStokes.Unforced.Uniqueness.FundSolByParts`.

## Motivation

The potential of the source that replaces the pressure is differentiated twice in the local
energy argument. Is it smooth, and do derivatives commute with the potential?
(question `unforced`) The module proves this, for the uniqueness step of the chain `space`.

## The idea

The potential is the convolution of `g` with the locally integrable kernel. When `g` is
smooth with compact support, the convolution can be differentiated under the integral with
the derivative on `g`. So the potential is smooth and its derivative in a direction is the
potential of the derivative of `g` in that direction. Applying this twice gives the rule for
second partial derivatives. The potential is linear in `g`.

## Main results

* **general lemma** `Breakdown.FundSol.contDiff_potential`: for `g` smooth with compact support the
  potential of `g` is smooth.
* **general lemma** `Breakdown.FundSol.fderiv_potential`: the derivative of the potential in the
  direction `v` is the potential of the derivative of `g` in the direction `v`.
* **general lemma** `Breakdown.FundSol.secondPartial_potential`:
  `∂ᵢ∂ⱼ (potential g) = potential (∂ᵢ∂ⱼ g)`.
* **general lemma** `Breakdown.FundSol.potential_add`, `Breakdown.FundSol.potential_smul`: the
  potential is additive on smooth compactly supported functions and commutes with real
  multiples.

Four private lemmas treat functions of class `C¹` and directional derivatives.

* **general lemma** `Breakdown.hasCompactSupport_secondPartial`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.FundSol.locallyIntegrable_kernel` of
`NavierStokes.Unforced.Uniqueness.FundSolKernel`. `contDiff_potential` is used in eighteen
modules, among them the pressure modules of this folder and of the folders `Frac` and
`CertTorus`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FundSol

private lemma fderiv_potential_of_contDiff_one {g : Space → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (x v : Space) :
    fderiv ℝ (potential g) x v = potential (fun y => fderiv ℝ g y v) x := by
  have h := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hg
    locallyIntegrable_kernel x
  have hex := (hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL Space) (hg.continuous_fderiv one_ne_zero)
    locallyIntegrable_kernel x
  unfold potential
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex, convolution_def]
  rfl

private lemma fderiv_apply_const {f : Space → Space →L[ℝ] ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (v w : Space) :
    fderiv ℝ (fun y => f y v) x w = fderiv ℝ f x w v := by
  rw [fderiv_clm_apply hf (differentiableAt_const v)]
  simp

lemma hasCompactSupport_fderiv_apply {g : Space → ℝ} (hc : HasCompactSupport g)
    (v : Space) : HasCompactSupport (fun y => fderiv ℝ g y v) :=
  (hc.fderiv ℝ).comp_left (g := fun A : Space →L[ℝ] ℝ => A v) rfl

/-- For `g` smooth with compact support the potential of `g` is smooth. -/
theorem contDiff_potential {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (potential g) :=
  hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hg locallyIntegrable_kernel

/-- For `g` smooth with compact support, the derivative of the potential of `g` in the direction `v`
is the potential of the derivative of `g` in that direction. -/
theorem fderiv_potential {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (x v : Space) : fderiv ℝ (potential g) x v = potential (fun y => fderiv ℝ g y v) x :=
  fderiv_potential_of_contDiff_one (hg.of_le (WithTop.coe_le_coe.2 le_top)) hc x v

/-- For `g` smooth with compact support, `∂ᵢ∂ⱼ (potential g) = potential (∂ᵢ∂ⱼ g)`. -/
theorem secondPartial_potential {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i j : Fin 3) (x : Space) :
    secondPartial (potential g) i j x = potential (secondPartial g i j) x := by
  have hP := contDiff_potential hg hc
  have hdP : Differentiable ℝ (fderiv ℝ (potential g)) :=
    (hP.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have hdg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have hfun : (fun y => fderiv ℝ (potential g) y (unitVector j)) =
      potential (fun y => fderiv ℝ g y (unitVector j)) :=
    funext fun y => fderiv_potential hg hc y (unitVector j)
  have hsec : secondPartial g i j =
      fun y => fderiv ℝ (fun z => fderiv ℝ g z (unitVector j)) y (unitVector i) := by
    funext y
    rw [secondPartial, iteratedFDeriv_two_apply, fderiv_apply_const (hdg y)]
    simp
  rw [secondPartial, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← fderiv_apply_const (hdP x), hfun, hsec,
    fderiv_potential (smooth_dir_scalar hg _) (hasCompactSupport_fderiv_apply hc _)]

theorem potential_add {g h : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    potential (g + h) = potential g + potential h :=
  ConvolutionExists.add_distrib
    (hgc.convolutionExists_left _ hg.continuous locallyIntegrable_kernel)
    (hhc.convolutionExists_left _ hh.continuous locallyIntegrable_kernel)

theorem potential_smul (c : ℝ) (g : Space → ℝ) : potential (c • g) = c • potential g :=
  smul_convolution

end Breakdown.FundSol

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- If `θ : ℝ³ → ℝ` is smooth with compact support, then `FundSol.secondPartial θ i j` has
compact support for all indices `i` and `j`. It is a directional derivative of a directional
derivative of `θ`. -/
theorem hasCompactSupport_secondPartial {θ : Space → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (i j : Fin 3) :
    HasCompactSupport (FundSol.secondPartial θ i j) := by
  have e : FundSol.secondPartial θ i j =
      fun x => fderiv ℝ (fun y => fderiv ℝ θ y (unitVector j)) x (unitVector i) := by
    funext x; exact FundSol.secondPartial_eq hθ i j x
  rw [e]; exact FundSol.hasCompactSupport_fderiv_apply (FundSol.hasCompactSupport_fderiv_apply hc _) _

end Breakdown
