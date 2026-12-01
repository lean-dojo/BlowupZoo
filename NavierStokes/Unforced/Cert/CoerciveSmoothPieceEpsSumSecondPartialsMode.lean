/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsField
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsCurl
public import NavierStokes.Unforced.Cert.CoerciveCurlEnergy
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentitySumSecondPartials
public import NavierStokes.Unforced.Cert.CoerciveStretch

/-!
# The modes of the curl of a smooth perturbation: derivatives and Laplacian

The Laplacian term of the curl estimates is integrated by parts inside one mode of `ω = curl v`, for
a smooth perturbation `v`.
`Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.curl_sumSecondPartials_mode` shows that
the curl mode `ι` of `-Δv` is `-(Δp + i Δq)`, where `p` and `q` are the real and imaginary parts of
`ω_ι`. The other four theorems show that `p` and `q` are `C²` in space and give their derivatives by
the mode of `∇²v`. `NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartialsModes` uses all
five.

## Motivation

The Laplacian term of the curl estimates is integrated by parts inside one mode. This needs
the modes of `ω = curl v` as twice differentiable functions of space, their first derivatives
in terms of the modes of `∇²v`, and the mode of `curl(-Δv)` as minus the Laplacian of the mode
of `ω`. This module proves the three facts. It serves the coercive theorems (chains coercive
and cell; question `unforced`).

## The idea

The curl mode `curlOfGrad (modeGrad ι ∇v)` is the mode of the smooth field `curl v`. So its
real and imaginary parts are `C²` in space, and their Laplacians are the parts of the mode of
`Δ(curl v)`, by the theorem on the Laplacian of a mode. Since `curl(-Δv) = -Δ(curl v)`, the
curl mode of `-Δv` is `-(Δp + i Δq)` for the real part `p` and the imaginary part `q` of
`ω_ι`. The derivative of `p` and `q` in the direction `e_l` is the column `l` of the real and
imaginary part of `curlGradOfSecondDeriv` of the mode of `∇²v`, because the derivative of a
mode is the mode of the derivative.

## Main results

All five theorems are for a smooth perturbation `v`, every mode `ι` and every `σ`.

* **all** `Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.vortRe_contDiff`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.vortIm_contDiff`: the real and
  the imaginary part of `y ↦ ω_ι(σ, y)` are `C²`.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.fderiv_vortRe_apply`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.fderiv_vortIm_apply`: their
  derivatives in the direction `e_l` are the real and the imaginary part of the column `l` of
  `curlGradOfSecondDeriv (modeSecondDeriv ι ∇²v)`.
* **all** `Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.curl_sumSecondPartials_mode`:
  the curl mode `ι` of `-Δv` is `-(Δp + i Δq)` with `p`, `q` the real and imaginary part of
  `ω_ι`.

The module has no further public declarations; nine private lemmas treat the curl as a
linear map and the smoothness of the fields.

## Relations

The module uses
`Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.field_mode_sumSecondPartials` and
`Breakdown.Coercive.Internal.SmoothPieceEpsSumSecondPartials.vort_negSumSecondPartials`.
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSumSecondPartialsModes` uses the five theorems
for the Laplacian term of the curl estimates.

## What stays open

Nothing: the theorems hold for every smooth perturbation.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEpsSumSecondPartials

private def crossMap (j : Fin 3) : Space →L[ℝ] Space :=
  ∑ k : Fin 3, ∑ l : Fin 3, alternatingSymbol k j l • (EuclideanSpace.proj l : Space →L[ℝ] ℝ).smulRight (unitVector k)

private theorem crossMap_coord (j : Fin 3) (x : Space) (k : Fin 3) :
    crossMap j x k = ∑ l : Fin 3, alternatingSymbol k j l * x l := by
  simp [crossMap, unitVector, Pi.single_apply, mul_ite, Finset.sum_ite_eq]

private theorem reVec_curl (g : Fin 3 × Fin 3 → ℂ) :
    reVec (curlOfGrad g) = ∑ j : Fin 3, crossMap j (reVec (fun i => g (i, j))) := by
  ext k
  rw [reVec_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, crossMap_coord, reVec_apply, curlOfGrad,
    Complex.re_sum, Complex.re_ofReal_mul]

private theorem imVec_curl (g : Fin 3 × Fin 3 → ℂ) :
    imVec (curlOfGrad g) = ∑ j : Fin 3, crossMap j (imVec (fun i => g (i, j))) := by
  ext k
  rw [imVec_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, crossMap_coord, imVec_apply, curlOfGrad,
    Complex.im_sum, Complex.im_ofReal_mul]

private theorem vortRe_eq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) :
    (fun y => reVec (curlOfGrad (modeGrad ι (gradField v) σ y)))
      = fun y => ∑ j : Fin 3, crossMap j (reVec (fun i => modeGrad ι (gradField v) σ y (i, j))) :=
  funext fun _ => reVec_curl _

private theorem vortIm_eq (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) :
    (fun y => imVec (curlOfGrad (modeGrad ι (gradField v) σ y)))
      = fun y => ∑ j : Fin 3, crossMap j (imVec (fun i => modeGrad ι (gradField v) σ y (i, j))) :=
  funext fun _ => imVec_curl _

theorem vortRe_contDiff {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ) :
    ContDiff ℝ 2 (fun y => reVec (curlOfGrad (modeGrad ι (gradField v) σ y))) := by
  rw [vortRe_eq]
  exact ContDiff.sum fun j _ => (crossMap j).contDiff.comp ((SmoothBaseInternal.smooth_mode_derivatives hv ι σ).2.2.2.2 j).1

theorem vortIm_contDiff {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ) :
    ContDiff ℝ 2 (fun y => imVec (curlOfGrad (modeGrad ι (gradField v) σ y))) := by
  rw [vortIm_eq]
  exact ContDiff.sum fun j _ => (crossMap j).contDiff.comp ((SmoothBaseInternal.smooth_mode_derivatives hv ι σ).2.2.2.2 j).2.1

theorem fderiv_vortRe_apply {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) (l : Fin 3) :
    fderiv ℝ (fun y => reVec (curlOfGrad (modeGrad ι (gradField v) σ y))) y (unitVector l)
      = ∑ i : Fin 3, (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y) (i, l)).re • unitVector i := by
  obtain ⟨-, -, -, -, h5⟩ := SmoothBaseInternal.smooth_mode_derivatives hv ι σ
  have hd : HasFDerivAt (fun y => ∑ j : Fin 3, crossMap j (reVec (fun i => modeGrad ι (gradField v) σ y (i, j))))
      (∑ j : Fin 3, (crossMap j).comp (fderiv ℝ (fun y => reVec (fun i => modeGrad ι (gradField v) σ y (i, j))) y)) y :=
    HasFDerivAt.fun_sum fun j _ => (crossMap j).hasFDerivAt.comp y (((h5 j).1.differentiable (by norm_num)) y).hasFDerivAt
  rw [vortRe_eq, hd.fderiv]
  change _ = reVec (fun i => curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y) (i, l))
  ext k
  rw [reVec_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    WithLp.ofLp_sum, crossMap_coord, (h5 _).2.2.1 y, reMat_coord, curlGradOfSecondDeriv,
    Complex.re_sum, Complex.re_ofReal_mul]

theorem fderiv_vortIm_apply {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) (l : Fin 3) :
    fderiv ℝ (fun y => imVec (curlOfGrad (modeGrad ι (gradField v) σ y))) y (unitVector l)
      = ∑ i : Fin 3, (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y) (i, l)).im • unitVector i := by
  obtain ⟨-, -, -, -, h5⟩ := SmoothBaseInternal.smooth_mode_derivatives hv ι σ
  have hd : HasFDerivAt (fun y => ∑ j : Fin 3, crossMap j (imVec (fun i => modeGrad ι (gradField v) σ y (i, j))))
      (∑ j : Fin 3, (crossMap j).comp (fderiv ℝ (fun y => imVec (fun i => modeGrad ι (gradField v) σ y (i, j))) y)) y :=
    HasFDerivAt.fun_sum fun j _ => (crossMap j).hasFDerivAt.comp y (((h5 j).2.1.differentiable (by norm_num)) y).hasFDerivAt
  rw [vortIm_eq, hd.fderiv]
  change _ = imVec (fun i => curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y) (i, l))
  ext k
  rw [imVec_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    WithLp.ofLp_sum, crossMap_coord, (h5 _).2.2.2 y, imMat_coord, curlGradOfSecondDeriv,
    Complex.im_sum, Complex.im_ofReal_mul]

private theorem negSumSecondPartials_smooth {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => -secondDerivTrace (secondDerivField v z.1 z.2)) := by
  have hH : ContDiff ℝ ∞ (fun z : ℝ × Space => secondDerivField v z.1 z.2) :=
    joint_fderiv (F := fun s x => fderiv ℝ (v s) x) (joint_fderiv hv.smooth)
  unfold secondDerivTrace
  exact (ContDiff.sum fun j _ => (hH.clm_apply contDiff_const).clm_apply contDiff_const).neg

private theorem rot_continuous (y : Space) : Continuous (fun p : ℝ × ℝ => axialRot p.2 y) := by
  unfold axialRot
  fun_prop

/-- For a smooth perturbation `v`, the curl of the gradient mode `ι` of `-Δv` is `-(Δp + i Δq)`.
Here `p` and `q` are the real and imaginary parts of `ω_ι`, the curl of the gradient mode `ι` of
`v`. -/
theorem curl_sumSecondPartials_mode {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) (i : Fin 3) :
    curlOfGrad (modeGrad ι (gradField (fun s x => -secondDerivTrace (secondDerivField v s x))) σ y) i
      = -(((secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ
            (fun y => reVec (curlOfGrad (modeGrad ι (gradField v) σ y))) x) y) i : ℝ) : ℂ)
        + ((secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ
            (fun y => imVec (curlOfGrad (modeGrad ι (gradField v) σ y))) x) y) i : ℝ) : ℂ) * Complex.I) := by
  have hU : ContDiff ℝ ∞ (fun z : ℝ × Space => curlVec (fderiv ℝ (v z.1) z.2)) := vort_smooth hv
  have hGc := (SmoothBaseInternal.smooth_fields_continuous hv).2.1
  have hmode : ∀ y, curlOfGrad (modeGrad ι (gradField v) σ y)
      = modeVel ι (fun s x => curlVec (fderiv ℝ (v s) x)) σ y := fun y =>
    Internal.CurlEnergy.curlOfGrad_modeGrad_eq (z := (σ, y)) ι
      (ModeRotation.integrable_box_of_continuous
        (hGc.comp ((continuous_const.add continuous_fst).prodMk (rot_continuous y))))
  have eRe : (fun y => reVec (curlOfGrad (modeGrad ι (gradField v) σ y)))
      = fun y => reVec (modeVel ι (fun s x => curlVec (fderiv ℝ (v s) x)) σ y) :=
    funext fun y => by rw [hmode y]
  have eIm : (fun y => imVec (curlOfGrad (modeGrad ι (gradField v) σ y)))
      = fun y => imVec (modeVel ι (fun s x => curlVec (fderiv ℝ (v s) x)) σ y) :=
    funext fun y => by rw [hmode y]
  obtain ⟨-, -, h3, h4⟩ := field_mode_sumSecondPartials (U := fun s x => curlVec (fderiv ℝ (v s) x)) hU ι σ
  rw [eRe, eIm, h3 y, h4 y, reVec_apply,
    imVec_apply, Complex.re_add_im]
  have hNc : Continuous (fun z : ℝ × Space =>
      gradField (fun s x => -secondDerivTrace (secondDerivField v s x)) z.1 z.2) :=
    (joint_fderiv (F := fun s x => -secondDerivTrace (secondDerivField v s x)) (negSumSecondPartials_smooth hv)).continuous
  rw [Internal.CurlEnergy.curlOfGrad_modeGrad_eq (z := (σ, y)) ι
    (ModeRotation.integrable_box_of_continuous
      (hNc.comp ((continuous_const.add continuous_fst).prodMk (rot_continuous y))))]
  have e : (fun s x => curlVec (gradField (fun s x => -secondDerivTrace (secondDerivField v s x)) s x))
      = fun s x => -secondDerivTrace (secondDerivField (fun s x => curlVec (fderiv ℝ (v s) x)) s x) :=
    funext fun s => funext fun x => vort_negSumSecondPartials hv s x
  rw [e, modeVel_neg]
  rfl

end Internal.SmoothPieceEpsSumSecondPartials

end Coercive

end Breakdown
