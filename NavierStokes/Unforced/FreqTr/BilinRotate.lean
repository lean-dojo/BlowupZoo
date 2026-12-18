/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers

/-!
# The bilinear term commutes with linear isometries of space

A linear isometry `R` of `ℝ³` acts on a field by `(R_* f)(y) = R f(R⁻¹ y)` and on symbols by
`rotX R`, and the bilinear term commutes with this action. This is `Breakdown.Freq.bilinRotate`: if
`BilinExists`, `RotationAlgebra`, `FieldOpRealized` and `VelocityRotate` hold, then
`rotX R (bilinX τ u v) = bilinX τ (rotX R u) (rotX R v)` for every `R`, every `τ` and all `u`, `v`
in `X`. `NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.bilinRotate_holds`,
which `Breakdown.Freq.realization` needs for its field `rot_commutes`.

## Motivation

A profile returns to itself after one period only up to a linear isometry `R` of `ℝ³`. So the
abstract setting asks that the action of `R` on `X` commutes with the heat flow, the bilinear
term and the dilation (`Breakdown.MildFramework.Commutes`). This module proves the rule for the
bilinear term. It serves the realization of the equations on the Fourier side (step 1 of the
chain; question `unforced`). Every headline chain reaches the module.

## The idea

The isometry acts on a field by `(R_* f)(y) = R f(R⁻¹ y)`, and on symbols by the same formula
with the complexified matrix. Test `rotX R (K τ (u, v))` against `rotX R ψ` and use that
`rotX R` is an isometry of `X`. The trilinear form is invariant,
`T(R u, R v, R_* w) = T(u, v, w)`, by the change of variables `x ↦ R x`, the rule for the
velocity (`VelocityRotate`) and the rule `∂ⱼ(R_* v) = ∑ₗ R_{jl} R_*(∂ₗ v)` for the derivatives.
The multiplier of `phiX τ` depends on `|ξ|` only, so it commutes with the action. That the
inverse Fourier transform commutes with the action is proved for Schwartz functions first and
then on `L²`.

## Main results

* **all** `Breakdown.Freq.bilinRotate`: for every linear isometry `R`, every `τ` and all `u`,
  `v` in `X`, `rotX R (bilinX τ u v) = bilinX τ (rotX R u) (rotX R v)`. Hypotheses:
  `BilinExists`, `RotationAlgebra`, `FieldOpRealized` and `VelocityRotate`; `TrilinearBound` is
  not used.
* **all** `Breakdown.Freq.Internal.BilinRotate.trilinear_rot`: the invariance of the trilinear
  form stated above.
* **all** `Breakdown.Freq.Internal.BilinRotate.bilinForm_rot`:
  `bilinForm τ (rotX R u) (rotX R v) (rotX R ψ) = bilinForm τ u v ψ` for `τ > 0`.
* **all** `Breakdown.Freq.Internal.BilinRotate.partialX_rot`: the rule for the derivatives of
  a rotated symbol, almost everywhere.
* **all** `Breakdown.Freq.Internal.BilinRotate.toPhys_rotL2`: the field of a rotated symbol is
  the push-forward `R_*` of the field, almost everywhere.
* **all** `Breakdown.Freq.Internal.BilinRotate.phiOp_rot`: the multiplier of `phiX τ` commutes
  with `rotL2 R`, for `τ > 0`.
* **general lemma** `Breakdown.Freq.Internal.BilinRotate.freqTrInv_rotRapid`: on Schwartz functions
  the inverse Fourier transform commutes with the action of `R`.
* **definition** `Breakdown.Freq.Internal.BilinRotate.rotRapid`: the action of `R` on Schwartz
  functions with values in `ℂ³`.

There are 26 further lemmas and definitions.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` uses `Breakdown.Freq.bilinRotate` for the field
`rot_commutes` of `Breakdown.Realization`. `NavierStokes.Unforced.Cert.Invariance`,
`NavierStokes.Unforced.Cert.FreeEquivariant`, `NavierStokes.Unforced.CertTorus.ShiftCovariance`,
`NavierStokes.Unforced.Frac.RBilinRotate` and three modules of `FracCert` reuse the lemmas.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform SchwartzMap

noncomputable section

namespace Breakdown.Freq

namespace Internal.BilinRotate

def rotCc (R : Space ≃ₗᵢ[ℝ] Space) : Coef →L[ℂ] Coef :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => ∑ j : Fin 3, ((R (unitVector j) i : ℝ) : ℂ) * z j)
      map_add' := fun a b => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext i; simp [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring) }

theorem rotCc_apply (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : rotCc R z = rotC R z := rfl

theorem ae_comp_symm (R : Space ≃ₗᵢ[ℝ] Space) {β : Type*} {f₁ f₂ : Space → β}
    (h : f₁ =ᵐ[volume] f₂) : (fun y => f₁ (R.symm y)) =ᵐ[volume] fun y => f₂ (R.symm y) :=
  R.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp h

theorem rotL2_ae (h3 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (g : L2C) :
    (rotL2 R g : Space → Coef) =ᵐ[volume] fun ξ => rotC R (g (R.symm ξ)) :=
  h3 R.symm.toContinuousLinearEquiv (fun _ => rotC R) ‖rotC R‖ aestronglyMeasurable_const
    (fun _ => le_rfl) g

/-- The action of a linear isometry `R` of `ℝ³` on Schwartz functions with values in `ℂ³`:
`rotRapid R f x = rotC R (f (R⁻¹ x))`. -/
def rotRapid (R : Space ≃ₗᵢ[ℝ] Space) (f : 𝓢(Space, Coef)) : 𝓢(Space, Coef) :=
  SchwartzMap.postcompCLM (rotCc R)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f)

theorem rotRapid_apply (R : Space ≃ₗᵢ[ℝ] Space) (f : 𝓢(Space, Coef)) (x : Space) :
    rotRapid R f x = rotC R (f (R.symm x)) := by
  simp [rotRapid, SchwartzMap.postcompCLM_apply, rotCc_apply]

theorem rotL2_toLp (h3 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (f : 𝓢(Space, Coef)) :
    rotL2 R (f.toLp 2) = (rotRapid R f).toLp 2 := by
  apply Lp.ext
  filter_upwards [rotL2_ae h3 R (f.toLp 2), ae_comp_symm R (f.coeFn_toLp (p := 2) two_ne_zero volume),
    (rotRapid R f).coeFn_toLp (p := 2) two_ne_zero volume] with x h1 h2 h4
  rw [h1, h4, rotRapid_apply]
  rw [h2]

/-- On Schwartz functions the inverse Fourier transform commutes with the action `rotRapid R` of a
linear isometry `R`. -/
theorem freqTrInv_rotRapid (R : Space ≃ₗᵢ[ℝ] Space) (f : 𝓢(Space, Coef)) :
    𝓕⁻ (rotRapid R f) = rotRapid R (𝓕⁻ f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [rotRapid_apply, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hg : Integrable (fun v : Space => 𝐞 (inner ℝ v x) • f (R.symm v)) volume := by
    have hi : Integrable (fun v : Space => f (R.symm v)) volume :=
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f).integrable
    refine hi.mono ?_ (ae_of_all _ fun v => ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (f.continuous.comp R.symm.continuous)).aestronglyMeasurable
    · simp [Circle.smul_def, norm_smul, Circle.norm_coe]
  have key : (fun v : Space => 𝐞 (inner ℝ v x) • rotRapid R f v) =
      fun v => rotCc R (𝐞 (inner ℝ v x) • f (R.symm v)) := by
    funext v
    rw [rotRapid_apply, ← rotCc_apply]
    simp only [Circle.smul_def, map_smul]
  have h5 : ∫ v : Space, 𝐞 (inner ℝ v x) • f (R.symm v) = 𝓕⁻ ((⇑f) ∘ R.symm) x :=
    (Real.fourierInv_eq _ _).symm
  rw [key, (rotCc R).integral_comp_comm hg, rotCc_apply, h5, Real.fourierInv_comp_linearIsometry]

theorem freqTrInv_rotL2 (h3 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (g : L2C) :
    freqTrL2.symm (rotL2 R g) = rotL2 R (freqTrL2.symm g) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := Coef) (E := Space) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have := hd.equalizer (g := fun g => freqTrL2.symm (rotL2 R g))
    (h := fun g => rotL2 R (freqTrL2.symm g))
    (freqTrL2.symm.continuous.comp (rotL2 R).continuous)
    ((rotL2 R).continuous.comp freqTrL2.symm.continuous) ?_
  · exact congrFun this g
  funext f
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  rw [rotL2_toLp h3]
  change 𝓕⁻ ((rotRapid R f).toLp 2) = rotL2 R (𝓕⁻ (f.toLp 2))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq, rotL2_toLp h3,
    freqTrInv_rotRapid]

theorem realVec_rotC (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) :
    realVec (rotC R z) = R (realVec z) := by
  ext i
  rw [apply_eq_sum]
  simp [realVec, rotC, Complex.re_sum]

theorem realPart_ae (h : L2C) : (realPart h : Space → Space) =ᵐ[volume] fun y => realVec (h y) :=
  ContinuousLinearMap.coeFn_compLpL realVec h

/-- If `FieldOpRealized` holds, `toPhys (rotL2 R g)` equals `pushForward R (toPhys g)` almost
everywhere. That is, the field of a rotated symbol is the push-forward of the field,
`(R_* f)(y) = R f(R⁻¹ y)`. -/
theorem toPhys_rotL2 (h3 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (g : L2C) :
    (toPhys (rotL2 R g) : Space → Space) =ᵐ[volume] pushForward R (toPhys g : Space → Space) := by
  have e1 : toPhys (rotL2 R g) = realPart (rotL2 R (freqTrL2.symm g)) := by
    rw [← freqTrInv_rotL2 h3]; rfl
  have e2 : toPhys g = realPart (freqTrL2.symm g) := rfl
  rw [e1, e2]
  filter_upwards [realPart_ae (rotL2 R (freqTrL2.symm g)), rotL2_ae h3 R (freqTrL2.symm g),
    ae_comp_symm R (realPart_ae (freqTrL2.symm g))] with y h1 h2 h4
  simp only [pushForward]
  rw [h1, h2, h4, realVec_rotC]

theorem phiFactor_le (τ : ℝ) (hτ : 0 < τ) (ξ : Space) :
    |phiFactor τ ξ| ≤ 2 * π * (1 + (4 * π ^ 2 * τ)⁻¹) := by
  have hpos : 0 ≤ phiFactor τ ξ := by unfold phiFactor; positivity
  rw [abs_of_nonneg hpos, phiFactor]
  have ha : 0 < 4 * π ^ 2 * τ := by positivity
  have := mul_exp_neg_mul_sq_le (4 * π ^ 2 * τ) ‖ξ‖ ha
  calc 2 * π * ‖ξ‖ * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))
      = 2 * π * (‖ξ‖ * Real.exp (-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2))) := by ring
    _ ≤ 2 * π * (1 + (4 * π ^ 2 * τ)⁻¹) := by gcongr

theorem phi_bound (τ : ℝ) (hτ : 0 < τ) (ξ : Space) :
    ‖phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ 2 * π * (1 + (4 * π ^ 2 * τ)⁻¹) := by
  refine (norm_smul_le _ _).trans ?_
  calc ‖phiFactor τ ξ‖ * ‖ContinuousLinearMap.id ℝ Coef‖
      ≤ (2 * π * (1 + (4 * π ^ 2 * τ)⁻¹)) * 1 := by
        gcongr
        · exact phiFactor_le τ hτ ξ
        · exact ContinuousLinearMap.norm_id_le
    _ = _ := mul_one _

/-- If `FieldOpRealized` holds, the multiplier `phiFactor τ` of `phiX τ` commutes with `rotL2 R`,
for `τ > 0`. -/
theorem phiOp_rot (h3 : FieldOpRealized) (τ : ℝ) (hτ : 0 < τ) (R : Space ≃ₗᵢ[ℝ] Space) (g : L2C) :
    fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) (rotL2 R g) =
      rotL2 R (fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) g) := by
  apply Lp.ext
  filter_upwards [fieldOp_id_ae h3 (phi_meas τ) (phi_bound τ hτ) (rotL2 R g), rotL2_ae h3 R g,
    rotL2_ae h3 R (fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) g),
    ae_comp_symm R (fieldOp_id_ae h3 (phi_meas τ) (phi_bound τ hτ) g)] with ξ h1 h2 h4 h5
  rw [h1, h4, h2, h5]
  simp [phiFactor, map_smul]

theorem deriv_pt (R : Space ≃ₗᵢ[ℝ] Space) (ξ : Space) (z : Coef) (j : Fin 3) :
    cmul (derivSymbol j ξ) (rotC R z) =
      ∑ l : Fin 3, R (unitVector l) j • rotC R (cmul (derivSymbol l (R.symm ξ)) z) := by
  simp only [cmul_apply, ← rotCc_apply, map_smul]
  have hξ : ((ξ j : ℝ) : ℂ) =
      ∑ l : Fin 3, ((R (unitVector l) j : ℝ) : ℂ) * ((R.symm ξ l : ℝ) : ℂ) := by
    have := apply_eq_sum R (R.symm ξ) j
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this]
    push_cast
    rfl
  have hs : ∀ (r : ℝ) (y : Coef), r • y = (r : ℂ) • y := fun _ _ => PiLp.ext fun _ => rfl
  simp_rw [hs, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [derivSymbol, LinearIsometryEquiv.norm_map, hξ, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem derivOp_rot (h3 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (g : L2C) (j : Fin 3) :
    fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (rotL2 R g) =
      ∑ l : Fin 3, R (unitVector l) j • rotL2 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) g) := by
  apply Lp.ext
  filter_upwards [fieldOp_id_ae h3 (deriv_meas j) (deriv_bound j) (rotL2 R g), rotL2_ae h3 R g,
    ae_all_iff.2 fun l => rotL2_ae h3 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) g),
    ae_all_iff.2 fun l => ae_comp_symm R (fieldOp_id_ae h3 (deriv_meas l) (deriv_bound l) g),
    MeasureTheory.Lp.coeFn_fun_finsetSum Finset.univ (fun l => R (unitVector l) j • rotL2 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) g)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (R (unitVector l) j)
      (rotL2 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) g))] with ξ h1 h2 h4 h5 h6 h7
  rw [h1, h2, h6, deriv_pt]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h7 l, Pi.smul_apply, h4 l, h5 l]

/-- If `RotationAlgebra` and `FieldOpRealized` hold,
`partialX j (rotX R v) = ∑ₗ R_{jl} R_*(partialX l v)` almost everywhere. Here `R_{jl} = (R e_l)_j`
and `(R_* f)(y) = R f(R⁻¹ y)`. -/
theorem partialX_rot (h2 : RotationAlgebra) (h3 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space)
    (v : X) (j : Fin 3) :
    (partialX j (rotX R v) : Space → Space) =ᵐ[volume]
      fun y => ∑ l : Fin 3, R (unitVector l) j • R ((partialX l v : Space → Space) (R.symm y)) := by
  have e : partialX j (rotX R v) = ∑ l : Fin 3, R (unitVector l) j •
      toPhys (rotL2 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) (v : L2C))) := by
    have e0 : partialX j (rotX R v) =
        toPhys (fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (rotL2 R v)) := by
      simp only [partialX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, (h2 R).1 v]
    rw [e0, derivOp_rot h3, map_sum]
    simp only [map_smul]
  rw [e]
  filter_upwards [MeasureTheory.Lp.coeFn_fun_finsetSum Finset.univ (fun l => R (unitVector l) j •
      toPhys (rotL2 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) (v : L2C)))),
    ae_all_iff.2 fun l => Lp.coeFn_smul (R (unitVector l) j)
      (toPhys (rotL2 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) (v : L2C)))),
    ae_all_iff.2 fun l => toPhys_rotL2 h3 R (fieldOp id (fun ξ => cmul (derivSymbol l ξ)) (v : L2C))]
    with y h1 h4 h5
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h4 l, Pi.smul_apply, h5 l]
  rfl

theorem phiX_rot (h2 : RotationAlgebra) (h3 : FieldOpRealized) (τ : ℝ) (hτ : 0 < τ)
    (R : Space ≃ₗᵢ[ℝ] Space) (ψ : X) :
    (phiX τ (rotX R ψ) : Space → Space) =ᵐ[volume] pushForward R (phiX τ ψ : Space → Space) := by
  have e : phiX τ (rotX R ψ) = toPhys (rotL2 R
      (fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) (ψ : L2C))) := by
    rw [← phiOp_rot h3 τ hτ R]
    simp only [phiX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, (h2 R).1 ψ]
  rw [e]
  exact toPhys_rotL2 h3 R _

theorem inner_unit_sum (R : Space ≃ₗᵢ[ℝ] Space) (a : Space) (l : Fin 3) :
    ∑ j : Fin 3, R a j * R (unitVector l) j = a l := by
  have e2 : inner ℝ a (unitVector l) = a l := by
    simp [unitVector, EuclideanSpace.inner_single_right]
  have e3 : inner ℝ (R a) (R (unitVector l)) = ∑ j : Fin 3, R a j * R (unitVector l) j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [← e3, R.inner_map_map, e2]

theorem integrand_pt (R : Space ≃ₗᵢ[ℝ] Space) (a c : Space) (b : Fin 3 → Space) :
    ∑ j : Fin 3, R a j * inner ℝ (∑ l : Fin 3, R (unitVector l) j • R (b l)) (R c) =
      ∑ j : Fin 3, a j * inner ℝ (b j) c := by
  simp only [sum_inner, real_inner_smul_left, LinearIsometryEquiv.inner_map_map, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, inner_unit_sum]

/-- `RotationAlgebra`, `FieldOpRealized` and `VelocityRotate` imply `trilinear (rotX R u) (rotX R v)
(pushForward R w) = trilinear u v w`. Here `R` is a linear isometry of `ℝ³`, `u`, `v` are in `X` and
`w` is any field. -/
theorem trilinear_rot (h2 : RotationAlgebra) (h3 : FieldOpRealized) (h4 : VelocityRotate)
    (R : Space ≃ₗᵢ[ℝ] Space) (u v : X) (w : Space → Space) :
    trilinear (rotX R u) (rotX R v) (pushForward R w) = trilinear u v w := by
  unfold trilinear
  have hae : (fun y => ∑ j : Fin 3, (velocity (rotX R u) : Space → Space) y j *
      inner ℝ ((partialX j (rotX R v) : Space → Space) y) (pushForward R w y)) =ᵐ[volume]
      fun y => (fun x => ∑ j : Fin 3, (velocity u : Space → Space) x j *
        inner ℝ ((partialX j v : Space → Space) x) (w x)) (R.symm y) := by
    filter_upwards [h4 R u, ae_all_iff.2 fun j => partialX_rot h2 h3 R v j] with y hu hv
    simp only [hu, hv, pushForward]
    exact integrand_pt R ((velocity u : Space → Space) (R.symm y)) (w (R.symm y))
      (fun l => (partialX l v : Space → Space) (R.symm y))
  refine (integral_congr_ae hae).trans ?_
  exact (LinearIsometryEquiv.measurePreserving R.symm).integral_comp
    R.symm.toHomeomorph.measurableEmbedding (fun x => ∑ j : Fin 3, (velocity u : Space → Space) x j *
        inner ℝ ((partialX j v : Space → Space) x) (w x))

/-- `RotationAlgebra`, `FieldOpRealized` and `VelocityRotate` imply `bilinForm τ (rotX R u) (rotX R
v) (rotX R ψ) = bilinForm τ u v ψ` for `τ > 0`. -/
theorem bilinForm_rot (h2 : RotationAlgebra) (h3 : FieldOpRealized) (h4 : VelocityRotate)
    (τ : ℝ) (hτ : 0 < τ) (R : Space ≃ₗᵢ[ℝ] Space) (u v ψ : X) :
    bilinForm τ (rotX R u) (rotX R v) (rotX R ψ) = bilinForm τ u v ψ := by
  unfold bilinForm
  rw [trilinear_congr _ _ (phiX_rot h2 h3 τ hτ R ψ), trilinear_congr _ _ (phiX_rot h2 h3 τ hτ R ψ),
    trilinear_rot h2 h3 h4, trilinear_rot h2 h3 h4]

end Internal.BilinRotate

open Internal.BilinRotate in
/-- If `BilinExists`, `RotationAlgebra`, `FieldOpRealized` and `VelocityRotate` hold, then
`BilinRotate` holds. That is, for every linear isometry `R`, every `τ` and all `u`, `v` in `X`,
`rotX R (bilinX τ u v) = bilinX τ (rotX R u) (rotX R v)`. The fifth hypothesis, `TrilinearBound`, is
not used in the proof. -/
theorem bilinRotate (h1 : BilinExists) (h2 : RotationAlgebra) (h3 : FieldOpRealized)
    (h4 : VelocityRotate) (_h5 : TrilinearBound) : BilinRotate := by
  intro R τ u v
  by_cases hτ : 0 < τ
  · have hB : ∃ B, BilinSpec τ B := h1 τ hτ
    have hs : BilinSpec τ (bilinX τ) := by
      have h : 0 < τ ∧ ∃ B, BilinSpec τ B := ⟨hτ, hB⟩
      have e : bilinX τ = h.2.choose := dite_eq_left h
      rw [e]
      exact h.2.choose_spec
    refine ext_inner_right ℝ fun ψ => ?_
    obtain ⟨φ, rfl⟩ : ∃ φ, rotX R φ = ψ := ⟨(rotX R).symm ψ, (rotX R).apply_symm_apply ψ⟩
    rw [LinearIsometryEquiv.inner_map_map, hs, hs, bilinForm_rot h2 h3 h4 τ hτ]
  · have h0 : bilinX τ = 0 := by
      exact dite_eq_right (fun h => hτ h.1)
    simp [h0]

end Breakdown.Freq
