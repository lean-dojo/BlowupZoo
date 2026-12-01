/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.EmbedNegSsp
public import NavierStokes.Unforced.Cert.SupBoundRadial
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Powers

/-!
# The pointwise bound `|u|² ≤ (1/2π) ‖∇u‖ ‖Δu‖` for smooth compactly supported fields

In three dimensions the supremum of a field is controlled by the `L²` norms of its gradient and of
its Laplacian, and we prove this with the constant `1/(2π)` by Fourier inversion and the Plancherel
identity. `Breakdown.supBound_test_field` states that a smooth `u : ℝ³ → ℝ³` with compact support
satisfies `|u(x)|² ≤ (1/(2π)) (∫ ∑ᵢ |∂ᵢu|²)^(1/2) (∫ |Δu|²)^(1/2)` at every `x`.
`NavierStokes.Unforced.Cert.SupBoundHalfSsp` extends it to the velocity of an element of `X`, and
`NavierStokes.Unforced.CellReduction.SliceSupNormSmooth` and
`NavierStokes.Unforced.FracCell.ReductionLossSupNorm` use it as well.

## Motivation

The nonlinear term of the fixed point is bounded through the supremum of the velocity. In
three dimensions the supremum of a field is controlled by the `L²` norms of its gradient and
of its Laplacian. This module proves the inequality, with the constant `1/(2π)`, for smooth
fields with compact support. It is a tool of the fixed point of a certificate
(question `unforced`), used in the chains certificate, coercive, cell and fractional.

## The idea

By Fourier inversion `|u(x)| ≤ ∫ |û(ξ)| dξ`. With the weight
`w(ξ) = l · 4π²|ξ|² + l⁻¹ · 16π⁴|ξ|⁴` and `t > 0`, `|û| ≤ (t w |û|² + 1/(t w))/2` pointwise.
By the Plancherel identity `∫ 4π²|ξ|² |û|² = ‖∇u‖²` and `∫ 16π⁴|ξ|⁴ |û|² = ‖Δu‖²`, and the
integral of `1/w` is `1/(4π)`. So `|u(x)| ≤ (t (l ‖∇u‖² + ‖Δu‖²/l) + t⁻¹/(4π))/2` for all
`l > 0` and `t > 0`, and the choice of the two scales gives the claim. The field is turned
into a Schwartz function with complex values, so that the Fourier transform of Mathlib
applies.

## Main results

* **general lemma** `Breakdown.supBound_test_field`: for a smooth `u : ℝ³ → ℝ³` with compact support
  and every `x`, `|u(x)|² ≤ (1/(2π)) (∫ ∑ᵢ |∂ᵢu|²)^(1/2) (∫ |Δu|²)^(1/2)`.
* **definition** `Breakdown.Internal.SupBoundTestField.toRapid`,
  `Breakdown.Internal.SupBoundTestField.sspS`: the Schwartz function with complex values of a
  smooth compactly supported field, and the Laplacian of a Schwartz function.
* **general lemma** `Breakdown.Internal.SupBoundTestField.norm_le_integral`: `|S(x)| ≤ ∫ |Ŝ|` for a
  Schwartz function `S`.
* **general lemma** `Breakdown.Internal.SupBoundTestField.sum_norm_sq_transform_partialDeriv`,
  `Breakdown.Internal.SupBoundTestField.norm_sq_transform_sspS`: the transforms of the
  partial derivatives satisfy `∑ₖ |(∂ₖS)^(ξ)|² = 4π²|ξ|² |Ŝ(ξ)|²`, and the transform of the
  Laplacian satisfies `|(ΔS)^(ξ)|² = 16π⁴|ξ|⁴ |Ŝ(ξ)|²`.
* **general lemma** `Breakdown.Internal.SupBoundTestField.integral_grad_eq`,
  `Breakdown.Internal.SupBoundTestField.integral_ssp_eq`: the Plancherel identity for the
  gradient and for the Laplacian of `u`.

The other 10 public declarations are steps of these proofs.

## Relations

The module uses `PDE.Analysis.le_half_mul_sq_add_inv` and `PDE.Analysis.sq_le_sqrt_mul_sqrt_of_forall` of
`PDE.Analysis.Scalar.Inequalities`, `PDE.Analysis.two_mul_pi_sq_div_sqrt_eq` of
`PDE.Analysis.Scalar.Powers`, and
`Breakdown.integral_inv_radial` of `NavierStokes.Unforced.Cert.SupBoundRadial`. The result is
used by `NavierStokes.Unforced.Cert.SupBoundHalfSsp`,
`NavierStokes.Unforced.CellReduction.SliceSupNormSmooth` and
`NavierStokes.Unforced.FracCell.ReductionLossSupNorm`.

## What stays open

Nothing: the inequality is proved for every smooth field with compact support. The field
need not be divergence free.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Real
open scoped ContDiff

noncomputable section

namespace Breakdown

open LineDeriv FourierTransform SchwartzMap

namespace Internal.SupBoundTestField

open Breakdown.Freq Breakdown.Freq.Internal.EmbedNegSsp

def toRapid {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : 𝓢(Space, Coef) :=
  HasCompactSupport.toSchwartzMap (f := fun x => complexifyVec (u x))
    (hc.comp_left (map_zero complexifyVec)) (complexifyVec.contDiff.comp hu)

theorem coe_toRapid {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ⇑(toRapid hu hc) = fun x => complexifyVec (u x) := rfl

/-- `|S(x)| ≤ ∫ |Ŝ|` for a Schwartz function `S`. -/
theorem norm_le_integral (S : 𝓢(Space, Coef)) (x : Space) : ‖S x‖ ≤ ∫ ξ, ‖𝓕 S ξ‖ := by
  have h : S x = 𝓕⁻ (𝓕 S) x := by rw [fourierInv_fourier_eq]
  rw [h, fourierInv_coe, fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [Circle.norm_smul]

theorem norm_sq_transform_partialDeriv (S : 𝓢(Space, Coef)) (k : Fin 3) (ξ : Space) :
    ‖𝓕 (∂_{unitVector k} S) ξ‖ ^ 2 = 4 * π ^ 2 * (ξ k) ^ 2 * ‖𝓕 S ξ‖ ^ 2 := by
  rw [freqTr_pd_apply, norm_smul, mul_pow]
  congr 1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos]
  rw [mul_one, mul_pow, mul_pow, sq_abs]
  ring

theorem sum_norm_sq_transform_partialDeriv (S : 𝓢(Space, Coef)) (ξ : Space) :
    ∑ k : Fin 3, ‖𝓕 (∂_{unitVector k} S) ξ‖ ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 S ξ‖ ^ 2 := by
  simp_rw [norm_sq_transform_partialDeriv]
  rw [← sum_sq_coord, Finset.mul_sum, Finset.sum_mul]

def sspS (S : 𝓢(Space, Coef)) : 𝓢(Space, Coef) :=
  ∑ k : Fin 3, ∂_{unitVector k} (∂_{unitVector k} S)

theorem coord_sq_complex (ξ : Space) (k : Fin 3) :
    (2 * π * Complex.I * ((ξ k : ℝ) : ℂ)) * (2 * π * Complex.I * ((ξ k : ℝ) : ℂ)) =
      ((-(4 * π ^ 2 * (ξ k) ^ 2) : ℝ) : ℂ) := by
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem transform_sspS (S : 𝓢(Space, Coef)) (ξ : Space) :
    𝓕 (sspS S) ξ = ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) • 𝓕 S ξ := by
  rw [sspS, fourier_sum, sum_apply]
  simp_rw [freqTr_pd_apply, smul_smul, coord_sq_complex]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← sum_sq_coord, Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem norm_sq_transform_sspS (S : 𝓢(Space, Coef)) (ξ : Space) :
    ‖𝓕 (sspS S) ξ‖ ^ 2 = 16 * π ^ 4 * ‖ξ‖ ^ 4 * ‖𝓕 S ξ‖ ^ 2 := by
  rw [transform_sspS, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity)]
  ring

theorem coe_pd_toRapid {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (k : Fin 3) :
    ⇑(∂_{unitVector k} (toRapid hu hc) : 𝓢(Space, Coef)) = fun x => complexifyVec (pd u k x) :=
  coe_lineDeriv_eq (differentiable_of hu) (coe_toRapid hu hc) k

theorem coe_sspS_toRapid {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ⇑(sspS (toRapid hu hc)) = fun x => complexifyVec (sumSecondPartialsAt u x) := by
  funext x
  rw [sspS, sum_apply, sumSecondPartialsAt_eq hu, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_lineDeriv_eq (differentiable_of (contDiff_pd hu k)) (coe_pd_toRapid hu hc k) k]

theorem integral_grad_eq {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ y, ∑ i : Fin 3, ‖fderiv ℝ u y (unitVector i)‖ ^ 2 =
      ∫ ξ, ∑ k : Fin 3, ‖𝓕 (∂_{unitVector k} (toRapid hu hc)) ξ‖ ^ 2 := by
  have e : ∀ y, ∑ i : Fin 3, ‖fderiv ℝ u y (unitVector i)‖ ^ 2 =
      ∑ i : Fin 3, ‖(∂_{unitVector i} (toRapid hu hc) : 𝓢(Space, Coef)) y‖ ^ 2 := by
    intro y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coe_pd_toRapid hu hc i, Freq.norm_complexifyVec_eq]
    rfl
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => Freq.schwartz_integrable_norm_sq _,
    integral_finsetSum _ fun i _ => Freq.schwartz_integrable_norm_sq _]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integral_norm_sq_fourier _).symm

theorem integral_ssp_eq {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ y, ‖sumSecondPartialsAt u y‖ ^ 2 = ∫ ξ, ‖𝓕 (sspS (toRapid hu hc)) ξ‖ ^ 2 := by
  have e : ∀ y, ‖sumSecondPartialsAt u y‖ ^ 2 = ‖(sspS (toRapid hu hc)) y‖ ^ 2 := by
    intro y
    rw [coe_sspS_toRapid hu hc, Freq.norm_complexifyVec_eq]
  simp_rw [e]
  exact (integral_norm_sq_fourier _).symm

end Internal.SupBoundTestField

open Internal.SupBoundTestField in
/-- A smooth compactly supported field `u` on `ℝ³` satisfies `|u(x)|² ≤ (1/(2π)) ‖∇u‖ ‖Δu‖` at every
`x`, with `L²` norms on the right. The proof bounds `|u(x)|` by `∫ |û|` (`norm_le_integral`) and
splits `|û| ≤ (t w |û|² + 1/(t w))/2` with the weight `w(ξ) = l · 4π²|ξ|² + l⁻¹ · 16π⁴|ξ|⁴`, where
the Plancherel identities `integral_grad_eq` and `integral_ssp_eq` give
`∫ w |û|² = l ‖∇u‖² + ‖Δu‖²/l`, and `∫ 1/w = 1/(4π)` by `integral_inv_radial`. This holds for all
`l > 0` and `t > 0`, and `sq_le_sqrt_mul_sqrt_of_forall` turns it into the claim. -/
theorem supBound_test_field (u : Space → Space) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (x : Space) :
    ‖u x‖ ^ 2 ≤ (1 / (2 * Real.pi)) *
      Real.sqrt (∫ y, ∑ i : Fin 3, ‖fderiv ℝ u y (unitVector i)‖ ^ 2) *
      Real.sqrt (∫ y, ‖sumSecondPartialsAt u y‖ ^ 2) := by
  set S := toRapid hu hc with hS
  have hx : ‖u x‖ ≤ ∫ ξ, ‖𝓕 S ξ‖ := by
    rw [← Freq.norm_complexifyVec_eq]
    exact norm_le_integral S x
  have iG : Integrable (fun ξ : Space => 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 S ξ‖ ^ 2) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Fin 3))
      fun k _ => Freq.schwartz_integrable_norm_sq (𝓕 (∂_{unitVector k} S))
    refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
    exact sum_norm_sq_transform_partialDeriv S ξ
  have iL : Integrable (fun ξ : Space => 16 * π ^ 4 * ‖ξ‖ ^ 4 * ‖𝓕 S ξ‖ ^ 2) :=
    (Freq.schwartz_integrable_norm_sq (𝓕 (sspS S))).congr
      (Filter.Eventually.of_forall fun ξ => norm_sq_transform_sspS S ξ)
  have hI : ∫ y, ∑ i : Fin 3, ‖fderiv ℝ u y (unitVector i)‖ ^ 2 =
      ∫ ξ, 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 S ξ‖ ^ 2 := by
    rw [integral_grad_eq hu hc]
    simp_rw [sum_norm_sq_transform_partialDeriv]
    rfl
  have hJ : ∫ y, ‖sumSecondPartialsAt u y‖ ^ 2 = ∫ ξ, 16 * π ^ 4 * ‖ξ‖ ^ 4 * ‖𝓕 S ξ‖ ^ 2 := by
    rw [integral_ssp_eq hu hc]
    simp_rw [norm_sq_transform_sspS]
    rfl
  refine sq_le_sqrt_mul_sqrt_of_forall (norm_nonneg _)
    (integral_nonneg fun y => Finset.sum_nonneg fun i _ => by positivity)
    (integral_nonneg fun y => by positivity) ?_
  intro l hl t ht
  refine hx.trans ?_
  rw [hI, hJ]
  have ha : 0 < l * (4 * π ^ 2) := by positivity
  have hb : 0 < l⁻¹ * (16 * π ^ 4) := by positivity
  have iR := integrable_inv_radial ha hb
  have iW : Integrable (fun ξ : Space =>
      l * (4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 S ξ‖ ^ 2) + l⁻¹ * (16 * π ^ 4 * ‖ξ‖ ^ 4 * ‖𝓕 S ξ‖ ^ 2)) :=
    (iG.const_mul l).add (iL.const_mul l⁻¹)
  calc ∫ ξ, ‖𝓕 S ξ‖
      ≤ ∫ ξ, (t * (l * (4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 S ξ‖ ^ 2) +
          l⁻¹ * (16 * π ^ 4 * ‖ξ‖ ^ 4 * ‖𝓕 S ξ‖ ^ 2)) +
          t⁻¹ * (l * (4 * π ^ 2) * ‖ξ‖ ^ 2 + l⁻¹ * (16 * π ^ 4) * ‖ξ‖ ^ 4)⁻¹) / 2 := by
        refine integral_mono_ae (𝓕 S).integrable.norm
          (((iW.const_mul t).add (iR.const_mul t⁻¹)).div_const 2) ?_
        filter_upwards [Measure.ae_ne volume 0] with ξ hξ
        have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hw : 0 < l * (4 * π ^ 2) * ‖ξ‖ ^ 2 + l⁻¹ * (16 * π ^ 4) * ‖ξ‖ ^ 4 := by positivity
        have h := le_half_mul_sq_add_inv (y := ‖𝓕 S ξ‖) hw ht
        refine h.trans (le_of_eq ?_)
        rw [mul_inv]
        ring
    _ = (t * (l * (∫ ξ, 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 S ξ‖ ^ 2) +
          (∫ ξ, 16 * π ^ 4 * ‖ξ‖ ^ 4 * ‖𝓕 S ξ‖ ^ 2) / l) + t⁻¹ * (1 / (4 * π))) / 2 := by
        rw [integral_div, integral_add (iW.const_mul t) (iR.const_mul t⁻¹), integral_const_mul,
          integral_const_mul, integral_add (iG.const_mul l) (iL.const_mul l⁻¹), integral_const_mul,
          integral_const_mul, integral_inv_radial ha hb, two_mul_pi_sq_div_sqrt_eq l hl]
        ring

end Breakdown
