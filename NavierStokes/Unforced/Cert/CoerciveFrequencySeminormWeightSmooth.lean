/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes

/-!
# A Hardy inequality with the weight `1/(1 + |y|²)` for smooth functions of compact support

For a smooth function `u` of compact support on `ℝ³` and the weight `ρ(y) = 1/(1 + |y|²)` we prove
`∫ u² ρ ≤ 4 ∫ |∇u|²`. This is
`Breakdown.Coercive.FrequencySeminorm.Internal.weighted_sq_le_grad_smooth`, proved in full
generality by integrating `u² div b` by parts for the field `b(y) = y ρ(y)`, whose divergence is at
least `ρ`. `NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeightSlice` applies it to the
components of a test field.

## Motivation

The weighted `L²` bound of a perturbation rests on one inequality for scalar functions on `ℝ³`:
`∫ u²/(1 + |y|²) ≤ 4 ∫ |∇u|²`. This module proves it for smooth functions of compact support.
It serves the coercive estimate of a certificate (question `unforced`), in the proof that the
frequency seminorm of a perturbation is finite. The certificate, coercive and cell chains
reach it.

## The idea

Let `ρ(y) = 1/(1 + |y|²)` (`radialDamp`) and let `b(y) = y ρ(y)` (`radialField`, by
components). Then `div b = 3ρ - 2|y|²ρ² ≥ ρ`. For a smooth `u` of compact support, an
integration by parts gives `∫ u² ρ ≤ ∫ u² div b = -∫ 2u ∇u·b`. Pointwise,
`-2u ∂ⱼu bⱼ ≤ 2 (∂ⱼu)² + ½ (u bⱼ)²`, and `Σⱼ (u bⱼ)² = u² ρ² |y|² ≤ u² ρ`. So
`∫ u² ρ ≤ ½ ∫ u² ρ + 2 ∫ |∇u|²`, which is the claim.

## Main results

* **definition** `Breakdown.Coercive.FrequencySeminorm.Internal.radialDamp`: the weight
  `ρ(y) = 1/(1 + |y|²)`.
* **definition** `Breakdown.Coercive.FrequencySeminorm.Internal.radialField`: the component
  `yⱼ ρ(y)` of the field `y ρ(y)`.
* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.radialDiv_ge`:
  `ρ(y) ≤ Σⱼ ∂ⱼ(yⱼ ρ)(y)` at every point.
* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.weighted_sq_le_grad_smooth`: for
  a smooth `u : ℝ³ → ℝ` of compact support, `∫ u² ρ ≤ 4 ∫ Σⱼ (∂ⱼu)²`.
* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.contDiff_radialDamp`: `ρ` is
  smooth.

There are 6 further lemmas: the derivatives of `ρ` and of `yⱼ ρ`, and an integrability
criterion for continuous functions that vanish outside a compact support.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveNodes` and uses no result of the library.
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeightSlice` applies the inequality to the
components of a test field.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace FrequencySeminorm

namespace Internal

/-- The weight `ρ(y) = 1/(1 + |y|²)`. -/
def radialDamp (y : Space) : ℝ := (1 + ‖y‖ ^ 2)⁻¹

/-- The component `yⱼ ρ(y)` of the field `y ρ(y)`, with the weight `ρ(y) = 1/(1 + |y|²)`
(`radialDamp`). -/
def radialField (j : Fin 3) (y : Space) : ℝ := y j * radialDamp y

theorem fderiv_radialDamp_apply (j : Fin 3) (y : Space) :
    fderiv ℝ radialDamp y (unitVector j) = -(2 * y j) * radialDamp y ^ 2 := by
  have h0 : HasFDerivAt (fun x : Space => 1 + ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1
  have h1 := HasFDerivAt.comp y (hasFDerivAt_inv (𝕜 := ℝ) (zero_lt_one_add_norm_sq y).ne') h0
  rw [show radialDamp = (fun t : ℝ => t⁻¹) ∘ (fun x : Space => 1 + ‖x‖ ^ 2) from rfl, h1.fderiv]
  simp [unitVector, EuclideanSpace.inner_single_right]
  ring

theorem hasFDerivAt_coord (j : Fin 3) (y : Space) :
    HasFDerivAt (fun x : Space => x j) (EuclideanSpace.proj j : Space →L[ℝ] ℝ) y :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt

/-- The weight `ρ(y) = 1/(1 + |y|²)` (`radialDamp`) is smooth. -/
theorem contDiff_radialDamp : ContDiff ℝ ∞ radialDamp := by
  unfold radialDamp
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun y => (zero_lt_one_add_norm_sq y).ne'

theorem fderiv_radialField (j : Fin 3) (y : Space) :
    fderiv ℝ (radialField j) y (unitVector j) = radialDamp y - 2 * y j ^ 2 * radialDamp y ^ 2 := by
  have hc := hasFDerivAt_coord j y
  have hd : DifferentiableAt ℝ radialDamp y := contDiff_radialDamp.differentiable (by simp) y
  have e : radialField j = fun x : Space => x j * radialDamp x := rfl
  rw [e, fderiv_fun_mul hc.differentiableAt hd, add_apply,
    smul_apply, smul_apply, fderiv_radialDamp_apply, hc.fderiv]
  simp [unitVector]
  ring

theorem contDiff_radialField (j : Fin 3) : ContDiff ℝ ∞ (radialField j) :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.mul contDiff_radialDamp

/-- For the weight `ρ(y) = 1/(1 + |y|²)`, `ρ(y) ≤ Σⱼ ∂ⱼ(yⱼ ρ)(y)` at every point. -/
theorem radialDiv_ge (y : Space) :
    radialDamp y ≤ ∑ j : Fin 3, fderiv ℝ (radialField j) y (unitVector j) := by
  simp only [fderiv_radialField]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  have hp := zero_lt_one_add_norm_sq y
  have hw : radialDamp y * (1 + ‖y‖ ^ 2) = 1 := by
    unfold radialDamp
    field_simp
  have hw0 : 0 ≤ radialDamp y := by unfold radialDamp; positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h3 : ‖y‖ ^ 2 * radialDamp y ^ 2 = radialDamp y - radialDamp y ^ 2 := by
    have : ‖y‖ ^ 2 * radialDamp y = 1 - radialDamp y := by linarith
    calc ‖y‖ ^ 2 * radialDamp y ^ 2 = (‖y‖ ^ 2 * radialDamp y) * radialDamp y := by ring
      _ = _ := by rw [this]; ring
  nlinarith [mul_nonneg hw0 hw0]

theorem integrable_of_vanish {u : Space → ℝ} (hc : HasCompactSupport u) {F : Space → ℝ}
    (hF : Continuous F) (h : ∀ y, y ∉ tsupport u → F y = 0) : Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hc h)

/-- For a smooth `u : ℝ³ → ℝ` of compact support, `∫ u² ρ ≤ 4 ∫ Σⱼ (∂ⱼu)²` with the weight
`ρ(y) = 1/(1 + |y|²)`. -/
theorem weighted_sq_le_grad_smooth {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ y, u y ^ 2 * radialDamp y ≤ 4 * ∫ y, ∑ j : Fin 3, fderiv ℝ u y (unitVector j) ^ 2 := by
  have hdu : Differentiable ℝ u := hu.differentiable (by simp)
  have hcu : Continuous u := hu.continuous
  have hcd : ∀ j : Fin 3, Continuous (fun y => fderiv ℝ u y (unitVector j)) := fun j =>
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcb : ∀ j : Fin 3, Continuous (radialField j) := fun j => (contDiff_radialField j).continuous
  have hcdb : ∀ j : Fin 3, Continuous (fun y => fderiv ℝ (radialField j) y (unitVector j)) := fun j =>
    ((contDiff_radialField j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcw : Continuous radialDamp := contDiff_radialDamp.continuous
  have hz : ∀ y, y ∉ tsupport u → u y = 0 ∧ ∀ j : Fin 3, fderiv ℝ u y (unitVector j) = 0 := by
    intro y hy
    refine ⟨?_, fun j => ?_⟩
    · by_contra h
      exact hy (subset_tsupport u h)
    · rw [fderiv_of_notMem_tsupport ℝ hy]
      rfl
  have hfd : ∀ j : Fin 3, ∀ y, fderiv ℝ (fun x => u x * u x) y (unitVector j) =
      2 * u y * fderiv ℝ u y (unitVector j) := by
    intro j y
    rw [fderiv_fun_mul (hdu y) (hdu y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have key : ∀ j : Fin 3, ∫ y, u y ^ 2 * fderiv ℝ (radialField j) y (unitVector j) =
      ∫ y, -(2 * u y * fderiv ℝ u y (unitVector j) * radialField j y) := by
    intro j
    have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x => u x * u x) (g := radialField j) (v := unitVector j)
      (by
        simp only [hfd]
        exact integrable_of_vanish hc (((continuous_const.mul hcu).mul (hcd j)).mul (hcb j))
          fun y hy => by simp [(hz y hy).1])
      (integrable_of_vanish hc ((hcu.mul hcu).mul (hcdb j)) fun y hy => by simp [(hz y hy).1])
      (integrable_of_vanish hc ((hcu.mul hcu).mul (hcb j)) fun y hy => by simp [(hz y hy).1])
      (fun x _ => (hdu x).mul (hdu x))
      (fun x _ => (contDiff_radialField j).differentiable (by simp) x)
    simp only [hfd] at ibp
    rw [integral_neg]
    simp only [sq]
    exact ibp
  have iI : Integrable (fun y => u y ^ 2 * radialDamp y) :=
    integrable_of_vanish hc ((hcu.pow 2).mul hcw) fun y hy => by simp [(hz y hy).1]
  have iDiv : Integrable (fun y => u y ^ 2 * ∑ j : Fin 3, fderiv ℝ (radialField j) y (unitVector j)) :=
    integrable_of_vanish hc ((hcu.pow 2).mul (continuous_finsetSum _ fun j _ => hcdb j))
      fun y hy => by simp [(hz y hy).1]
  have iT : ∀ j : Fin 3, Integrable (fun y => u y ^ 2 * fderiv ℝ (radialField j) y (unitVector j)) :=
    fun j => integrable_of_vanish hc ((hcu.pow 2).mul (hcdb j)) fun y hy => by simp [(hz y hy).1]
  have iS : ∀ j : Fin 3, Integrable (fun y => -(2 * u y * fderiv ℝ u y (unitVector j) * radialField j y)) :=
    fun j => integrable_of_vanish hc ((((continuous_const.mul hcu).mul (hcd j)).mul (hcb j)).neg)
      fun y hy => by simp [(hz y hy).1]
  have iD : Integrable (fun y => ∑ j : Fin 3, fderiv ℝ u y (unitVector j) ^ 2) :=
    integrable_of_vanish hc (continuous_finsetSum _ fun j _ => (hcd j).pow 2)
      fun y hy => by simp [(hz y hy).2]
  have s1 : ∫ y, u y ^ 2 * radialDamp y ≤
      ∫ y, u y ^ 2 * ∑ j : Fin 3, fderiv ℝ (radialField j) y (unitVector j) :=
    integral_mono iI iDiv fun y => mul_le_mul_of_nonneg_left (radialDiv_ge y) (sq_nonneg _)
  have s2 : ∫ y, u y ^ 2 * ∑ j : Fin 3, fderiv ℝ (radialField j) y (unitVector j) =
      ∫ y, ∑ j : Fin 3, -(2 * u y * fderiv ℝ u y (unitVector j) * radialField j y) := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => iT j, integral_finsetSum _ fun j _ => iS j]
    exact Finset.sum_congr rfl fun j _ => key j
  have hpt : ∀ y, ∑ j : Fin 3, -(2 * u y * fderiv ℝ u y (unitVector j) * radialField j y) ≤
      1 / 2 * (u y ^ 2 * radialDamp y) + 2 * ∑ j : Fin 3, fderiv ℝ u y (unitVector j) ^ 2 := by
    intro y
    have hw0 : 0 ≤ radialDamp y := by unfold radialDamp; positivity
    have hw : radialDamp y * (1 + ‖y‖ ^ 2) = 1 := by
      unfold radialDamp
      field_simp
    have hterm : ∀ j : Fin 3, -(2 * u y * fderiv ℝ u y (unitVector j) * radialField j y) ≤
        2 * fderiv ℝ u y (unitVector j) ^ 2 + 1 / 2 * (u y * y j * radialDamp y) ^ 2 := by
      intro j
      unfold radialField
      nlinarith [sq_nonneg (2 * fderiv ℝ u y (unitVector j) + u y * y j * radialDamp y)]
    have hsum : ∑ j : Fin 3, (u y * y j * radialDamp y) ^ 2 = u y ^ 2 * radialDamp y ^ 2 * ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hle : u y ^ 2 * radialDamp y ^ 2 * ‖y‖ ^ 2 ≤ u y ^ 2 * radialDamp y := by
      have : radialDamp y * ‖y‖ ^ 2 ≤ 1 := by nlinarith
      calc u y ^ 2 * radialDamp y ^ 2 * ‖y‖ ^ 2 = (u y ^ 2 * radialDamp y) * (radialDamp y * ‖y‖ ^ 2) := by ring
        _ ≤ (u y ^ 2 * radialDamp y) * 1 :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg _) hw0)
        _ = _ := mul_one _
    calc _ ≤ ∑ j : Fin 3, (2 * fderiv ℝ u y (unitVector j) ^ 2 + 1 / 2 * (u y * y j * radialDamp y) ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 2 * ∑ j : Fin 3, fderiv ℝ u y (unitVector j) ^ 2 + 1 / 2 * ∑ j : Fin 3, (u y * y j * radialDamp y) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by rw [hsum]; linarith
  have s3 : ∫ y, ∑ j : Fin 3, -(2 * u y * fderiv ℝ u y (unitVector j) * radialField j y) ≤
      ∫ y, (1 / 2 * (u y ^ 2 * radialDamp y) + 2 * ∑ j : Fin 3, fderiv ℝ u y (unitVector j) ^ 2) :=
    integral_mono (integrable_finsetSum _ fun j _ => iS j) ((iI.const_mul _).add (iD.const_mul _)) hpt
  rw [integral_add (iI.const_mul _) (iD.const_mul _), integral_const_mul, integral_const_mul] at s3
  linarith

end Internal

end FrequencySeminorm

end Coercive

end Breakdown
