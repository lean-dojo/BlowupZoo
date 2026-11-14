/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Energy.Compact

/-!
# The Laplacian in a compactly weighted energy identity

For a smooth compactly supported weight `χ` and a smooth field `w`, integration by parts
gives `∫ χ ⟪w, Δw⟫ = -∫ χ |∇w|² + ½ ∫ |w|² Δχ`. The weight supplies integrability, so
`w` itself may grow at infinity.

## Main results

* `integral_weighted_laplacian`: the weighted Laplacian energy identity.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.LocalizedDifferenceEnergy

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness PDE

/-- `χ ‖∂ᵢw‖²` is integrable for a compactly supported continuous weight. -/
private theorem laplacian_integrable_weighted_partial_sq {χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hχ : Continuous χ) (hw : ContDiff ℝ ∞ w) (hcχ : HasCompactSupport χ)
    (i : Fin 3) :
    Integrable (fun x ↦ χ x * ‖∂[i] w x‖ ^ 2) :=
  (hχ.mul ((contDiff_top_partialDeriv hw).continuous.norm.pow 2)).integrable_of_hasCompactSupport
    hcχ.mul_right

/-- The one-coordinate weighted integration-by-parts identity. -/
private theorem integral_weighted_second_partial {χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) (hcχ : HasCompactSupport χ)
    (i : Fin 3) :
    (∫ x, χ x * ⟪w x, ∂[i] ∂[i] w x⟫_ℝ) = -(∫ x, χ x * ‖∂[i] w x‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 * ∂[i] ∂[i] χ x := by
  have hdw : ContDiff ℝ ∞ (∂[i] w) := contDiff_top_partialDeriv hw
  have hdχ : ContDiff ℝ ∞ (∂[i] χ) := contDiff_top_partialDeriv hχ
  have hi_cross : Integrable (fun x ↦
      ∂[i] χ x * ⟪w x, ∂[i] w x⟫_ℝ) :=
    (hdχ.continuous.mul (hw.continuous.inner hdw.continuous)).integrable_of_hasCompactSupport
      (hcχ.partialDeriv i).mul_right
  have hi_grad := laplacian_integrable_weighted_partial_sq hχ.continuous hw hcχ i
  have hfirst := PDE.Analysis.integral_inner_partialDeriv_eq_neg i ((hχ.smul hw).of_le (by simp))
    (hdw.of_le (by simp)) hcχ.smul_right
  have hfirst_rhs : (fun x ↦
      ⟪∂[i] (fun y ↦ χ y • w y) x, ∂[i] w x⟫_ℝ) =
      (fun x ↦ χ x * ‖∂[i] w x‖ ^ 2 + ∂[i] χ x * ⟪w x, ∂[i] w x⟫_ℝ) := by
    funext x
    rw [partialDeriv_smul (hχ.differentiable (by simp) x) (hw.differentiable (by simp) x),
      inner_add_left]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
  change (∫ x, ⟪χ x • w x, ∂[i] ∂[i] w x⟫_ℝ) =
    -(∫ x, ⟪∂[i] (fun y ↦ χ y • w y) x, ∂[i] w x⟫_ℝ) at hfirst
  simp only [real_inner_smul_left] at hfirst
  rw [hfirst_rhs, integral_add hi_grad hi_cross] at hfirst
  have hsecond := PDE.Analysis.integral_mul_partialDeriv_eq_neg i
    (hdχ.of_le (by simp)) ((hw.norm_sq ℝ).of_le (by simp)) (hcχ.partialDeriv i)
  have hsecond_lhs : (fun x ↦
      ∂[i] χ x * ∂[i] (fun y ↦ ‖w y‖ ^ 2) x) =
      (fun x ↦ 2 * (∂[i] χ x * ⟪w x, ∂[i] w x⟫_ℝ)) := by
    funext x
    change ∂[i] χ x * fderiv ℝ (fun y ↦ ‖w y‖ ^ 2) x (coordinateVector i) = _
    rw [fderiv_normsq hw]
    dsimp only [partialDeriv_eq_fderiv_coordinateVector]
    ring
  rw [hsecond_lhs, integral_const_mul] at hsecond
  simp only [mul_comm] at hfirst hsecond ⊢
  linarith

/-- Compactly weighted Laplacian energy identity for a smooth spatial vector field. -/
private theorem integral_weighted_laplacian {χ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) (hcχ : HasCompactSupport χ) :
    (∫ x, χ x * ⟪w x, ∑ i : Fin 3, ∂[i] ∂[i] w x⟫_ℝ) =
      -(∫ x, χ x * ∑ i : Fin 3, ‖∂[i] w x‖ ^ 2) + (1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 *
          ∑ i : Fin 3, ∂[i] ∂[i] χ x := by
  have hi_left (i : Fin 3) : Integrable (fun x ↦
      χ x * ⟪w x, ∂[i] ∂[i] w x⟫_ℝ) :=
    Continuous.integrable_of_hasCompactSupport
      (hχ.continuous.mul (hw.continuous.inner
        (contDiff_top_partialDeriv (contDiff_top_partialDeriv hw)).continuous))
      hcχ.mul_right
  have hi_right (i : Fin 3) : Integrable (fun x ↦
      ‖w x‖ ^ 2 * ∂[i] ∂[i] χ x) :=
    ((hw.continuous.norm.pow 2).mul (contDiff_top_partialDeriv
      (contDiff_top_partialDeriv hχ)).continuous).integrable_of_hasCompactSupport
      ((hcχ.partialDeriv i).partialDeriv i).mul_left
  simp only [inner_sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hi_left i),
    integral_finsetSum _
      (fun i _ ↦ laplacian_integrable_weighted_partial_sq hχ.continuous hw hcχ i),
    integral_finsetSum _ (fun i _ ↦ hi_right i)]
  simp_rw [integral_weighted_second_partial hχ hw hcχ]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- The same identity in the velocity-field notation used by Navier–Stokes. -/
theorem integral_weighted_spatialLaplacian {χ : ℝ^3 → ℝ} {w : VelocityField} {t : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ (fun x ↦ w (t, x)))
    (hcχ : HasCompactSupport χ) :
    (∫ x, χ x * ⟪w (t, x), spatialLaplacian w t x⟫_ℝ) =
      -(∫ x, χ x * ∑ i : Fin 3, ‖∂[i] (fun y ↦ w (t, y)) x‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ x, ‖w (t, x)‖ ^ 2 *
          ∑ i : Fin 3, ∂[i] ∂[i] χ x :=
  integral_weighted_laplacian hχ hw hcχ

end NavierStokesR3.LocalizedDifferenceEnergy
