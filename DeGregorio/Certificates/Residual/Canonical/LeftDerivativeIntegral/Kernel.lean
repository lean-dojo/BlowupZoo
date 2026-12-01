/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.SourceOrigin
public import DeGregorio.Certificates.Residual.Quadrature.LogConvolution

/-!
# Reflected source displacement on the left half

For targets in `[0,5]`, source points beyond eight are separated from both
logarithmic singularities. Adding the reflected logarithms before differentiating
gives the bound `|x-m|/3`. The source identity retains every cubic jet.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- Reflection gives a uniform nonsingular secant bound for the distant source. -/
theorem abs_evenLogOriginKernel_sub_le_far {x m y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 5) (hm : m ∈ Icc (0 : ℝ) 5) (hy : 8 ≤ y) :
    |evenLogOriginKernel x y - evenLogOriginKernel m y| ≤ |x - m| / 3 := by
  have hd (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 5) :
      HasDerivAt (fun t ↦ evenLogOriginKernel t y) (-2 * z / (y ^ 2 - z ^ 2)) z := by
    have hp : y + z ≠ 0 := by linarith [hz.1]
    have hn : y - z ≠ 0 := by linarith [hz.2]
    have hd0 : y ^ 2 - z ^ 2 ≠ 0 := by
      have hy2 : 64 ≤ y ^ 2 := by nlinarith [sq_nonneg (y - 8)]
      have hz2 : z ^ 2 ≤ 25 := by nlinarith [hz.1, hz.2]
      linarith
    unfold evenLogOriginKernel
    have hden : y * y + -(z * z) ≠ 0 := by simpa only [pow_two, sub_eq_add_neg] using hd0
    have hprod : y * (y * y) + (-(y * (z * z)) +
        (z * (y * y) + -(z * (z * z)))) ≠ 0 := by
      convert mul_ne_zero hp hd0 using 1
      ring
    have hvalid := And.intro hp (And.intro hn (And.intro hd0 (And.intro hden hprod)))
    cas using hvalid
  have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 5) :
      ‖deriv (fun t ↦ evenLogOriginKernel t y) z‖ ≤ (1 / 3 : ℝ) := by
    have hy2 : 64 ≤ y ^ 2 := by nlinarith [sq_nonneg (y - 8)]
    have hz2 : z ^ 2 ≤ 25 := by nlinarith [hz.1, hz.2]
    have hden : 0 < y ^ 2 - z ^ 2 := by linarith
    rw [(hd z hz).deriv, Real.norm_eq_abs, abs_div,
      abs_of_nonpos (by nlinarith [hz.1] : -2 * z ≤ 0), abs_of_pos hden]
    apply (div_le_iff₀ hden).mpr
    nlinarith [hz.2]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hd z hz).differentiableAt) hb (convex_Icc (0 : ℝ) 5) hm hx
  simpa only [Real.norm_eq_abs, one_div, mul_comm (3 : ℝ)⁻¹, ← div_eq_mul_inv] using h

/-- Subtracting the origin identities gives the exact two-target source displacement. -/
private theorem velocityThirdSource_sub_eq (x m : ℝ) :
    velocityThirdSource GlobalReplay.candidateSlopes x -
        velocityThirdSource GlobalReplay.candidateSlopes m =
      ∑ i : Fin 8000, (candidateCenteredCoefficients 3 i 0 : ℝ) *
        ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          (evenLogOriginKernel x y - evenLogOriginKernel m y) := by
  calc
    _ = (velocityThirdSource GlobalReplay.candidateSlopes x -
          velocityThirdSource GlobalReplay.candidateSlopes 0) -
        (velocityThirdSource GlobalReplay.candidateSlopes m -
          velocityThirdSource GlobalReplay.candidateSlopes 0) := by ring
    _ = _ := by
      rw [velocityThirdSource_sub_zero_eq, velocityThirdSource_sub_zero_eq,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_evenLogOriginKernel x _ _)
        (intervalIntegrable_evenLogOriginKernel m _ _), mul_sub]

/-- Absolute source displacement can be estimated panelwise after reflection. -/
theorem abs_velocityThirdSource_sub_le_sum (x m : ℝ) :
    |velocityThirdSource GlobalReplay.candidateSlopes x -
        velocityThirdSource GlobalReplay.candidateSlopes m| ≤
      ∑ i : Fin 8000, |(candidateCenteredCoefficients 3 i 0 : ℝ)| *
        ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          |evenLogOriginKernel x y - evenLogOriginKernel m y| := by
  rw [velocityThirdSource_sub_eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs
      (referenceMesh.panelLeft_lt_panelRight i).le) (abs_nonneg _)

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
