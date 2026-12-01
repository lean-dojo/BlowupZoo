/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.Nonlinear
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Domain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Nonlinear coefficient domains from fixed weight bounds

Absolute logarithmic weight bounds control both signs of the transport densities.
This supplies their integrability from finite energy. The cubic cross term is
integrable by multiplying two L² factors by the bounded function `x ω √ψ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.LinearStability

/-- The same fixed logarithmic weight bound controls the absolute transport density. -/
theorem abs_transportWeightDerivative_le_of_weight_bound
    {L c B U x : ℝ} {u uX w wX : ℝ → ℝ}
    (hU : 0 ≤ U) (hw : 0 ≤ w x)
    (hc : |c| ≤ U) (huX : |uX x| ≤ U)
    (htransport : |transportProfile c u x| ≤ 2 * min x (L - x) * U)
    (hweight : min x (L - x) * |wX x| ≤ B * w x) :
    |transportWeightDerivative c u uX w wX x| ≤
      2 * (1 + B) * U * w x := by
  have hstretch : |(c + uX x) * w x| ≤ 2 * U * w x := by
    rw [abs_mul, abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_right _ hw
    linarith [abs_add_le c (uX x)]
  have hprod : |transportProfile c u x * wX x| ≤ 2 * U * (B * w x) := by
    rw [abs_mul]
    calc
      _ ≤ (2 * min x (L - x) * U) * |wX x| :=
        mul_le_mul_of_nonneg_right htransport (abs_nonneg _)
      _ = (2 * U) * (min x (L - x) * |wX x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweight (by positivity)
  unfold transportWeightDerivative
  calc
    _ ≤ |(c + uX x) * w x| + |transportProfile c u x * wX x| := abs_add_le _ _
    _ ≤ 2 * U * w x + 2 * U * (B * w x) := add_le_add hstretch hprod
    _ = _ := by ring

/-- Dividing the absolute transport bound by the positive weight controls the
derivative damping coefficient in both directions. -/
theorem abs_derivativeDampingCoefficient_le
    {c A x : ℝ} {u uX w wX : ℝ → ℝ}
    (hw : 0 < w x)
    (htransport : |transportWeightDerivative c u uX w wX x| ≤ 2 * A * w x) :
    |derivativeDampingCoefficient c u uX w wX x| ≤ A := by
  unfold derivativeDampingCoefficient
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hw)]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hw)).mpr
  nlinarith only [htransport]

/-- The vorticity damping also includes stretching by the normalization and velocity. -/
theorem abs_dampingCoefficient_le
    {c A U x : ℝ} {u uX w wX : ℝ → ℝ}
    (hw : 0 < w x) (hc : |c| ≤ U) (huX : |uX x| ≤ U)
    (htransport : |transportWeightDerivative c u uX w wX x| ≤ 2 * A * w x) :
    |dampingCoefficient c c u uX w wX x| ≤ 2 * U + A := by
  have hd := abs_derivativeDampingCoefficient_le hw htransport
  change |derivativeDampingCoefficient c u uX w wX x + (c + uX x)| ≤ _
  rw [add_comm (derivativeDampingCoefficient c u uX w wX x)]
  calc
    _ ≤ |c + uX x| + |derivativeDampingCoefficient c u uX w wX x| := abs_add_le _ _
    _ ≤ (|c| + |uX x|) + A := add_le_add (abs_add_le _ _) hd
    _ ≤ _ := by linarith

/-- Two L² factors and the fixed bound for `x √ψ` supply the nonlinear cross domain. -/
theorem integrable_nonlinear_cross_of_weight_bound
    {L X W : ℝ} {uXX q qX psi : ℝ → ℝ}
    (hX : 0 ≤ X) (hq : Measurable q) (hpsi : Measurable psi)
    (hpsi0 : ∀ x ∈ Ioo 0 L, 0 ≤ psi x)
    (hweight : ∀ x ∈ Ioo 0 L, |x| * √(psi x) ≤ X)
    (hqbound : ∀ x ∈ Ioo 0 L, |q x| ≤ W)
    (huXX : MemLp (fun x ↦ uXX x / x) 2 (volume.restrict (Ioo 0 L)))
    (hqX : MemLp (fun x ↦ qX x * √(psi x)) 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn (fun x ↦ uXX x * q x * qX x * psi x) (Ioo 0 L) := by
  have hm : Measurable (fun x : ℝ ↦ x * q x * √(psi x)) := by fun_prop
  have hb : ∀ᵐ x ∂volume.restrict (Ioo 0 L), ‖x * q x * √(psi x)‖ ≤ X * W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    calc
      _ = (|x| * √(psi x)) * |q x| := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ ≤ _ := mul_le_mul (hweight x hx) (hqbound x hx) (abs_nonneg _) hX
  apply ((huXX.integrable_mul hqX).bdd_mul hm.aestronglyMeasurable hb).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  change (x * q x * √(psi x)) * ((uXX x / x) * (qX x * √(psi x))) =
    uXX x * q x * qX x * psi x
  rw [show (x * q x * √(psi x)) * ((uXX x / x) * (qX x * √(psi x))) =
    uXX x * q x * qX x * (√(psi x)) ^ 2 by field_simp]
  rw [Real.sq_sqrt (hpsi0 x hx)]

end DeGregorio.LinearStability
