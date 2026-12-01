/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.OriginQuotient
public import DeGregorio.Stability.SmoothInitialization.Energy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import CAS.ExactTactic

/-!
# The singular derivative quotient from finite paper energy

For a negative Lipschitz profile vanishing at both support endpoints, the
weight (4.37) controls `x⁻²` throughout the interval. The constant depends only on
the Lipschitz constant. In particular, the derivative quotient needed by refined
Lemma 4.2 is a consequence of finite paper derivative energy, even without an
endpoint derivative of the zero extension.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, the weight `ψ` of (4.37), and Lemma 4.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace DeGregorio.LinearStability

/-- The two endpoint Lipschitz estimates give a global lower comparison for the
derivative weight. The factor `2` is a proved geometric bound. -/
private theorem inv_sq_le_derivativeEnergyWeight_of_lipschitzWith
    {f : ℝ → ℝ} {L x : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hf0 : f 0 = 0) (hfL : f L = 0)
    (hx : x ∈ Ioo 0 L) (hfx : f x < 0) :
    1 / x ^ 2 ≤ 2 * (K : ℝ) * derivativeEnergyWeight L f x := by
  have hL : 0 < L := hx.1.trans hx.2
  have hxne := hx.1.ne'
  have hLne := hL.ne'
  have hfne := hfx.ne
  have hnegf : 0 < -f x := neg_pos.mpr hfx
  have hleft : -f x ≤ (K : ℝ) * x := by
    simpa only [Real.dist_eq, hf0, sub_zero, abs_of_neg hfx, abs_of_pos hx.1] using
      hf.dist_le_mul x 0
  have hright : -f x ≤ (K : ℝ) * (L - x) := by
    have h := hf.dist_le_mul x L
    simpa only [Real.dist_eq, hfL, sub_zero, abs_of_neg hfx,
      abs_of_neg (sub_neg.mpr hx.2), neg_sub] using h
  have hscale : L ^ 2 * (-f x) ≤ 2 * (K : ℝ) * x * (L ^ 2 - x ^ 2) := by
    by_cases hhalf : x ≤ L / 2
    · have hs : 2 * x ^ 2 ≤ L ^ 2 := by
        have hsq := mul_self_le_mul_self hx.1.le hhalf
        nlinarith [sq_nonneg L]
      have h := mul_le_mul_of_nonneg_left hleft (sq_nonneg L)
      have hpos := mul_nonneg (mul_nonneg K.coe_nonneg hx.1.le) (sub_nonneg.mpr hs)
      nlinarith
    · have hs : L ^ 2 ≤ 2 * x * (L + x) := by
        have hxhalf : L / 2 ≤ x := (not_le.mp hhalf).le
        have hm : L * L ≤ (2 * x) * (L + x) :=
          mul_le_mul (by linarith) (by linarith [hx.1]) hL.le (by linarith)
        nlinarith
      have h := mul_le_mul_of_nonneg_left hright (sq_nonneg L)
      have hpos := mul_nonneg
        (mul_nonneg K.coe_nonneg (sub_pos.mpr hx.2).le) (sub_nonneg.mpr hs)
      nlinarith
  have heq : 2 * (K : ℝ) * derivativeEnergyWeight L f x - 1 / x ^ 2 =
      (2 * (K : ℝ) * x * (L ^ 2 - x ^ 2) - L ^ 2 * (-f x)) /
        (L ^ 2 * (-f x) * x ^ 2) := by
    unfold derivativeEnergyWeight
    cas
  have hnonneg : 0 ≤ 2 * (K : ℝ) * derivativeEnergyWeight L f x - 1 / x ^ 2 := by
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr hscale) (by positivity)
  linarith

/-- Finite energy in the weight forces the singular derivative quotient
into `L²`, including for a reference profile with endpoint slope jumps. -/
theorem memLp_div_id_of_derivativeEnergy
    {f g : ℝ → ℝ} {L : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hf0 : f 0 = 0) (hfL : f L = 0)
    (hfneg : ∀ x ∈ Ioo 0 L, f x < 0)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 L)))
    (henergy : IntegrableOn (fun x ↦ g x ^ 2 * derivativeEnergyWeight L f x) (Ioo 0 L)) :
    MemLp (fun x ↦ g x / x) 2 (volume.restrict (Ioo 0 L)) := by
  have hm : AEStronglyMeasurable (fun x ↦ g x / x) (volume.restrict (Ioo 0 L)) :=
    hg.div₀ measurable_id.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (henergy.const_mul (2 * (K : ℝ))).mono_nonneg (hm.pow 2)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := mul_le_mul_of_nonneg_left
    (inv_sq_le_derivativeEnergyWeight_of_lipschitzWith hf hf0 hfL hx (hfneg x hx))
    (sq_nonneg (g x))
  calc
    (g x / x) ^ 2 = g x ^ 2 * (1 / x ^ 2) := by rw [div_pow]; ring
    _ ≤ g x ^ 2 * (2 * (K : ℝ) * derivativeEnergyWeight L f x) := h
    _ = _ := by ring

/-- Finite derivative energy forces the normalized origin derivative.
Only continuity of that derivative at zero is needed. -/
theorem derivative_zero_of_derivativeEnergy
    {f q : ℝ → ℝ} {L : ℝ} {K : ℝ≥0}
    (hL : 0 < L) (hf : LipschitzWith K f) (hf0 : f 0 = 0) (hfL : f L = 0)
    (hfneg : ∀ x ∈ Ioo 0 L, f x < 0) (hqc : ContinuousAt (deriv q) 0)
    (henergy : IntegrableOn (fun x ↦ deriv q x ^ 2 * derivativeEnergyWeight L f x)
      (Ioo 0 L)) : deriv q 0 = 0 := by
  have hquot := memLp_div_id_of_derivativeEnergy hf hf0 hfL hfneg
    (measurable_deriv q).aestronglyMeasurable henergy
  exact PDE.Analysis.Calculus.eq_zero_of_continuousAt_integrable_div_id hL hqc
    (hquot.integrable (by norm_num : (1 : ENNReal) ≤ 2))

end DeGregorio.LinearStability
