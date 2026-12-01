/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.Parity
public import PDE.Analysis.Fourier.HilbertTransform.RealPair.Sobolev.Weak
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.EvenSupport
public import DeGregorio.LinearStability.Estimates.Nonlinear
public import PDE.Spaces.Sobolev.Calculus.LipschitzCompactSupport
import CAS.ExactTactic

/-!
# Perturbation damping from a uniform velocity bound

Endpoint normalization and a uniform bound on the velocity derivative bound the
rate and the transport, and a logarithmic weight bound controls their contribution
to the time energy. The resulting constant is explicit; a stability application
must check that it is small enough for its chosen perturbation energy.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, the term `N T1 = ⟨T, ω_t² φ⟩` before (12.4), with the
  coefficient `T` of (10.11); here `T` is bounded through a uniform bound on `u_x`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis
open scoped NNReal

namespace DeGregorio.LinearStability

/-- Endpoint normalization bounds the rate by any uniform velocity derivative bound. -/
theorem abs_rate_le_of_normalized_velocity
    {L c U : ℝ} {u : ℝ → ℝ} (hL : 0 < L)
    (hu : ∀ x, HasDerivAt u (deriv u x) x)
    (huX : ∀ x ∈ Icc 0 L, |deriv u x| ≤ U)
    (hu0 : u 0 = 0) (hnormal : c * L + u L = 0) :
    |c| ≤ U := by
  have h := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hu x).hasDerivWithinAt) huX
    (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le)
  have huL : u L = -c * L := by linarith
  simp only [hu0, sub_zero, Real.norm_eq_abs, huL, abs_mul, abs_neg, abs_of_pos hL] at h
  nlinarith

/-- The normalized transport and logarithmic weight certificate give an absolute
bound for the perturbation damping coefficient. This also controls its negative part. -/
theorem abs_dampingCoefficient_le_of_weight_bound
    {L c B U x : ℝ} {u φ φX : ℝ → ℝ}
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hx : x ∈ Ioo 0 L) (hφ : 0 < φ x)
    (hc : |c| ≤ U) (hu : ∀ y, HasDerivAt u (deriv u y) y)
    (huX : ∀ y ∈ Icc 0 L, |deriv u y| ≤ U)
    (hu0 : u 0 = 0) (hnormal : c * L + u L = 0)
    (hweight : min x (L - x) * |φX x| ≤ B * φ x) :
    |dampingCoefficient c c u (deriv u) φ φX x| ≤
      (nonlinearTransportConstant B + 2) * U := by
  have hC : 0 ≤ nonlinearTransportConstant B := by
    unfold nonlinearTransportConstant
    positivity
  have ht := transportProfile_abs_le_min (uX := deriv u)
    ⟨hx.1.le, hx.2.le⟩ hc (fun y _ ↦ (hu y).hasDerivWithinAt) huX
    (by simp [transportProfile, hu0]) hnormal
  have hd := nonlinear_dampingCoefficient_le hC hφ hc (huX x ⟨hx.1.le, hx.2.le⟩)
    (transportWeightDerivative_le_of_weight_bound hU hφ.le hc
      (huX x ⟨hx.1.le, hx.2.le⟩) ht hweight)
  have htn : |transportProfile (-c) (fun y ↦ -u y) x| ≤ 2 * min x (L - x) * U := by
    convert ht using 1
    unfold transportProfile
    rw [show -c * x + -u x = -(c * x + u x) by cas, abs_neg]
  have hcn : |-c| ≤ U := by simpa only [abs_neg] using hc
  have hun : |-(deriv u x)| ≤ U := by
    simpa only [abs_neg] using huX x ⟨hx.1.le, hx.2.le⟩
  have hdn := nonlinear_dampingCoefficient_le hC hφ hcn hun
    (transportWeightDerivative_le_of_weight_bound (uX := fun y ↦ -deriv u y)
      hU hφ.le hcn hun htn hweight)
  have heq : dampingCoefficient (-c) (-c) (fun y ↦ -u y)
      (fun y ↦ -deriv u y) φ φX x = -dampingCoefficient c c u (deriv u) φ φX x := by
    unfold dampingCoefficient transportWeightDerivative transportProfile
    simp only [div_eq_mul_inv]
    cas
  rw [heq] at hdn
  exact abs_le.mpr ⟨by linarith, hd⟩

/-- A uniform velocity bound and endpoint normalization control the integrated damping.
The weight is measurable and positive, and the velocity bound `hvelocity` is a hypothesis. -/
theorem integral_perturbation_damping_le_of_velocity_bound
    {u q φ : ℝ → ℝ} {L c B U : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hu : ∀ x, HasDerivAt u (deriv u x) x)
    (hvelocity : ∀ x ∈ Icc 0 L, |deriv u x| ≤ U)
    (hu0 : u 0 = 0) (hnormal : c * L + u L = 0)
    (hφm : Measurable φ) (hφ : ∀ x ∈ Ioo 0 L, 0 < φ x)
    (hweight : ∀ x ∈ Ioo 0 L, min x (L - x) * |deriv φ x| ≤ B * φ x)
    (hq : IntegrableOn (fun x ↦ q x ^ 2 * φ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, dampingCoefficient c c u (deriv u) φ (deriv φ) x *
      q x ^ 2 * φ x) ≤
        (nonlinearTransportConstant B + 2) * U * ∫ x in Ioo 0 L, q x ^ 2 * φ x := by
  have hcU := abs_rate_le_of_normalized_velocity hL hu hvelocity hu0 hnormal
  have hbound : ∀ x ∈ Ioo 0 L,
      |dampingCoefficient c c u (deriv u) φ (deriv φ) x| ≤
        (nonlinearTransportConstant B + 2) * U :=
    fun x hx ↦ abs_dampingCoefficient_le_of_weight_bound hB hU hx (hφ x hx)
      hcU hu hvelocity hu0 hnormal (hweight x hx)
  have hm : Measurable (dampingCoefficient c c u (deriv u) φ (deriv φ)) := by
    have hum : Measurable u := (continuous_iff_continuousAt.mpr
      fun x ↦ (hu x).continuousAt).measurable
    unfold dampingCoefficient transportWeightDerivative transportProfile
    fun_prop
  have hd : IntegrableOn (fun x ↦ dampingCoefficient c c u (deriv u) φ (deriv φ) x *
      q x ^ 2 * φ x) (Ioo 0 L) := by
    have hbnd : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
        ‖dampingCoefficient c c u (deriv u) φ (deriv φ) x‖ ≤
          (nonlinearTransportConstant B + 2) * U :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hbound x hx
    unfold IntegrableOn
    simpa only [mul_assoc] using hq.bdd_mul hm.aestronglyMeasurable hbnd
  exact integral_coefficient_mul_sq_le (fun x hx ↦ (hφ x hx).le)
    (fun x hx ↦ (le_abs_self _).trans (hbound x hx)) hq hd

end DeGregorio.LinearStability
