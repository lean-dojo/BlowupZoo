/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Energy
public import PDE.Fluid.DeGregorio.DynamicRescaling.Stationary
public import PDE.Analysis.MeasureTheory.Lp.IntervalMultiplier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Vorticity transport at singular endpoints

The normalized weight traces are `x⁴ φ` and `(L-x)² φ`. Together with the
corresponding vorticity and transport traces they give integrability of the raw
transport pairing and vanishing energy flux. Endpoint traces are one-sided;
they need not equal values of totalized derivatives.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.1.3, where the boundary terms of integration by parts in `ω` vanish; Section 4.2, the
  integration by parts that gives the damping term (4.8), and the orders `φ = O(x⁻⁴)` near `x = 0`
  and `φ = O((x - L)⁻²)` near `x = L` noted after it.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DeGregorio.LinearStability

/-- The normalized traces at the singular endpoints make the raw vorticity
transport pairing integrable. -/
theorem integrable_vorticity_transport_of_normalized_traces
    {L c p0 pL a0 aL b0 bL d0 dL : ℝ} {u q φ : ℝ → ℝ}
    (hc : ContinuousOn (transportProfile c u) (Ioo 0 L))
    (hq : ContinuousOn q (Ioo 0 L))
    (hqd : ContinuousOn (deriv q) (Ioo 0 L))
    (hφ : ContinuousOn φ (Ioo 0 L))
    (ht0 : Tendsto (fun x ↦ transportProfile c u x / x) (𝓝[>] 0) (𝓝 a0))
    (htL : Tendsto (fun x ↦ transportProfile c u x / (L - x)) (𝓝[<] L) (𝓝 aL))
    (hp0 : Tendsto (fun x ↦ x ^ 4 * φ x) (𝓝[>] 0) (𝓝 p0))
    (hpL : Tendsto (fun x ↦ (L - x) ^ 2 * φ x) (𝓝[<] L) (𝓝 pL))
    (hq0 : Tendsto (fun x ↦ q x / x ^ 2) (𝓝[>] 0) (𝓝 b0))
    (hqL : Tendsto (fun x ↦ q x / (L - x)) (𝓝[<] L) (𝓝 bL))
    (hqd0 : Tendsto (fun x ↦ deriv q x / x) (𝓝[>] 0) (𝓝 d0))
    (hqdL : Tendsto (deriv q) (𝓝[<] L) (𝓝 dL)) :
    IntegrableOn (fun x ↦ transportWeight c u φ x * (2 * q x * deriv q x))
      (Ioo 0 L) := by
  have hi : ContinuousOn
      (fun x ↦ transportWeight c u φ x * (2 * q x * deriv q x)) (Ioo 0 L) := by
    unfold transportWeight
    exact (hc.mul hφ).mul ((continuousOn_const.mul hq).mul hqd)
  have hleft : Tendsto
      (fun x ↦ transportWeight c u φ x * (2 * q x * deriv q x))
      (𝓝[>] 0) (𝓝 (2 * (a0 * p0 * b0 * d0))) := by
    apply (((ht0.mul hp0).mul hq0).mul hqd0).const_mul 2 |>.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    unfold transportWeight
    field_simp
  have hright : Tendsto
      (fun x ↦ transportWeight c u φ x * (2 * q x * deriv q x))
      (𝓝[<] L) (𝓝 (2 * (aL * pL * bL * dL))) := by
    apply (((htL.mul hpL).mul hqL).mul hqdL).const_mul 2 |>.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxL : L - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    unfold transportWeight
    field_simp
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_continuousOn_tendsto hi hleft hright
  exact (MemLp.of_bound (hi.aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hC x hx)).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 1)

/-- The left flux vanishes from the normalized fourth-order weight and quadratic
vorticity traces. The transport itself vanishes at the origin. -/
theorem tendsto_vorticity_flux_origin
    {c p b : ℝ} {u q φ : ℝ → ℝ}
    (ht : Tendsto (transportProfile c u) (𝓝[>] 0) (𝓝 0))
    (hp : Tendsto (fun x ↦ x ^ 4 * φ x) (𝓝[>] 0) (𝓝 p))
    (hq : Tendsto (fun x ↦ q x / x ^ 2) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := (ht.mul hp).mul (hq.pow 2)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  unfold transportWeight
  field_simp

/-- The right flux uses one-sided traces and the endpoint-normalized transport. -/
theorem tendsto_vorticity_flux_right
    {L c p b : ℝ} {u q φ : ℝ → ℝ}
    (ht : Tendsto (transportProfile c u) (𝓝[<] L) (𝓝 0))
    (hp : Tendsto (fun x ↦ (L - x) ^ 2 * φ x) (𝓝[<] L) (𝓝 p))
    (hq : Tendsto (fun x ↦ q x / (L - x)) (𝓝[<] L) (𝓝 b)) :
    Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[<] L) (𝓝 0) := by
  have h := (ht.mul hp).mul (hq.pow 2)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxL : L - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  unfold transportWeight
  field_simp

/-- Vorticity-energy IBP for the equal-rate residual. All integrability and
boundary hypotheses concern its spatial factors. -/
theorem integral_stationaryResidual_mul_eq_damping
    {L c : ℝ} {u q φ : ℝ → ℝ}
    (hL : 0 < L)
    (hu : ∀ x ∈ Ioo 0 L, HasDerivAt u (deriv u x) x)
    (hq : ∀ x ∈ Ioo 0 L, HasDerivAt q (deriv q x) x)
    (hφ : ∀ x ∈ Ioo 0 L, HasDerivAt φ (deriv φ x) x)
    (hφne : ∀ x ∈ Ioo 0 L, φ x ≠ 0)
    (hw : IntegrableOn (fun x ↦
      transportWeightDerivative c u (deriv u) φ (deriv φ) x * q x ^ 2) (Ioo 0 L))
    (ht : IntegrableOn (fun x ↦
      transportWeight c u φ x * (2 * q x * deriv q x)) (Ioo 0 L))
    (hg : IntegrableOn (dampingGrowthIntegrand c (deriv u) q φ) (Ioo 0 L))
    (hleft : Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun x ↦ transportWeight c u φ x * q x ^ 2) (𝓝[<] L) (𝓝 0)) :
    (∫ x in Ioo 0 L, q x * stationaryResidual 1 c c q u x * φ x) =
      ∫ x in Ioo 0 L, dampingCoefficient c c u (deriv u) φ (deriv φ) x *
        q x ^ 2 * φ x := by
  rw [← dampingTerm_eq_integral_dampingCoefficient hL hu hq hφ hφne hw ht hg hleft hright]
  unfold dampingTerm
  apply integral_congr_ae
  filter_upwards with x
  unfold stationaryResidual dampingTransportIntegrand dampingGrowthIntegrand transportProfile
  ring

end DeGregorio.LinearStability
