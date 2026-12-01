/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.Moment
public import DeGregorio.LinearStability.VelocityMoments
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CAS.ExactTactic
public import PDE.Analysis.Fourier.HilbertTransform.QuotientBounds
public import DeGregorio.LinearStability.VelocityMoments.Lipschitz

/-!
# Weighted domains and normalization trace bounds

Singular weight floors give integrability of the normalization kernels
and quantitative bounds for their endpoint traces. These are the estimates (10.9) of the
supplementary material of Chen, Hou and Huang, with the exact constants `γ₁` and `γ₂` of (10.10).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.1, equations (10.9) and (10.10).
-/

/-!
## Normalization moments and their traces

Weighted integrability identifies the origin and support-endpoint
normalization moments. Their trace bounds retain the distinct weight-floor
hypotheses at the two endpoints.
-/

/-!
## Domains of the normalization trace kernels

The origin and endpoint lower bounds for the energy weight imply the reciprocal
weighted `L²` domains of all three velocity moments. In particular, the constants
of supplementary (10.10) of Chen, Hou and Huang are finite.

For the logarithmic kernel, `log t ≤ t - 1` bounds its product with `L - x`.
The resulting estimate is used only for integrability; the trace constants retain
the exact logarithmic kernel.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis

noncomputable section

namespace DeGregorio.LinearStability.VelocityMoments

/-- Multiplication by `x²` cancels the origin moment kernel. -/
private theorem abs_g0_mul_sq_le {L x : ℝ} (hx : x ∈ Ioo 0 L) :
    |g0 x * x ^ 2| ≤ 2 * L / Real.pi := by
  have hx0 := hx.1.ne'
  have heq : g0 x * x ^ 2 = -(2 / Real.pi * x) := by
    unfold g0
    cas using hx0
  rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hx.1.le)]
  calc
    2 / Real.pi * x ≤ 2 / Real.pi * L :=
      mul_le_mul_of_nonneg_left hx.2.le (by positivity)
    _ = _ := by cas

/-- The pole of the endpoint moment has a bounded residue on `(0,L)`. -/
theorem abs_gL_mul_sub_le {L x : ℝ} (hL : 0 < L) (hx : x ∈ Ioo 0 L) :
    |gL L x * (L - x)| ≤ 2 / Real.pi := by
  have hm : L - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hp : 0 < L + x := add_pos hL hx.1
  have hs : L ^ 2 - x ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hp.ne' hm
  have heq : gL L x * (L - x) = (2 / Real.pi) * (x / (L + x)) := by
    unfold gL
    cas using hs
  rw [heq, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg hx.1.le hp.le))]
  calc
    (2 / Real.pi) * (x / (L + x)) ≤ (2 / Real.pi) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_one hp).mpr (le_add_of_nonneg_left hL.le)
    _ = _ := mul_one _

/-- The logarithmic mean kernel has a bounded product with the endpoint distance.
This estimate gives a domain; the trace constant keeps the logarithm. -/
theorem abs_gc_mul_sub_le {L x : ℝ} (hL : 0 < L) (hx : x ∈ Ioo 0 L) :
    |gc L x * (L - x)| ≤ 2 / Real.pi := by
  have hm : 0 < L - x := sub_pos.mpr hx.2
  have hp : 0 < L + x := add_pos hL hx.1
  have hratio : 1 ≤ (L + x) / (L - x) :=
    (le_div_iff₀ hm).mpr (by linarith [hx.1])
  have hlog : 0 ≤ Real.log ((L + x) / (L - x)) := Real.log_nonneg hratio
  have hden : 0 < L * Real.pi := mul_pos hL Real.pi_pos
  have heq : gc L x * (L - x) =
      Real.log ((L + x) / (L - x)) * (L - x) / (L * Real.pi) := by
    unfold gc
    generalize Real.log ((L + x) / (L - x)) = z
    cas
  rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg hlog hm.le) hden.le)]
  calc
    Real.log ((L + x) / (L - x)) * (L - x) / (L * Real.pi) ≤
        (((L + x) / (L - x)) - 1) * (L - x) / (L * Real.pi) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hp hm)) hm.le)
        hden.le
    _ = (2 / Real.pi) * (x / L) := by cas using hm.ne'
    _ ≤ (2 / Real.pi) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hL).mpr hx.2.le) (by positivity)
    _ = _ := mul_one _

/-- The inverse fourth-power origin floor places the origin trace kernel in
reciprocal-weight `L²`. The weight may be arbitrary off `(0,L)`. -/
theorem memLp_g0_div_sqrt_of_origin_floor
    {L a : ℝ} {φ : ℝ → ℝ} (ha : 0 < a)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hfloor : ∀ x ∈ Ioo 0 L, a / x ^ 4 ≤ φ x) :
    MemLp (fun x ↦ g0 x / √(φ x)) 2 (volume.restrict (Ioo 0 L)) := by
  have hm : Measurable g0 := by unfold g0; fun_prop
  apply memLp_div_sqrt_of_mul_bound hm.aestronglyMeasurable hφ ha
    (r := fun x ↦ x ^ 2) (B := 2 * L / Real.pi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pow_ne_zero _ hx.1.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [← pow_mul] using hfloor x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact abs_g0_mul_sq_le hx

/-- The inverse square endpoint floor gives the endpoint moment domain. -/
theorem memLp_gL_div_sqrt_of_endpoint_floor
    {L b : ℝ} {φ : ℝ → ℝ} (hL : 0 < L) (hb : 0 < b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hfloor : ∀ x ∈ Ioo 0 L, b / (x - L) ^ 2 ≤ φ x) :
    MemLp (fun x ↦ gL L x / √(φ x)) 2 (volume.restrict (Ioo 0 L)) := by
  have hm : Measurable (gL L) := by unfold gL; fun_prop
  apply memLp_div_sqrt_of_mul_bound hm.aestronglyMeasurable hφ hb
    (r := fun x ↦ L - x) (B := 2 / Real.pi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (sub_pos.mpr hx.2).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [sub_sq_comm L x] using hfloor x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact abs_gL_mul_sub_le hL hx

/-- The same endpoint floor controls the logarithmic mean moment domain. -/
theorem memLp_gc_div_sqrt_of_endpoint_floor
    {L b : ℝ} {φ : ℝ → ℝ} (hL : 0 < L) (hb : 0 < b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hfloor : ∀ x ∈ Ioo 0 L, b / (x - L) ^ 2 ≤ φ x) :
    MemLp (fun x ↦ gc L x / √(φ x)) 2 (volume.restrict (Ioo 0 L)) := by
  have hm : Measurable (gc L) := by unfold gc; fun_prop
  apply memLp_div_sqrt_of_mul_bound hm.aestronglyMeasurable hφ hb
    (r := fun x ↦ L - x) (B := 2 / Real.pi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (sub_pos.mpr hx.2).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [sub_sq_comm L x] using hfloor x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact abs_gc_mul_sub_le hL hx

end DeGregorio.LinearStability.VelocityMoments
end
end

/-!
## Normalization rate traces from the velocity moments

For a compact Lipschitz odd Hilbert pair, the normalized primitive velocity
determines the rate `d = -v(L)/L`. Its two combinations `d + v'(0)` and `d + v'(L)`
are controlled by the exact moment constants of supplementary (10.9) and (10.10) of
Chen, Hou and Huang.

The kernel domains follow from the energy weight's origin and endpoint floors;
the moment identities and trace estimates are proved.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped NNReal

noncomputable section

namespace DeGregorio.LinearStability.VelocityMoments

/-- The exact origin normalization trace constant `γ₁` in (10.10). -/
def originRateTraceConstant (L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  √(∫ x in Ioo 0 L, (gc L x + g0 x) ^ 2 / φ x)

/-- The exact endpoint normalization trace constant `γ₂` in (10.10). -/
def endpointRateTraceConstant (L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  √(∫ x in Ioo 0 L, (gc L x + gL L x) ^ 2 / φ x)

/-- The origin trace constant is an ordinary finite integral under the two
singular weight floors, so the Bochner integral is not a junk value. -/
theorem integrable_originRateTrace_density
    {L a b : ℝ} {φ : ℝ → ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hφ₀ : ∀ x ∈ Ioo 0 L, a / x ^ 4 ≤ φ x)
    (hφL : ∀ x ∈ Ioo 0 L, b / (x - L) ^ 2 ≤ φ x) :
    IntegrableOn (fun x ↦ (gc L x + g0 x) ^ 2 / φ x) (Ioo 0 L) := by
  have hpos : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < φ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (div_pos ha (pow_pos hx.1 4)).trans_le (hφ₀ x hx)
  have hn : MemLp (fun x ↦ (gc L x + g0 x) / √(φ x))
      2 (volume.restrict (Ioo 0 L)) := by
    simpa only [Pi.add_def, add_div] using
      (memLp_gc_div_sqrt_of_endpoint_floor hL hb hφ hφL).add
        (memLp_g0_div_sqrt_of_origin_floor ha hφ hφ₀)
  simpa only [IntegrableOn, pow_two] using integrable_mul_div_of_memLp_div_sqrt hpos hn hn

/-- The endpoint trace constant is finite under the endpoint weight floor. -/
theorem integrable_endpointRateTrace_density
    {L b : ℝ} {φ : ℝ → ℝ} (hL : 0 < L) (hb : 0 < b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hφL : ∀ x ∈ Ioo 0 L, b / (x - L) ^ 2 ≤ φ x) :
    IntegrableOn (fun x ↦ (gc L x + gL L x) ^ 2 / φ x) (Ioo 0 L) := by
  have hpos : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < φ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (div_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))).trans_le (hφL x hx)
  have hn : MemLp (fun x ↦ (gc L x + gL L x) / √(φ x))
      2 (volume.restrict (Ioo 0 L)) := by
    simpa only [Pi.add_def, add_div] using
      (memLp_gc_div_sqrt_of_endpoint_floor hL hb hφ hφL).add
        (memLp_gL_div_sqrt_of_endpoint_floor hL hb hφ hφL)
  simpa only [IntegrableOn, pow_two] using integrable_mul_div_of_memLp_div_sqrt hpos hn hn

/-- The normalized Hilbert velocity satisfies the origin trace bound,
with the exact reciprocal-weight moment constant. Odd Lipschitz input supported in `[-L, L]`
may have nonzero boundary slopes. -/
theorem abs_normalization_add_origin_le
    {q v vX φ : ℝ → ℝ} {Kq : ℝ≥0} {L d a b : ℝ}
    (hpair : IsHilbertPair q vX) (hvX : Continuous vX)
    (hq : LipschitzWith Kq q) (hodd : Function.Odd q)
    (hsupport : ∀ y, L ≤ y → q y = 0)
    (hv : ∀ y, HasDerivAt v (vX y) y) (hv0 : v 0 = 0)
    (hnormalization : d * L + v L = 0)
    (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hφ₀ : ∀ y ∈ Ioo 0 L, a / y ^ 4 ≤ φ y)
    (hφL : ∀ y ∈ Ioo 0 L, b / (y - L) ^ 2 ≤ φ y)
    (henergy : IntegrableOn (fun y ↦ q y ^ 2 * φ y) (Ioo 0 L)) :
    |d + vX 0| ≤
      originRateTraceConstant L φ * √(∫ y in Ioo 0 L, q y ^ 2 * φ y) := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hpv := hpair.eq_hilbertPV_of_lipschitzWith_compactSupport hvX hq hc
  obtain ⟨h0, hmean, _⟩ := coefficient_moments_of_lipschitzWith hL hq hodd hsupport
    (fun x ↦ congrFun hpv x) hv hv0
  have hd : d = -v L / L := by
    apply (eq_div_iff hL.ne').mpr
    linarith
  have hpos : ∀ᵐ y ∂volume.restrict (Ioo 0 L), 0 < φ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (div_pos ha (pow_pos hy.1 4)).trans_le (hφ₀ y hy)
  have hqW := memLp_mul_sqrt_of_integrable_weighted_sq_ae
    hq.continuous.aestronglyMeasurable hφ (hpos.mono fun _ hy ↦ hy.le) henergy
  have hm0 := memLp_g0_div_sqrt_of_origin_floor ha hφ hφ₀
  have hmc := memLp_gc_div_sqrt_of_endpoint_floor hL hb hφ hφL
  have hmoment : (∫ y in Ioo 0 L, (gc L y + g0 y) * q y) = d + vX 0 := by
    simp_rw [add_mul]
    rw [integral_add (integrable_mul_of_memLp_div_sqrt hpos hmc hqW)
      (integrable_mul_of_memLp_div_sqrt hpos hm0 hqW), hmean, h0, hd]
  have hn : MemLp (fun y ↦ (gc L y + g0 y) / √(φ y))
      2 (volume.restrict (Ioo 0 L)) := by
    simpa only [Pi.add_def, add_div] using hmc.add hm0
  rw [← hmoment]
  exact abs_integral_mul_le_weighted_sqrt hpos hn hqW

/-- The normalized Hilbert velocity satisfies the endpoint trace bound.
The endpoint floor alone gives both kernel domains. -/
theorem abs_normalization_add_endpoint_le
    {q v vX φ : ℝ → ℝ} {Kq : ℝ≥0} {L d b : ℝ}
    (hpair : IsHilbertPair q vX) (hvX : Continuous vX)
    (hq : LipschitzWith Kq q) (hodd : Function.Odd q)
    (hsupport : ∀ y, L ≤ y → q y = 0)
    (hv : ∀ y, HasDerivAt v (vX y) y) (hv0 : v 0 = 0)
    (hnormalization : d * L + v L = 0)
    (hL : 0 < L) (hb : 0 < b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hφL : ∀ y ∈ Ioo 0 L, b / (y - L) ^ 2 ≤ φ y)
    (henergy : IntegrableOn (fun y ↦ q y ^ 2 * φ y) (Ioo 0 L)) :
    |d + vX L| ≤
      endpointRateTraceConstant L φ * √(∫ y in Ioo 0 L, q y ^ 2 * φ y) := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hpv := hpair.eq_hilbertPV_of_lipschitzWith_compactSupport hvX hq hc
  obtain ⟨_, hmean, hright⟩ := coefficient_moments_of_lipschitzWith hL hq hodd hsupport
    (fun x ↦ congrFun hpv x) hv hv0
  have hd : d = -v L / L := by
    apply (eq_div_iff hL.ne').mpr
    linarith
  have hpos : ∀ᵐ y ∂volume.restrict (Ioo 0 L), 0 < φ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (div_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.2.ne))).trans_le (hφL y hy)
  have hqW := memLp_mul_sqrt_of_integrable_weighted_sq_ae
    hq.continuous.aestronglyMeasurable hφ (hpos.mono fun _ hy ↦ hy.le) henergy
  have hmL := memLp_gL_div_sqrt_of_endpoint_floor hL hb hφ hφL
  have hmc := memLp_gc_div_sqrt_of_endpoint_floor hL hb hφ hφL
  have hmoment : (∫ y in Ioo 0 L, (gc L y + gL L y) * q y) = d + vX L := by
    simp_rw [add_mul]
    rw [integral_add (integrable_mul_of_memLp_div_sqrt hpos hmc hqW)
      (integrable_mul_of_memLp_div_sqrt hpos hmL hqW), hmean, hright, hd]
  have hn : MemLp (fun y ↦ (gc L y + gL L y) / √(φ y))
      2 (volume.restrict (Ioo 0 L)) := by
    simpa only [Pi.add_def, add_div] using hmc.add hmL
  rw [← hmoment]
  exact abs_integral_mul_le_weighted_sqrt hpos hn hqW

end DeGregorio.LinearStability.VelocityMoments
end
end
