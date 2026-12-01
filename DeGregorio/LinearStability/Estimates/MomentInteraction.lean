/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.VelocityMoments.Normalization
public import DeGregorio.LinearStability.Estimates.TimeCancellation
public import DeGregorio.LinearStability.Estimates.TimeInteraction

/-!
# Pointwise and integrated interaction from normalization moments

A normalized Hilbert pair supplies four Young-density bounds and their
integral estimate for an arbitrary support length and weights. These are the bounds on `NT₂`
in supplementary Sections 12.1 to 12.3 of Chen, Hou and Huang.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.1, equations (10.9) and (10.10), and
  Sections 12.1 to 12.3, equations (12.5) to (12.16).
-/

/-!
## The time interaction with the normalization traces discharged

The normalized Hilbert pair supplies the two endpoint traces, both
primitive remainders, and the weighted Hilbert estimates in the nonlinear
time-derivative estimate of supplementary Section 12 of Chen, Hou and Huang.
The constants are the exact trace constants `γ₁` and `γ₂` of (10.10).
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped NNReal

noncomputable section

namespace DeGregorio.LinearStability

open VelocityMoments

/-- The coefficient of the background vorticity in the time interaction estimate. -/
def timeMomentAmplitudeCoefficient (L : ℝ) (φ η₀ ηL : ℝ → ℝ) (x : ℝ) : ℝ :=
  originRateTraceConstant L φ * η₀ x + endpointRateTraceConstant L φ * ηL x

/-- The coefficient of the background spatial derivative. The two square roots
come from the origin and endpoint primitive estimates. -/
def timeMomentDerivativeCoefficient (L a b : ℝ) (φ η₀ ηL : ℝ → ℝ) (x : ℝ) : ℝ :=
  (√(x ^ 3 / (5 * a)) + originRateTraceConstant L φ) * x * η₀ x +
    (√((L - x) / (3 * b)) + endpointRateTraceConstant L φ) * (L - x) * ηL x

/-- The spectral pair, finite weighted energy and the weight floors imply
the four-term interaction bound. The normalization traces and kernel domains
are derived. -/
theorem abs_interactionCoefficient_le_of_weighted_moments
    {q v vX ω ωX φ η₀ ηL : ℝ → ℝ} {Kq : ℝ≥0}
    {L x d a b K E : ℝ}
    (hpair : IsHilbertPair q vX) (hvX : Continuous vX)
    (hq : LipschitzWith Kq q) (hodd : Function.Odd q)
    (hsupport : ∀ y, L ≤ y → q y = 0)
    (hsecond : MemLp (fun y ↦ q y / y ^ 2) 2 volume)
    (hv : ∀ y, HasDerivAt v (vX y) y) (hv0 : v 0 = 0)
    (hnormalization : d * L + v L = 0)
    (hx : x ∈ Ioo 0 L) (ha : 0 < a) (hb : 0 < b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hφ₀ : ∀ y ∈ Ioo 0 L, a / y ^ 4 ≤ φ y)
    (hφL : ∀ y ∈ Ioo 0 L, b / (y - L) ^ 2 + b / (y + L) ^ 2 ≤ φ y)
    (henergy : IntegrableOn (fun y ↦ q y ^ 2 * φ y) (Ioo 0 L))
    (hω : |ω x| ≤ K * E)
    (hη₀ : 0 ≤ η₀ x) (hηL : 0 ≤ ηL x) (hpartition : η₀ x + ηL x = 1) :
    |interactionCoefficient d d v vX ω ωX x| ≤
      |vX x - vX 0| * (η₀ x * K) * E + |vX x - vX L| * (ηL x * K) * E +
        timeMomentAmplitudeCoefficient L φ η₀ ηL x * |ω x| *
          √(∫ y in Ioo 0 L, q y ^ 2 * φ y) +
        timeMomentDerivativeCoefficient L a b φ η₀ ηL x * |ωX x| *
          √(∫ y in Ioo 0 L, q y ^ 2 * φ y) := by
  have hL : 0 < L := hx.1.trans hx.2
  have hfloorL (y : ℝ) (hy : y ∈ Ioo 0 L) : b / (y - L) ^ 2 ≤ φ y :=
    (le_add_of_nonneg_right (div_nonneg hb.le (sq_nonneg _))).trans (hφL y hy)
  have htrace₀ := abs_normalization_add_origin_le hpair hvX hq hodd hsupport hv hv0
    hnormalization hL ha hb hφ hφ₀ hfloorL henergy
  have htraceL := abs_normalization_add_endpoint_le hpair hvX hq hodd hsupport hv hv0
    hnormalization hL hb hφ hfloorL henergy
  exact abs_interactionCoefficient_le_of_hilbertPair hpair hvX hq hodd hsupport hsecond
    hv hv0 hnormalization hx ha hb hφ₀ hφL henergy hω htrace₀ htraceL hη₀ hηL hpartition

end DeGregorio.LinearStability
end
end

/-!
## Integrated time interaction from the Hilbert moments

We combine the normalization moment traces, the two primitive estimates and
the singular weighted Hilbert inequalities with the four Young terms of
supplementary Section 12.3 of Chen, Hou and Huang.

The input is a normalized Hilbert pair. The other hypotheses are the background
spatial bounds and energies, the finite quadratic densities, and the coefficient
bound to be certified.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis
open scoped NNReal

noncomputable section

namespace DeGregorio.LinearStability

/-- The integrated time interaction with the trace, primitive, and Hilbert norm
hypotheses derived from the pair. The two Hilbert weights are the explicit
origin and reflected endpoint weights. -/
theorem integral_interaction_le_coefficient_of_weighted_moments
    {q v vX ω ωX φ σ k η₀ ηL : ℝ → ℝ} {Kq : ℝ≥0}
    {L d a a' b τ₁ τ₂ τ₃ τ₄ E : ℝ}
    (hpair : IsHilbertPair q vX) (hvX : Continuous vX)
    (hq : LipschitzWith Kq q) (hodd : Function.Odd q)
    (hsupport : ∀ y, L ≤ y → q y = 0)
    (hsecond : MemLp (fun y ↦ q y / y ^ 2) 2 volume)
    (hv : ∀ y, HasDerivAt v (vX y) y) (hv0 : v 0 = 0)
    (hnormalization : d * L + v L = 0)
    (ha : 0 < a) (ha' : 0 ≤ a') (hb : 0 < b)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) (hτ₄ : 0 < τ₄)
    (hE : 0 < E)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L)))
    (hφ₀ : ∀ x ∈ Ioo 0 L, a / x ^ 4 ≤ φ x)
    (hφL : ∀ x ∈ Ioo 0 L, b / (x - L) ^ 2 + b / (x + L) ^ 2 ≤ φ x)
    (hσ : ∀ x ∈ Ioo 0 L, 0 < σ x)
    (hk : ∀ x ∈ Ioo 0 L, 0 ≤ k x)
    (hωpoint : ∀ x ∈ Ioo 0 L, |ω x| ≤ k x * E)
    (hη₀ : ∀ x ∈ Ioo 0 L, 0 ≤ η₀ x)
    (hηL : ∀ x ∈ Ioo 0 L, 0 ≤ ηL x)
    (hpartition : ∀ x ∈ Ioo 0 L, η₀ x + ηL x = 1)
    (henergy : IntegrableOn (fun x ↦ q x ^ 2 * φ x) (Ioo 0 L))
    (hbackground : (∫ x in Ioo 0 L, ω x ^ 2 * φ x) ≤ E ^ 2)
    (hbackgroundX : (∫ x in Ioo 0 L, ωX x ^ 2 * σ x) ≤ E ^ 2)
    (hN : IntegrableOn
      (fun x ↦ interactionCoefficient d d v vX ω ωX x * q x * φ x) (Ioo 0 L))
    (hω : IntegrableOn (fun x ↦ ω x ^ 2 * φ x) (Ioo 0 L))
    (hωX : IntegrableOn (fun x ↦ ωX x ^ 2 * σ x) (Ioo 0 L))
    (hR : IntegrableOn (fun x ↦ timeInteractionRemainder τ₁ τ₂ τ₃ τ₄
      (φ x) (a / x ^ 4 + a' / x ^ 2) (b / (x - L) ^ 2 + b / (x + L) ^ 2) (σ x)
      (η₀ x * k x) (ηL x * k x) (timeMomentAmplitudeCoefficient L φ η₀ ηL x)
      (timeMomentDerivativeCoefficient L a b φ η₀ ηL x) * q x ^ 2 * φ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, interactionCoefficient d d v vX ω ωX x * q x * φ x) ≤
      E * ∫ x in Ioo 0 L, timeInteractionCoefficient τ₁ τ₂ τ₃ τ₄
        (φ x) (a / x ^ 4 + a' / x ^ 2) (b / (x - L) ^ 2 + b / (x + L) ^ 2) (σ x)
        (η₀ x * k x) (ηL x * k x) (timeMomentAmplitudeCoefficient L φ η₀ ηL x)
        (timeMomentDerivativeCoefficient L a b φ η₀ ηL x) * q x ^ 2 * φ x := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hpv := hpair.eq_hilbertPV_of_lipschitzWith_compactSupport hvX hq hc
  have hp₂ := isHilbertPair_div_sq hq hc hodd hsecond
  have hp₁ := isHilbertPair_div_sub hq hc hodd.map_zero
  simp only [sub_zero] at hp₁
  have hpL := isHilbertPair_div_sub hq hc (hsupport L le_rfl)
  have heven : Function.Even (fun x ↦ hilbertPV q x - hilbertPV q L) :=
    fun x ↦ by simp only [hilbertPV_even_of_odd hodd x]
  have hr := memLp_div_add_of_even heven hpL.memLp_right
  have hnegative : q (-L) = 0 := by rw [hodd L, hsupport L le_rfl, neg_zero]
  have hqr : MemLp (fun x ↦ q x / (x + L)) 2 volume := by
    simpa only [sub_neg_eq_add] using
      (isHilbertPair_div_sub hq hc hnegative).memLp_left
  have hiq₁ := integrable_sq_mul_origin_weight
    (hsecond.restrict (Ioo 0 L)) (hp₁.memLp_left.restrict (Ioo 0 L)) a a'
  have hiq₂ := integrable_sq_mul_endpoint_weight
    (hpL.memLp_left.restrict (Ioo 0 L)) (hqr.restrict (Ioo 0 L)) b
  have hiH₁ : IntegrableOn
      (fun x ↦ (vX x - vX 0) ^ 2 * (a / x ^ 4 + a' / x ^ 2)) (Ioo 0 L) := by
    rw [hpv]
    exact integrable_sq_mul_origin_weight
      (hp₂.memLp_right.restrict (Ioo 0 L)) (hp₁.memLp_right.restrict (Ioo 0 L)) a a'
  have hiH₂ : IntegrableOn (fun x ↦ (vX x - vX L) ^ 2 *
      (b / (x - L) ^ 2 + b / (x + L) ^ 2)) (Ioo 0 L) := by
    rw [hpv]
    exact integrable_sq_mul_endpoint_weight
      (hpL.memLp_right.restrict (Ioo 0 L)) (hr.restrict (Ioo 0 L)) b
  have hH₁ : (∫ x in Ioo 0 L, (vX x - vX 0) ^ 2 * (a / x ^ 4 + a' / x ^ 2)) ≤
      ∫ x in Ioo 0 L, q x ^ 2 * (a / x ^ 4 + a' / x ^ 2) := by
    rw [hpv]
    exact integral_hilbertPV_origin_weight_le hq hc hodd hsupport hsecond ha.le ha'
  have hH₂ : (∫ x in Ioo 0 L, (vX x - vX L) ^ 2 *
      (b / (x - L) ^ 2 + b / (x + L) ^ 2)) ≤
      ∫ x in Ioo 0 L, q x ^ 2 * (b / (x - L) ^ 2 + b / (x + L) ^ 2) := by
    rw [hpv]
    exact integral_hilbertPV_endpoint_weight_le hq hc hodd hsupport hb.le
  have hφpos (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 < φ x :=
    (div_pos ha (pow_pos hx.1 4)).trans_le (hφ₀ x hx)
  apply integral_interaction_le_coefficient
    (H₁ := fun x ↦ vX x - vX 0) (H₂ := fun x ↦ vX x - vX L)
    (Y := √(∫ x in Ioo 0 L, q x ^ 2 * φ x))
    hτ₁ hτ₂ hτ₃ hτ₄ hE (Real.sqrt_nonneg _)
    (henergy := Real.sq_sqrt (integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (sq_nonneg _) (hφpos x hx).le)))
    (hHilbert₁ := hH₁) (hHilbert₂ := hH₂)
    (hbackground := hbackground) (hbackgroundX := hbackgroundX)
    (hN := hN) (hq := henergy) (hq₁ := hiq₁) (hq₂ := hiq₂) (hH₁ := hiH₁) (hH₂ := hiH₂)
    (hω := hω) (hωX := hωX) (hR := hR)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine ⟨hφpos x hx, ?_, ?_, hσ x hx⟩
    · exact add_pos_of_pos_of_nonneg (div_pos ha (pow_pos hx.1 4))
        (div_nonneg ha' (sq_nonneg _))
    · exact add_pos_of_pos_of_nonneg
        (div_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)))
        (div_nonneg hb.le (sq_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine ⟨mul_nonneg (hη₀ x hx) (hk x hx), mul_nonneg (hηL x hx) (hk x hx), ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hη₀ x hx))
        (mul_nonneg (Real.sqrt_nonneg _) (hηL x hx))
    · exact add_nonneg
        (mul_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          hx.1.le) (hη₀ x hx))
        (mul_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (sub_pos.mpr hx.2).le) (hηL x hx))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact abs_interactionCoefficient_le_of_weighted_moments hpair hvX hq hodd hsupport
      hsecond hv hv0 hnormalization hx ha hb hφ hφ₀ hφL henergy
      (hωpoint x hx) (hη₀ x hx) (hηL x hx) (hpartition x hx)

end DeGregorio.LinearStability
end
end
