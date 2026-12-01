/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.MomentInteraction
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.OddSupport
public import DeGregorio.LinearStability.Estimates.TimeDomain

/-!
# Weighted moment certificates and their finite-energy domains

The certificate records the weights, partition, Young parameters, and
uniform interaction bound of the time-derivative estimate in supplementary Sections 12.2 and
12.3 of Chen, Hou and Huang. Finite energies supply the required domains.

The moment estimate has three layers: `VelocityMoments.Normalization` makes the logarithmic
normalization kernels integrable and bounds the velocity traces, `MomentInteraction` bounds the
interaction with a normalized Hilbert pair and four Young parameters, and
`TimeMomentCertificate L φ σ` packages a partition, an amplitude envelope, weight floors and a
uniform coefficient bound. The coefficient bound of a certificate can change without touching the
transport or integration-by-parts arguments. Like the other `LinearStability` modules, these take
the support length, the singular weights and the coefficient certificates as inputs, and import
neither the reference profile nor its tables.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.1, equation (10.1), and Sections 12.2 and 12.3,
  equations (12.9) to (12.16).
-/

/-!
## Finite-energy domains for the normalized time interaction

The certificate contains only fixed weights, a partition, Young parameters,
and a bound on their coefficient. Smooth compact time vorticity and
finite weighted energies then give the origin quotient, Young densities,
and interaction domain required by the moment estimate.

The background functions in this estimate are the spatial perturbation and
its derivative, as in supplementary Section 12.2 of Chen, Hou and Huang.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.LinearStability

/-- Fixed spatial data for the four-term time interaction. The last field bounds
the interaction coefficient. -/
structure TimeMomentCertificate (L : ℝ) (φ σ : ℝ → ℝ) where
  /-- Coefficient of the inverse fourth-power origin weight. -/
  a : ℝ
  /-- Coefficient of the additional inverse-square origin weight. -/
  aPrime : ℝ
  /-- Common coefficient of the two reflected endpoint weights. -/
  b : ℝ
  /-- Young parameter for the origin Hilbert difference. -/
  τ₁ : ℝ
  /-- Young parameter for the endpoint Hilbert difference. -/
  τ₂ : ℝ
  /-- Young parameter for the perturbation amplitude term. -/
  τ₃ : ℝ
  /-- Young parameter for the perturbation derivative term. -/
  τ₄ : ℝ
  /-- Uniform upper bound for the explicit interaction coefficient. -/
  bound : ℝ
  /-- Spatial envelope multiplying the perturbation energy bound. -/
  k : ℝ → ℝ
  /-- Partition factor for the origin cancellation. -/
  η₀ : ℝ → ℝ
  /-- Partition factor for the endpoint cancellation. -/
  ηL : ℝ → ℝ
  /-- The inverse-fourth-power origin weight has positive coefficient a. -/
  a_pos : 0 < a
  /-- The additional inverse-square origin weight has nonnegative coefficient aPrime. -/
  aPrime_nonneg : 0 ≤ aPrime
  /-- The reflected endpoint weights have positive common coefficient b. -/
  b_pos : 0 < b
  /-- The Young parameter for the origin Hilbert difference is positive. -/
  τ₁_pos : 0 < τ₁
  /-- The Young parameter for the endpoint Hilbert difference is positive. -/
  τ₂_pos : 0 < τ₂
  /-- The Young parameter for the amplitude term is positive. -/
  τ₃_pos : 0 < τ₃
  /-- The Young parameter for the derivative term is positive. -/
  τ₄_pos : 0 < τ₄
  /-- The singular energy weight φ is almost everywhere strongly measurable on (0, L). -/
  φ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo 0 L))
  /-- The derivative-energy weight σ is almost everywhere strongly measurable on (0, L). -/
  σ_meas : AEStronglyMeasurable σ (volume.restrict (Ioo 0 L))
  /-- The spatial energy envelope k is almost everywhere strongly measurable on (0, L). -/
  k_meas : AEStronglyMeasurable k (volume.restrict (Ioo 0 L))
  /-- The origin partition factor is almost everywhere strongly measurable on (0, L). -/
  η₀_meas : AEStronglyMeasurable η₀ (volume.restrict (Ioo 0 L))
  /-- The endpoint partition factor is almost everywhere strongly measurable on (0, L). -/
  ηL_meas : AEStronglyMeasurable ηL (volume.restrict (Ioo 0 L))
  /-- The energy weight φ dominates a/x⁴ at every point of (0, L). -/
  origin_floor : ∀ x ∈ Ioo 0 L, a / x ^ 4 ≤ φ x
  /-- The energy weight φ dominates b/(x-L)² + b/(x+L)² on (0, L). -/
  endpoint_floor : ∀ x ∈ Ioo 0 L, b / (x - L) ^ 2 + b / (x + L) ^ 2 ≤ φ x
  /-- The derivative-energy weight σ is strictly positive on (0, L). -/
  σ_pos : ∀ x ∈ Ioo 0 L, 0 < σ x
  /-- The spatial energy envelope k is nonnegative on (0, L). -/
  k_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ k x
  /-- The origin partition factor is nonnegative on (0, L). -/
  η₀_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ η₀ x
  /-- The endpoint partition factor is nonnegative on (0, L). -/
  ηL_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ ηL x
  /-- The origin and endpoint partition factors sum to one pointwise on (0, L). -/
  partition : ∀ x ∈ Ioo 0 L, η₀ x + ηL x = 1
  /-- The four-parameter interaction coefficient, using the origin and reflected endpoint
  floors, the partitioned envelope and the amplitude/derivative moment coefficients, is
  uniformly at most bound on (0, L). -/
  coefficient_bound : ∀ x ∈ Ioo 0 L,
    timeInteractionCoefficient τ₁ τ₂ τ₃ τ₄
      (φ x) (a / x ^ 4 + aPrime / x ^ 2) (b / (x - L) ^ 2 + b / (x + L) ^ 2)
      (σ x) (η₀ x * k x) (ηL x * k x) (timeMomentAmplitudeCoefficient L φ η₀ ηL x)
      (timeMomentDerivativeCoefficient L a b φ η₀ ηL x) ≤ bound

namespace TimeMomentCertificate

variable {L : ℝ} {φ σ : ℝ → ℝ} (cert : TimeMomentCertificate L φ σ)

/-- The concrete Young remainder for the certified weights and partition. -/
def remainder (x : ℝ) : ℝ :=
  timeInteractionRemainder cert.τ₁ cert.τ₂ cert.τ₃ cert.τ₄
    (φ x) (cert.a / x ^ 4 + cert.aPrime / x ^ 2)
    (cert.b / (x - L) ^ 2 + cert.b / (x + L) ^ 2)
    (σ x) (cert.η₀ x * cert.k x) (cert.ηL x * cert.k x)
    (timeMomentAmplitudeCoefficient L φ cert.η₀ cert.ηL x)
    (timeMomentDerivativeCoefficient L cert.a cert.b φ cert.η₀ cert.ηL x)

/-- The concrete interaction coefficient before multiplication by the
perturbation energy bound. -/
def coefficient (x : ℝ) : ℝ :=
  timeInteractionCoefficient cert.τ₁ cert.τ₂ cert.τ₃ cert.τ₄
    (φ x) (cert.a / x ^ 4 + cert.aPrime / x ^ 2)
    (cert.b / (x - L) ^ 2 + cert.b / (x + L) ^ 2)
    (σ x) (cert.η₀ x * cert.k x) (cert.ηL x * cert.k x)
    (timeMomentAmplitudeCoefficient L φ cert.η₀ cert.ηL x)
    (timeMomentDerivativeCoefficient L cert.a cert.b φ cert.η₀ cert.ηL x)

include cert in
/-- The origin floor makes the energy weight strictly positive. -/
private theorem φ_pos {x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < φ x :=
  (div_pos cert.a_pos (pow_pos hx.1 4)).trans_le (cert.origin_floor x hx)

/-- The origin Hilbert weight is positive on the support interval. -/
private theorem origin_weight_pos {x : ℝ} (hx : x ∈ Ioo 0 L) :
    0 < cert.a / x ^ 4 + cert.aPrime / x ^ 2 :=
  add_pos_of_pos_of_nonneg (div_pos cert.a_pos (pow_pos hx.1 4))
    (div_nonneg cert.aPrime_nonneg (sq_nonneg _))

/-- The reflected endpoint Hilbert weight is positive on the support interval. -/
private theorem endpoint_weight_pos {x : ℝ} (hx : x ∈ Ioo 0 L) :
    0 < cert.b / (x - L) ^ 2 + cert.b / (x + L) ^ 2 :=
  add_pos_of_pos_of_nonneg
    (div_pos cert.b_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)))
    (div_nonneg cert.b_pos.le (sq_nonneg _))

/-- Measurable certificate data give the measurable Young remainder, including
the exact moment constants and both primitive square roots. -/
private theorem aestronglyMeasurable_remainder :
    AEStronglyMeasurable cert.remainder (volume.restrict (Ioo 0 L)) := by
  have hQ₂ : AEStronglyMeasurable
      (timeMomentAmplitudeCoefficient L φ cert.η₀ cert.ηL)
      (volume.restrict (Ioo 0 L)) :=
    (cert.η₀_meas.const_mul _).add (cert.ηL_meas.const_mul _)
  have hQ₃ : AEStronglyMeasurable
      (timeMomentDerivativeCoefficient L cert.a cert.b φ cert.η₀ cert.ηL)
      (volume.restrict (Ioo 0 L)) := by
    unfold timeMomentDerivativeCoefficient
    have hm := measurable_id.aestronglyMeasurable (μ := volume.restrict (Ioo 0 L))
    have hs₀ := Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hm.pow 3).div₀ (aestronglyMeasurable_const (b := 5 * cert.a)))
    have hsL := Real.continuous_sqrt.comp_aestronglyMeasurable
      (((aestronglyMeasurable_const (b := L)).sub hm).div₀
        (aestronglyMeasurable_const (b := 3 * cert.b)))
    exact (((hs₀.add aestronglyMeasurable_const).mul hm).mul cert.η₀_meas).add
      (((hsL.add aestronglyMeasurable_const).mul
        (aestronglyMeasurable_const.sub hm)).mul cert.ηL_meas)
  have hw₁ : Measurable (fun x : ℝ ↦ cert.a / x ^ 4 + cert.aPrime / x ^ 2) :=
    (measurable_const.div (measurable_id.pow_const 4)).add
      (measurable_const.div (measurable_id.pow_const 2))
  have hw₂ : Measurable
      (fun x : ℝ ↦ cert.b / (x - L) ^ 2 + cert.b / (x + L) ^ 2) :=
    (measurable_const.div ((measurable_id.sub_const L).pow_const 2)).add
      (measurable_const.div ((measurable_id.add_const L).pow_const 2))
  unfold remainder timeInteractionRemainder
  exact ((((((cert.η₀_meas.mul cert.k_meas).pow 2).mul cert.φ_meas).div₀
    (hw₁.aestronglyMeasurable.const_mul _)).add
      ((((cert.ηL_meas.mul cert.k_meas).pow 2).mul cert.φ_meas).div₀
        (hw₂.aestronglyMeasurable.const_mul _))).add
          ((hQ₂.pow 2).div₀ aestronglyMeasurable_const)).add
          (((hQ₃.pow 2).mul cert.φ_meas).div₀ (cert.σ_meas.const_mul _))

/-- Finite time energy and the fixed coefficient bound give the Young
remainder domain. -/
private theorem integrable_remainder {q : ℝ → ℝ}
    (henergy : IntegrableOn (fun x ↦ q x ^ 2 * φ x) (Ioo 0 L)) :
    IntegrableOn (fun x ↦ cert.remainder x * q x ^ 2 * φ x) (Ioo 0 L) := by
  apply integrable_mul_weighted_sq_of_bounded cert.aestronglyMeasurable_remainder
    (C := cert.bound) ?_ ?_ ?_ henergy
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact timeInteractionRemainder_nonneg cert.τ₁_pos cert.τ₂_pos cert.τ₃_pos cert.τ₄_pos
      (cert.φ_pos hx) (cert.origin_weight_pos hx) (cert.endpoint_weight_pos hx)
      (cert.σ_pos x hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (timeInteractionRemainder_le_coefficient cert.τ₁_pos cert.τ₂_pos cert.τ₃_pos
      cert.τ₄_pos (cert.φ_pos hx) (cert.origin_weight_pos hx)
      (cert.endpoint_weight_pos hx)).trans (cert.coefficient_bound x hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (cert.φ_pos hx).le

/-- Finite weighted time energy also gives the full coefficient domain. -/
private theorem integrable_coefficient {q : ℝ → ℝ}
    (henergy : IntegrableOn (fun x ↦ q x ^ 2 * φ x) (Ioo 0 L)) :
    IntegrableOn (fun x ↦ cert.coefficient x * q x ^ 2 * φ x) (Ioo 0 L) := by
  have hm := measurable_id.aestronglyMeasurable (μ := volume.restrict (Ioo 0 L))
  have hw₁ : AEStronglyMeasurable
      (fun x ↦ cert.a / x ^ 4 + cert.aPrime / x ^ 2) (volume.restrict (Ioo 0 L)) :=
    (aestronglyMeasurable_const.div₀ (hm.pow 4)).add
    (aestronglyMeasurable_const.div₀ (hm.pow 2))
  have hw₂ : AEStronglyMeasurable
      (fun x ↦ cert.b / (x - L) ^ 2 + cert.b / (x + L) ^ 2)
      (volume.restrict (Ioo 0 L)) := (aestronglyMeasurable_const.div₀
    ((hm.sub aestronglyMeasurable_const).pow 2)).add
      (aestronglyMeasurable_const.div₀ ((hm.add aestronglyMeasurable_const).pow 2))
  have hQ : AEStronglyMeasurable cert.coefficient (volume.restrict (Ioo 0 L)) :=
    (((((hw₁.const_mul cert.τ₁).div₀ cert.φ_meas).add
      ((hw₂.const_mul cert.τ₂).div₀ cert.φ_meas)).add aestronglyMeasurable_const).add
        aestronglyMeasurable_const).add cert.aestronglyMeasurable_remainder
  apply integrable_mul_weighted_sq_of_bounded hQ (C := cert.bound) ?_ ?_ ?_ henergy
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (timeInteractionRemainder_nonneg cert.τ₁_pos cert.τ₂_pos cert.τ₃_pos cert.τ₄_pos
      (cert.φ_pos hx) (cert.origin_weight_pos hx) (cert.endpoint_weight_pos hx)
      (cert.σ_pos x hx)).trans
        (timeInteractionRemainder_le_coefficient cert.τ₁_pos cert.τ₂_pos cert.τ₃_pos cert.τ₄_pos
          (cert.φ_pos hx) (cert.origin_weight_pos hx) (cert.endpoint_weight_pos hx))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact cert.coefficient_bound x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (cert.φ_pos hx).le

section Interaction

variable {q v vX ω ωX : ℝ → ℝ} {d E : ℝ}
variable (hpair : IsHilbertPair q vX) (hvX : Continuous vX)
variable (hq : ContDiff ℝ 1 q) (hodd : Function.Odd q)
variable (hsupport : ∀ y, L ≤ y → q y = 0)
variable (hv : ∀ y, HasDerivAt v (vX y) y) (hv0 : v 0 = 0)
variable (hnormalization : d * L + v L = 0) (hE : 0 < E)
variable (hωmeas : AEStronglyMeasurable ω (volume.restrict (Ioo 0 L)))
variable (hωXmeas : AEStronglyMeasurable ωX (volume.restrict (Ioo 0 L)))
variable (hωpoint : ∀ x ∈ Ioo 0 L, |ω x| ≤ cert.k x * E)
variable (henergy : IntegrableOn (fun x ↦ q x ^ 2 * φ x) (Ioo 0 L))
variable (hω : IntegrableOn (fun x ↦ ω x ^ 2 * φ x) (Ioo 0 L))
variable (hωX : IntegrableOn (fun x ↦ ωX x ^ 2 * σ x) (Ioo 0 L))

include cert hpair hvX hq hodd hsupport hv hv0 hnormalization hE
  hωmeas hωXmeas hωpoint henergy hω hωX

/-- The normalized Hilbert interaction is absolutely integrable for odd `C¹` input supported
in `[-L, L]` with the three finite weighted energies. -/
theorem integrable_interaction :
    IntegrableOn (fun x ↦ interactionCoefficient d d v vX ω ωX x * q x * φ x)
      (Ioo 0 L) := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  obtain ⟨Kq, hqLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hq one_ne_zero
  have hsecond := memLp_div_sq_of_odd_supported_weighted_energy cert.a_pos
    hq.continuous.aestronglyMeasurable hodd hsupport cert.origin_floor henergy
  have hpv := hpair.eq_hilbertPV_of_lipschitzWith_compactSupport hvX hqLip hc
  have hp₂ := isHilbertPair_div_sq hqLip hc hodd hsecond
  have hp₁ := isHilbertPair_div_sub hqLip hc hodd.map_zero
  simp only [sub_zero] at hp₁
  have hpL := isHilbertPair_div_sub hqLip hc (hsupport L le_rfl)
  have heven : Function.Even (fun x ↦ hilbertPV q x - hilbertPV q L) :=
    fun x ↦ by simp only [hilbertPV_even_of_odd hodd x]
  have hr := memLp_div_add_of_even heven hpL.memLp_right
  have hiH₁ : IntegrableOn (fun x ↦ (vX x - vX 0) ^ 2 *
      (cert.a / x ^ 4 + cert.aPrime / x ^ 2)) (Ioo 0 L) := by
    rw [hpv]
    exact integrable_sq_mul_origin_weight
      (hp₂.memLp_right.restrict _) (hp₁.memLp_right.restrict _) cert.a cert.aPrime
  have hiH₂ : IntegrableOn (fun x ↦ (vX x - vX L) ^ 2 *
      (cert.b / (x - L) ^ 2 + cert.b / (x + L) ^ 2)) (Ioo 0 L) := by
    rw [hpv]
    exact integrable_sq_mul_endpoint_weight
      (hpL.memLp_right.restrict _) (hr.restrict _) cert.b
  have hvmeas := (continuous_iff_continuousAt.mpr fun x ↦ (hv x).continuousAt)
    |>.aestronglyMeasurable (μ := volume.restrict (Ioo 0 L))
  have hN : AEStronglyMeasurable (fun x ↦
      interactionCoefficient d d v vX ω ωX x * q x * φ x)
      (volume.restrict (Ioo 0 L)) :=
    (((hvX.aestronglyMeasurable.add aestronglyMeasurable_const).mul hωmeas).sub
      (((measurable_id.aestronglyMeasurable.const_mul d).add hvmeas).mul hωXmeas)).mul
        hq.continuous.aestronglyMeasurable |>.mul cert.φ_meas
  apply integrable_interaction_of_young_domains cert.τ₁_pos cert.τ₂_pos cert.τ₃_pos
    cert.τ₄_pos hE (Real.sqrt_nonneg (∫ x in Ioo 0 L, q x ^ 2 * φ x))
    hN (hH₁ := hiH₁) (hH₂ := hiH₂) (hω := hω) (hωX := hωX)
    (hR := cert.integrable_remainder henergy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ⟨cert.φ_pos hx, cert.origin_weight_pos hx, cert.endpoint_weight_pos hx,
      cert.σ_pos x hx⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine ⟨mul_nonneg (cert.η₀_nonneg x hx) (cert.k_nonneg x hx),
      mul_nonneg (cert.ηL_nonneg x hx) (cert.k_nonneg x hx), ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cert.η₀_nonneg x hx))
        (mul_nonneg (Real.sqrt_nonneg _) (cert.ηL_nonneg x hx))
    · exact add_nonneg
        (mul_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          hx.1.le) (cert.η₀_nonneg x hx))
        (mul_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (sub_pos.mpr hx.2).le) (cert.ηL_nonneg x hx))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact abs_interactionCoefficient_le_of_weighted_moments hpair hvX hqLip hodd
      hsupport hsecond hv hv0 hnormalization hx cert.a_pos cert.b_pos cert.φ_meas
      cert.origin_floor cert.endpoint_floor henergy (hωpoint x hx)
      (cert.η₀_nonneg x hx) (cert.ηL_nonneg x hx) (cert.partition x hx)

/-- The moment estimate follows from regularity, finite energies, and the fixed
coefficient certificate; the quotient and interaction domains are derived. -/
theorem integral_interaction_le
    (hbackground : (∫ x in Ioo 0 L, ω x ^ 2 * φ x) ≤ E ^ 2)
    (hbackgroundX : (∫ x in Ioo 0 L, ωX x ^ 2 * σ x) ≤ E ^ 2) :
    (∫ x in Ioo 0 L, interactionCoefficient d d v vX ω ωX x * q x * φ x) ≤
      E * cert.bound * ∫ x in Ioo 0 L, q x ^ 2 * φ x := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  obtain ⟨Kq, hqLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hq one_ne_zero
  have hsecond := memLp_div_sq_of_odd_supported_weighted_energy cert.a_pos
    hq.continuous.aestronglyMeasurable hodd hsupport cert.origin_floor henergy
  have hN := cert.integrable_interaction hpair hvX hq hodd hsupport hv hv0
    hnormalization hE hωmeas hωXmeas hωpoint henergy hω hωX
  have hi := integral_interaction_le_coefficient_of_weighted_moments
    hpair hvX hqLip hodd hsupport hsecond hv hv0 hnormalization cert.a_pos
    cert.aPrime_nonneg cert.b_pos cert.τ₁_pos cert.τ₂_pos cert.τ₃_pos cert.τ₄_pos hE
    cert.φ_meas cert.origin_floor cert.endpoint_floor cert.σ_pos cert.k_nonneg
    hωpoint cert.η₀_nonneg cert.ηL_nonneg cert.partition henergy hbackground hbackgroundX
    hN hω hωX (cert.integrable_remainder henergy)
  have hbound : (∫ x in Ioo 0 L, cert.coefficient x * q x ^ 2 * φ x) ≤
      cert.bound * ∫ x in Ioo 0 L, q x ^ 2 * φ x := by
    rw [← integral_const_mul]
    apply integral_mono_ae (cert.integrable_coefficient henergy)
      (henergy.const_mul cert.bound)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [coefficient, mul_assoc] using mul_le_mul_of_nonneg_right
      (cert.coefficient_bound x hx) (mul_nonneg (sq_nonneg _) (cert.φ_pos hx).le)
  exact hi.trans ((mul_le_mul_of_nonneg_left hbound hE.le).trans_eq (mul_assoc _ _ _).symm)

end Interaction

end TimeMomentCertificate

end DeGregorio.LinearStability
end
end
