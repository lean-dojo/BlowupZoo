/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor
public import DeGregorio.LinearStability.Estimates.MomentCertificate

/-!
# Moment targets and parameterized interaction certificates

The canonical weights and partition stay fixed. Rational moment targets and
Young parameters determine a pointwise majorant with no remaining integrals.
A checked uniform bound for that majorant constructs a `TimeMomentCertificate`.
The canonical choices are `canonicalMomentParameters`, with the partition and the Young
parameters of supplementary Sections 12.2 and 12.3 of Chen, Hou and Huang.

The integral bounds and the uniform majorant inequality are hypotheses of
`timeMomentCertificateWith`. Evaluating the coefficient at finitely many points does not
discharge the uniform inequality.

`MomentParameters` holds the moment targets, the four Young parameters and the coefficient
budget. To use other constants, supply a new record with its sign conditions, check
`MomentBudgetCheck` for the two integral targets (the stored quadrature sums can be reused when
they still suffice), check `BoxCoefficientCheckWith` on every coefficient box of the table, and
apply `moment_integral_boundsWith`, `coefficientMajorantWith_le` and
`timeMomentCertificateWith`. The analytic identities and transfer proofs stay the same;
`timeMomentCertificate` uses the current choices. The proposals are one payload,
`MixedMoment/candidates.json`, with profile rows, coefficient boxes and their panel addresses,
transition rows and midpoint kernel rows, read by `Majorant.Data` and `Moments.Data`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12.1, equation (12.5), Section 12.2, the partition
  (12.9), and Section 12.3, the parameters `λ = 2`, `τ₁ = 12`, `τ₂ = 32`, `τ₃ = 3.3` and `τ₄ = 65`.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

/-- Rational moment targets, Young parameters, and coefficient budget.
The canonical spline, comparison floors, and partition are fixed independently. -/
structure MomentParameters where
  /-- Upper bound for the origin moment normalization. -/
  M0 : ℚ
  /-- Upper bound for the endpoint moment normalization. -/
  ML : ℚ
  /-- Young parameter for the origin Hilbert difference. -/
  τ₁ : ℚ
  /-- Young parameter for the endpoint Hilbert difference. -/
  τ₂ : ℚ
  /-- Young parameter for the amplitude term. -/
  τ₃ : ℚ
  /-- Young parameter for the derivative term. -/
  τ₄ : ℚ
  /-- Requested uniform upper bound on the interaction coefficient. -/
  budget : ℚ

/-- Signs needed for the square-root targets and the four Young estimates. -/
structure MomentParameters.Valid (parameters : MomentParameters) : Prop where
  /-- The rational bound on the origin moment normalization is nonnegative. -/
  M0_nonneg : 0 ≤ parameters.M0
  /-- The rational bound on the endpoint moment normalization is nonnegative. -/
  ML_nonneg : 0 ≤ parameters.ML
  /-- The rational Young parameter for the origin Hilbert difference is positive. -/
  τ₁_pos : 0 < parameters.τ₁
  /-- The rational Young parameter for the endpoint Hilbert difference is positive. -/
  τ₂_pos : 0 < parameters.τ₂
  /-- The rational Young parameter for the amplitude term is positive. -/
  τ₃_pos : 0 < parameters.τ₃
  /-- The rational Young parameter for the derivative term is positive. -/
  τ₄_pos : 0 < parameters.τ₄

/-- The canonical targets `M0 = 3.301` and `ML = 6.621`, the Young parameters `τ₁ = 12`,
`τ₂ = 32`, `τ₃ = 3.3` and `τ₄ = 65` of Chen, Hou and Huang, and the budget `160`. -/
def canonicalMomentParameters : MomentParameters where
  M0 := 3301 / 1000
  ML := 6621 / 1000
  τ₁ := 12
  τ₂ := 32
  τ₃ := 33 / 10
  τ₄ := 65
  budget := 160

/-- The canonical choices have the required signs. -/
theorem canonicalMomentParameters_valid : canonicalMomentParameters.Valid := by
  constructor <;> norm_num [canonicalMomentParameters]

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

open Profiles _root_.DeGregorio.LinearStability VelocityMoments

/-- The origin fraction `η₁ = φ₁ / (φ₁ + 2 φ₂)` of the partition (12.9), with `λ = 2`. -/
def originPartition (x : ℝ) : ℝ :=
  comparisonPhi x / (comparisonPhi x + 2 * endpointPhi x)

/-- The endpoint fraction `η₂ = 2 φ₂ / (φ₁ + 2 φ₂)` of the partition (12.9). -/
def endpointPartition (x : ℝ) : ℝ :=
  (2 * endpointPhi x) / (comparisonPhi x + 2 * endpointPhi x)

/-- Integral targets for proposed moment constants. -/
structure MomentIntegralBoundsWith (parameters : MomentParameters) : Prop where
  /-- Origin moment integral for the fixed exact canonical weight. -/
  origin : (∫ x in Ioo 0 10, (gc 10 x + g0 x) ^ 2 / weight x) ≤
    (parameters.M0 : ℝ) ^ 2
  /-- Endpoint moment integral for the fixed exact canonical weight. -/
  endpoint : (∫ x in Ioo 0 10, (gc 10 x + gL 10 x) ^ 2 / weight x) ≤
    (parameters.ML : ℝ) ^ 2

/-- The amplitude bound for the proposed moment constants. -/
def amplitudeMajorantWith (parameters : MomentParameters) (x : ℝ) : ℝ :=
  (parameters.M0 : ℝ) * originPartition x + (parameters.ML : ℝ) * endpointPartition x

/-- The derivative bound retains both primitive square roots. -/
def derivativeMajorantWith (parameters : MomentParameters) (x : ℝ) : ℝ :=
  (√(x ^ 3 / (5 * (23 / 20))) + (parameters.M0 : ℝ)) * x * originPartition x +
    (√((10 - x) / (3 * (17 / 2000))) + (parameters.ML : ℝ)) *
      (10 - x) * endpointPartition x

/-- The pointwise interaction bound with the proposed Young parameters. -/
def coefficientMajorantWith (parameters : MomentParameters) (x : ℝ) : ℝ :=
  timeInteractionCoefficient parameters.τ₁ parameters.τ₂ parameters.τ₃ parameters.τ₄
    (weight x) (comparisonPhi x) (endpointPhi x) (derivativeWeight x)
    (originPartition x * envelope x) (endpointPartition x * envelope x)
    (amplitudeMajorantWith parameters x) (derivativeMajorantWith parameters x)

/-- The canonical specialization of the two moment-integral targets. -/
abbrev MomentIntegralBounds : Prop := MomentIntegralBoundsWith canonicalMomentParameters

/-- Canonical specialization of the explicit interaction bound. -/
def coefficientMajorant (x : ℝ) : ℝ := coefficientMajorantWith canonicalMomentParameters x

private theorem comparisonPhi_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < comparisonPhi x := by
  have hx0 := hx.1
  unfold comparisonPhi
  positivity

private theorem endpointPhi_nonneg (x : ℝ) : 0 ≤ endpointPhi x := by
  unfold endpointPhi
  positivity

private theorem partition_denominator_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < comparisonPhi x + 2 * endpointPhi x :=
  add_pos_of_pos_of_nonneg (comparisonPhi_pos hx)
    (mul_nonneg (by norm_num) (endpointPhi_nonneg x))

/-- Both fractions are nonnegative on the support. -/
theorem originPartition_nonneg {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 ≤ originPartition x :=
  div_nonneg (comparisonPhi_pos hx).le (partition_denominator_pos hx).le

/-- The reflected fraction is nonnegative on the support. -/
theorem endpointPartition_nonneg {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 ≤ endpointPartition x :=
  div_nonneg (mul_nonneg (by norm_num) (endpointPhi_nonneg x))
    (partition_denominator_pos hx).le

/-- The two rational fractions form an exact partition of unity. -/
theorem partition_add {x : ℝ} (hx : x ∈ Ioo 0 10) :
    originPartition x + endpointPartition x = 1 := by
  unfold originPartition endpointPartition
  rw [← add_div, div_self (partition_denominator_pos hx).ne']

/-- The origin integral target bounds its normalization constant. -/
theorem MomentIntegralBoundsWith.origin_trace_le {parameters : MomentParameters}
    (h : MomentIntegralBoundsWith parameters) (hM : 0 ≤ parameters.M0) :
    originRateTraceConstant 10 weight ≤ (parameters.M0 : ℝ) :=
  (Real.sqrt_le_sqrt h.origin).trans_eq (Real.sqrt_sq (by exact_mod_cast hM))

/-- The endpoint integral target bounds its normalization constant. -/
theorem MomentIntegralBoundsWith.endpoint_trace_le {parameters : MomentParameters}
    (h : MomentIntegralBoundsWith parameters) (hM : 0 ≤ parameters.ML) :
    endpointRateTraceConstant 10 weight ≤ (parameters.ML : ℝ) :=
  (Real.sqrt_le_sqrt h.endpoint).trans_eq (Real.sqrt_sq (by exact_mod_cast hM))

/-- The first integral bound controls the origin normalization constant. -/
theorem MomentIntegralBounds.origin_trace_le (h : MomentIntegralBounds) :
    originRateTraceConstant 10 weight ≤ (canonicalMomentParameters.M0 : ℝ) :=
  MomentIntegralBoundsWith.origin_trace_le h canonicalMomentParameters_valid.M0_nonneg

/-- The second integral bound controls the endpoint normalization constant. -/
theorem MomentIntegralBounds.endpoint_trace_le (h : MomentIntegralBounds) :
    endpointRateTraceConstant 10 weight ≤ (canonicalMomentParameters.ML : ℝ) :=
  MomentIntegralBoundsWith.endpoint_trace_le h canonicalMomentParameters_valid.ML_nonneg

/-- Moment targets control the interaction coefficient for any admissible parameters. -/
theorem coefficient_le_majorant_with {parameters : MomentParameters}
    (hp : parameters.Valid) (hQ : MomentIntegralBoundsWith parameters)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    timeInteractionCoefficient parameters.τ₁ parameters.τ₂ parameters.τ₃ parameters.τ₄
      (weight x) (comparisonPhi x) (endpointPhi x) (derivativeWeight x)
      (originPartition x * envelope x) (endpointPartition x * envelope x)
      (timeMomentAmplitudeCoefficient 10 weight originPartition endpointPartition x)
      (timeMomentDerivativeCoefficient 10 (23 / 20) (17 / 2000)
        weight originPartition endpointPartition x) ≤ coefficientMajorantWith parameters x := by
  have hη₀ := originPartition_nonneg hx
  have hηL := endpointPartition_nonneg hx
  have hx0 := hx.1.le
  have hxL : 0 ≤ 10 - x := sub_nonneg.mpr hx.2.le
  have hA : timeMomentAmplitudeCoefficient 10 weight originPartition endpointPartition x ≤
      amplitudeMajorantWith parameters x :=
    add_le_add (mul_le_mul_of_nonneg_right (hQ.origin_trace_le hp.M0_nonneg) hη₀)
      (mul_le_mul_of_nonneg_right (hQ.endpoint_trace_le hp.ML_nonneg) hηL)
  have hD : timeMomentDerivativeCoefficient 10 (23 / 20) (17 / 2000)
      weight originPartition endpointPartition x ≤ derivativeMajorantWith parameters x := by
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (hQ.origin_trace_le hp.M0_nonneg)) hx.1.le) hη₀)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (hQ.endpoint_trace_le hp.ML_nonneg)) hxL) hηL)
  have hA0 : 0 ≤ timeMomentAmplitudeCoefficient 10 weight originPartition endpointPartition x :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hη₀)
      (mul_nonneg (Real.sqrt_nonneg _) hηL)
  have hD0 : 0 ≤ timeMomentDerivativeCoefficient 10 (23 / 20) (17 / 2000)
      weight originPartition endpointPartition x := by
    unfold timeMomentDerivativeCoefficient originRateTraceConstant endpointRateTraceConstant
    positivity
  unfold coefficientMajorantWith
  exact timeInteractionCoefficient_mono (by exact_mod_cast hp.τ₃_pos.le)
    (by exact_mod_cast hp.τ₄_pos.le) (weight_pos hx).le (derivativeWeight_pos hx).le
    hA0 hD0 hA hD

/-- The origin comparison includes the singular floor required by moment domains. -/
theorem origin_floor_of_comparison {x : ℝ}
    (hφ : comparisonPhi x ≤ weight x) : (23 / 20) / x ^ 4 ≤ weight x := by
  have hextra : 0 ≤ (23 / 20 : ℝ) * (1 / (50 * x ^ 2)) := by positivity
  have he : comparisonPhi x = (23 / 20) / x ^ 4 + (23 / 20) * (1 / (50 * x ^ 2)) := by
    unfold comparisonPhi
    ring
  rw [he] at hφ
  linarith

/-- The certified origin and endpoint floors make the origin integrand integrable,
independently of whether the proposed numerical bound holds. -/
theorem integrable_origin_density :
    IntegrableOn (fun x ↦ (gc 10 x + g0 x) ^ 2 / weight x) (Ioo 0 10) :=
  integrable_originRateTrace_density (a := 23 / 20) (b := 17 / 2000)
    (by norm_num) (by norm_num) (by norm_num) measurable_weight.aestronglyMeasurable
    (fun _ hx ↦ origin_floor_of_comparison (OriginFloor.comparisonPhi_le_weight hx))
    (fun x hx ↦ (le_add_of_nonneg_right
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 2000) (sq_nonneg (x + 10)))).trans
        (EndpointFloor.endpointPhi_le_weight hx))

/-- The endpoint quadrature also has its integrability domain from the fixed floor. -/
theorem integrable_endpoint_density :
    IntegrableOn (fun x ↦ (gc 10 x + gL 10 x) ^ 2 / weight x) (Ioo 0 10) :=
  integrable_endpointRateTrace_density (b := 17 / 2000)
    (by norm_num) (by norm_num) measurable_weight.aestronglyMeasurable
    (fun x hx ↦ (le_add_of_nonneg_right
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 2000) (sq_nonneg (x + 10)))).trans
        (EndpointFloor.endpointPhi_le_weight hx))

/-- Assemble a certificate from checked moment targets and a uniform coefficient bound. -/
def timeMomentCertificateWith (parameters : MomentParameters) (hp : parameters.Valid)
    (hQ : MomentIntegralBoundsWith parameters)
    (hC : ∀ x ∈ Ioo 0 10, coefficientMajorantWith parameters x ≤ (parameters.budget : ℝ)) :
    TimeMomentCertificate 10 weight derivativeWeight where
  a := 23 / 20
  aPrime := 23 / 1000
  b := 17 / 2000
  τ₁ := parameters.τ₁
  τ₂ := parameters.τ₂
  τ₃ := parameters.τ₃
  τ₄ := parameters.τ₄
  bound := parameters.budget
  k := envelope
  η₀ := originPartition
  ηL := endpointPartition
  a_pos := by norm_num
  aPrime_nonneg := by norm_num
  b_pos := by norm_num
  τ₁_pos := by exact_mod_cast hp.τ₁_pos
  τ₂_pos := by exact_mod_cast hp.τ₂_pos
  τ₃_pos := by exact_mod_cast hp.τ₃_pos
  τ₄_pos := by exact_mod_cast hp.τ₄_pos
  φ_meas := measurable_weight.aestronglyMeasurable
  σ_meas := by
    unfold derivativeWeight
    exact (measurable_derivativeEnergyWeight
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
      |>.aestronglyMeasurable).const_mul _
  k_meas := measurable_envelope.aestronglyMeasurable
  η₀_meas := by
    have hm : Measurable originPartition := by
      unfold originPartition comparisonPhi endpointPhi
      fun_prop
    exact hm.aestronglyMeasurable
  ηL_meas := by
    have hm : Measurable endpointPartition := by
      unfold endpointPartition comparisonPhi endpointPhi
      fun_prop
    exact hm.aestronglyMeasurable
  origin_floor := fun _ hx ↦
    origin_floor_of_comparison (OriginFloor.comparisonPhi_le_weight hx)
  endpoint_floor := fun _ hx ↦ EndpointFloor.endpointPhi_le_weight hx
  σ_pos := fun _ hx ↦ derivativeWeight_pos hx
  k_nonneg := fun _ _ ↦ Real.sqrt_nonneg _
  η₀_nonneg := fun _ hx ↦ originPartition_nonneg hx
  ηL_nonneg := fun _ hx ↦ endpointPartition_nonneg hx
  partition := fun _ hx ↦ partition_add hx
  coefficient_bound := by
    intro x hx
    have he : (23 / 20 : ℝ) / x ^ 4 + (23 / 1000) / x ^ 2 = comparisonPhi x := by
      unfold comparisonPhi
      cas
    rw [he]
    exact (coefficient_le_majorant_with hp hQ hx).trans (hC x hx)

/-- Canonical specialization of the checked moment certificate. -/
def timeMomentCertificate
    (hQ : MomentIntegralBounds)
    (hC : ∀ x ∈ Ioo 0 10,
      coefficientMajorant x ≤ (canonicalMomentParameters.budget : ℝ)) :
    TimeMomentCertificate 10 weight derivativeWeight :=
  timeMomentCertificateWith canonicalMomentParameters canonicalMomentParameters_valid
    hQ (by
      intro x hx
      simpa only [coefficientMajorant] using hC x hx)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment
