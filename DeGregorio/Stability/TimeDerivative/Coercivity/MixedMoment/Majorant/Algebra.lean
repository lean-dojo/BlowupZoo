/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Certificate
public import DeGregorio.Profiles.EnergyWeights.Comparison

/-!
# Exact rational form of the mixed-moment coefficient

Dividing out the profile's simple endpoint zeros puts the mixed coefficient in
a normalized form with positive polynomial denominators on the closed support,
so interval certificates can retain the derivative weight at both endpoints.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open Profiles _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes

/-- The profile with both endpoint zeros removed. -/
def normalizedProfile (x : ℝ) : ℝ := -f₀ x / (x * (10 - x))

/-- The denominator of the canonical weight with its endpoint zeros removed. -/
def normalizedDenominator (x : ℝ) : ℝ :=
  -profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀) x / (x * (10 - x))

/-- The normalized profile is positive on the open support. -/
theorem normalizedProfile_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < normalizedProfile x :=
  div_pos (neg_pos.mpr (interpolatedProfile_exactSlopes_neg hx))
    (mul_pos hx.1 (sub_pos.mpr hx.2))

/-- The normalized denominator is positive on the open support. -/
theorem normalizedDenominator_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < normalizedDenominator x :=
  div_pos (neg_pos.mpr (profileCombination_exactSlopes_neg hx))
    (mul_pos hx.1 (sub_pos.mpr hx.2))

/-- Polynomial numerator of the singular kernel, scaled to integer coefficients. -/
def kernelPolynomial (x : ℝ) : ℝ := 3 * x ^ 4 - 500 * x ^ 2 + 100000

/-- The origin comparison numerator. -/
def originPolynomial (x : ℝ) : ℝ := 23 * (x ^ 2 + 50)

/-- The reflected comparison numerator. -/
def endpointPolynomial (x : ℝ) : ℝ := 17 * (x ^ 2 + 100)

/-- The origin numerator in the partition after clearing endpoint poles. -/
def originNumerator (x : ℝ) : ℝ :=
  originPolynomial x * (10 - x) ^ 2 * (10 + x) ^ 2

/-- The reflected numerator in the partition after clearing endpoint poles. -/
def endpointNumerator (x : ℝ) : ℝ := endpointPolynomial x * x ^ 4

/-- Common positive denominator of the partition. -/
def partitionPolynomial (x : ℝ) : ℝ := originNumerator x + 2 * endpointNumerator x

/-- Common positive denominator of the squared mixed envelope. -/
def envelopePolynomial (x : ℝ) : ℝ :=
  250000 * (10 - x) * (x ^ 2 + 80) +
    448 * x ^ 3 * (500 + 11 * (10 - x) ^ 2)

/-- Derivative numerator for the proposed moment bounds and primitive roots. -/
def derivativeNumeratorWith (parameters : MomentParameters) (x r₀ rL : ℝ) : ℝ :=
  (r₀ + (parameters.M0 : ℝ)) * originPolynomial x * (10 - x) * (10 + x) ^ 2 +
    2 * (rL + (parameters.ML : ℝ)) * endpointPolynomial x * x ^ 3

/-- The normalized interaction coefficient with unspecialized Young parameters. -/
def normalizedCoefficientWith (parameters : MomentParameters) (x p s r₀ rL : ℝ) : ℝ :=
  (parameters.τ₃ : ℝ) + (parameters.τ₄ : ℝ) +
    ((parameters.τ₁ : ℝ) * originNumerator x + (parameters.τ₂ : ℝ) * endpointNumerator x) * s /
      ((10 + x) * kernelPolynomial x) +
    ((parameters.M0 : ℝ) * originNumerator x +
      2 * (parameters.ML : ℝ) * endpointNumerator x) ^ 2 /
      (4 * (parameters.τ₃ : ℝ) * partitionPolynomial x ^ 2) +
    112000000 * x ^ 3 * (10 - x) * (10 + x) * kernelPolynomial x *
      ((parameters.τ₂ : ℝ) * originNumerator x +
        4 * (parameters.τ₁ : ℝ) * endpointNumerator x) /
      (4 * (parameters.τ₁ : ℝ) * (parameters.τ₂ : ℝ) * envelopePolynomial x * s *
        partitionPolynomial x ^ 2) +
    5 * kernelPolynomial x * p * derivativeNumeratorWith parameters x r₀ rL ^ 2 /
      (4 * (parameters.τ₄ : ℝ) * (10 + x) ^ 2 * s * partitionPolynomial x ^ 2)

/-- The kernel numerator stays strictly positive on the whole real line. -/
theorem kernelPolynomial_pos (x : ℝ) : 0 < kernelPolynomial x := by
  have h := Comparison.kernelNumerator_lowerBound x
  unfold Comparison.kernelNumerator kernelPolynomial at *
  linarith

/-- Exact expression for the derivative weight through the normalized profile. -/
private theorem derivativeWeight_eq_normalized {x : ℝ} (hx : x ∈ Ioo 0 10) :
    derivativeWeight x = (10 + x) / (5000 * x ^ 2 * normalizedProfile x) := by
  rw [derivativeWeight_eq]
  unfold derivativeEnergyWeight normalizedProfile
  have hne : x ≠ 0 ∧ 10 - x ≠ 0 ∧ f₀ x ≠ 0 :=
    ⟨hx.1.ne', (sub_pos.mpr hx.2).ne', (interpolatedProfile_exactSlopes_neg hx).ne⟩
  cas using hne

/-- Exact expression for the vorticity weight through the normalized denominator. -/
theorem weight_eq_normalized {x : ℝ} (hx : x ∈ Ioo 0 10) :
    weight x = kernelPolynomial x /
      (1000 * x ^ 4 * (10 - x) ^ 2 * (10 + x) * normalizedDenominator x) := by
  have hright : 0 < 10 + x := by linarith [hx.1]
  have hprod : 100 - x ^ 2 = (10 - x) * (10 + x) := by cas
  have hne : x ≠ 0 ∧ 10 - x ≠ 0 ∧ 10 + x ≠ 0 ∧
      profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀) x ≠ 0 :=
    ⟨hx.1.ne', (sub_pos.mpr hx.2).ne', hright.ne',
      (profileCombination_exactSlopes_neg hx).ne⟩
  unfold weight energyWeight
  rw [Comparison.singularKernel_eq hx.1.ne'
    (by rw [hprod]; exact mul_ne_zero (sub_pos.mpr hx.2).ne' hright.ne')]
  unfold Comparison.kernelNumerator kernelPolynomial normalizedDenominator
  rw [hprod]
  cas using hne

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

end
end

/-! ## Positive denominators and exact coefficient identity -/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open Profiles Set _root_.DeGregorio.LinearStability

/-- The common partition denominator is positive on the open support. -/
private theorem partitionPolynomial_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < partitionPolynomial x := by
  unfold partitionPolynomial originNumerator endpointNumerator
    originPolynomial endpointPolynomial
  have hleft := hx.1
  have hright := sub_pos.mpr hx.2
  have hsum : 0 < 10 + x := by linarith only [hleft]
  positivity

/-- The common envelope denominator is positive on the open support. -/
theorem envelopePolynomial_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < envelopePolynomial x := by
  unfold envelopePolynomial
  have hleft := hx.1
  have hright := sub_pos.mpr hx.2
  positivity

/-- A common denominator for the two comparison weights. -/
def comparisonDenominator (x : ℝ) : ℝ :=
  1000 * x ^ 4 * (10 - x) ^ 2 * (10 + x) ^ 2

/-- The common comparison denominator is positive inside the support. -/
private theorem comparisonDenominator_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < comparisonDenominator x := by
  unfold comparisonDenominator
  have hleft := hx.1
  have hright := sub_pos.mpr hx.2
  have hsum : 0 < 10 + x := by linarith only [hleft]
  positivity

/-- Both comparison weights have polynomial numerators over the same denominator. -/
private theorem comparison_weights_eq {x : ℝ} (hx : x ∈ Ioo 0 10) :
    comparisonPhi x = originNumerator x / comparisonDenominator x ∧
      endpointPhi x = endpointNumerator x / comparisonDenominator x := by
  have hsum : 0 < 10 + x := by linarith only [hx.1]
  have hne : x ≠ 0 ∧ 10 - x ≠ 0 ∧ 10 + x ≠ 0 ∧ x - 10 ≠ 0 ∧ x + 10 ≠ 0 :=
    ⟨hx.1.ne', (sub_pos.mpr hx.2).ne', hsum.ne', sub_ne_zero.mpr hx.2.ne,
      by linarith only [hsum]⟩
  unfold comparisonPhi endpointPhi originNumerator endpointNumerator
    comparisonDenominator originPolynomial endpointPolynomial
  constructor <;>
    field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2] <;> ring

/-- The canonical weight in the common comparison denominator. -/
private theorem weight_eq_common_denominator {x : ℝ} (hx : x ∈ Ioo 0 10) :
    weight x = kernelPolynomial x * (10 + x) /
      (comparisonDenominator x * normalizedDenominator x) := by
  rw [weight_eq_normalized hx]
  have hsum : 0 < 10 + x := by linarith only [hx.1]
  have hs := (normalizedDenominator_pos hx).ne'
  have hx0 := hx.1.ne'
  have hx10 := (sub_pos.mpr hx.2).ne'
  generalize kernelPolynomial x = n
  generalize normalizedDenominator x = s at *
  unfold comparisonDenominator
  field_simp [hsum.ne', hs, hx0, hx10]

/-- The partition is exactly the ratio of its polynomial numerators. -/
private theorem partitions_eq {x : ℝ} (hx : x ∈ Ioo 0 10) :
    originPartition x = originNumerator x / partitionPolynomial x ∧
      endpointPartition x = 2 * endpointNumerator x / partitionPolynomial x := by
  have hU := (comparisonDenominator_pos hx).ne'
  have hT := (partitionPolynomial_pos hx).ne'
  unfold originPartition endpointPartition
  rw [(comparison_weights_eq hx).1, (comparison_weights_eq hx).2]
  unfold partitionPolynomial at *
  generalize originNumerator x = a at *
  generalize endpointNumerator x = b at *
  generalize comparisonDenominator x = u at *
  constructor <;> field_simp [hU, hT]

/-- The squared envelope has a polynomial denominator without endpoint poles. -/
theorem envelope_sq_eq {x : ℝ} (hx : x ∈ Ioo 0 10) :
    envelope x ^ 2 = 112000000 * x ^ 3 * (10 - x) / envelopePolynomial x := by
  unfold envelope
  rw [Real.sq_sqrt (le_of_lt (one_div_pos.mpr (multiplier_sum_pos hx)))]
  have hne : x ≠ 0 ∧ 10 - x ≠ 0 :=
    ⟨hx.1.ne', (sub_pos.mpr hx.2).ne'⟩
  have he : interiorXi x / (28 / 5) + endpointXi x / 500 =
      envelopePolynomial x / (112000000 * x ^ 3 * (10 - x)) := by
    unfold interiorXi endpointXi envelopePolynomial
    field_simp [hne.1, hne.2]
    ring
  rw [he, one_div_div]

/-- The proposed amplitude bounds use the common partition denominator. -/
private theorem amplitudeMajorantWith_eq (parameters : MomentParameters) {x : ℝ}
    (hx : x ∈ Ioo 0 10) :
    amplitudeMajorantWith parameters x =
      ((parameters.M0 : ℝ) * originNumerator x +
        2 * (parameters.ML : ℝ) * endpointNumerator x) / partitionPolynomial x := by
  unfold amplitudeMajorantWith
  rw [(partitions_eq hx).1, (partitions_eq hx).2]
  ring

/-- The proposed derivative bound retains one factor of each endpoint distance. -/
private theorem derivativeMajorantWith_eq (parameters : MomentParameters) {x : ℝ}
    (hx : x ∈ Ioo 0 10) :
    derivativeMajorantWith parameters x =
      x * (10 - x) * derivativeNumeratorWith parameters x (√(x ^ 3 / (23 / 4)))
        (√((10 - x) / (51 / 2000))) / partitionPolynomial x := by
  unfold derivativeMajorantWith
  rw [(partitions_eq hx).1, (partitions_eq hx).2]
  unfold derivativeNumeratorWith originNumerator endpointNumerator
  norm_num
  ring

/-- The normalized formula equals the analytic coefficient for admissible parameters. -/
theorem coefficientMajorantWith_eq_normalized (parameters : MomentParameters)
    (hp : parameters.Valid) {x : ℝ} (hx : x ∈ Ioo 0 10) :
    coefficientMajorantWith parameters x =
      normalizedCoefficientWith parameters x (normalizedProfile x) (normalizedDenominator x)
        (√(x ^ 3 / (23 / 4))) (√((10 - x) / (51 / 2000))) := by
  have ha : 0 < originNumerator x := by
    unfold originNumerator originPolynomial
    have hr := sub_pos.mpr hx.2
    have hy : 0 < 10 + x := by linarith only [hx.1]
    positivity
  have hb : 0 < endpointNumerator x := by
    unfold endpointNumerator endpointPolynomial
    have hx0 := hx.1
    positivity
  have hne := And.intro ha.ne' (And.intro hb.ne'
    (And.intro (kernelPolynomial_pos x).ne'
      (And.intro (normalizedDenominator_pos hx).ne'
        (And.intro (normalizedProfile_pos hx).ne'
          (And.intro (partitionPolynomial_pos hx).ne'
            (envelopePolynomial_pos hx).ne')))))
  unfold coefficientMajorantWith timeInteractionCoefficient timeInteractionRemainder
  rw [weight_eq_common_denominator hx, (comparison_weights_eq hx).1,
    (comparison_weights_eq hx).2, derivativeWeight_eq_normalized hx,
    (partitions_eq hx).1, (partitions_eq hx).2,
    amplitudeMajorantWith_eq parameters hx, derivativeMajorantWith_eq parameters hx]
  simp only [mul_pow, envelope_sq_eq hx]
  unfold normalizedCoefficientWith comparisonDenominator
  generalize originNumerator x = a at *
  generalize endpointNumerator x = b at *
  generalize kernelPolynomial x = n at *
  generalize normalizedDenominator x = s at *
  generalize normalizedProfile x = p at *
  generalize partitionPolynomial x = t at *
  generalize envelopePolynomial x = h at *
  generalize derivativeNumeratorWith parameters x (√(x ^ 3 / (23 / 4)))
    (√((10 - x) / (51 / 2000))) = q
  have hxne := hx.1.ne'
  have hrne := (sub_pos.mpr hx.2).ne'
  have hyne : 10 + x ≠ 0 := by linarith only [hx.1]
  have hτ₁ : (parameters.τ₁ : ℝ) ≠ 0 := by exact_mod_cast hp.τ₁_pos.ne'
  have hτ₂ : (parameters.τ₂ : ℝ) ≠ 0 := by exact_mod_cast hp.τ₂_pos.ne'
  have hτ₃ : (parameters.τ₃ : ℝ) ≠ 0 := by exact_mod_cast hp.τ₃_pos.ne'
  have hτ₄ : (parameters.τ₄ : ℝ) ≠ 0 := by exact_mod_cast hp.τ₄_pos.ne'
  cas using And.intro hne (And.intro hxne (And.intro hrne
    (And.intro hyne (And.intro hτ₁ (And.intro hτ₂ (And.intro hτ₃ hτ₄))))))

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

end
end
