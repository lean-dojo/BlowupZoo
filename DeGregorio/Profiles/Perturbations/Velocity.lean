/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.CompactDerivative
public import PDE.Analysis.Fourier.HilbertTransform.QuotientBounds.Even
public import PDE.Analysis.Fourier.HilbertTransform.RealPair.Sobolev.ClassicalDerivative
public import DeGregorio.Profiles.Perturbations.Domains
public import DeGregorio.Stability.TimeDerivative.Coercivity.CanonicalSpatial
public import DeGregorio.Certificates.PsiFloor.Conclusion
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Weights
public import Core.Integration.EndpointFlux
public import PDE.Spaces.Sobolev.Inequalities.EndpointFlux
public import PDE.Spaces.Sobolev.Inequalities.WeightedEndpoint
public import DeGregorio.LinearStability.Estimates.SpatialVelocity
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Certificate

/-!
# Weighted velocity estimates for perturbations

We bound the velocity `u` of a perturbation `q = g - f₀` of the reference profile by the
perturbation energy `E²`. Hilbert-transform control of the derivative quotients gives weighted
curvature and velocity energies. Weighted Hardy and increment estimates then control the velocity
differences, the velocity remainders and the normalization traces. These are the estimates of
Chen, Hou and Huang for `u_x`, `u` and the normalization rate, with their constants
`α₁ = 5.6` and `α₂ = 500`.

## Main results

* `interiorXi_mul_velocity_difference_sq_le` and `endpointXi_mul_velocity_difference_sq_le`:
  `ξ₁ (u_x - u_x(0))² ≤ 5.6 E²` and `ξ₂ (u_x - u_x(10))² ≤ 500 E²` on `(0, 10)`.
* `abs_velocity_origin_remainder_le` and `abs_velocity_endpoint_remainder_le`: the bounds for
  `u - u_x(0) x` and `u - u(10) - u_x(10) (x - 10)`, with the factors `2/5` and `2/3`.
* `normalization_trace_bounds`: `|c + u_x(0)| ≤ γ₁ E` and `|c + u_x(10)| ≤ γ₂ E` for the rate
  `c = -u(10)/10`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.1: estimate (10.2), Lemmas 10.2 and 10.4 and
  estimates (10.9) and (10.10).
-/

/-!
## Weighted Hilbert curvature of canonical perturbations

Finite paper energy forces the perturbation's origin slope to vanish. Its
derivative divided by the coordinate therefore belongs to every Lᵖ space.
The Hilbert quotient identity transfers the L² statement to the velocity curvature.

The reference has one-sided slopes at the support endpoints. These jumps are
compatible with the weak Hilbert derivative and do not require an additional
curvature-domain assumption.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal ENNReal

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Stability Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q

/-- Finite paper energy removes the origin singularity of the derivative
quotient. Compactness and the Lipschitz bound control it away from the origin. -/
theorem memLp_deriv_sub_canonical_div_id
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (p : ℝ≥0∞) :
    MemLp (fun x ↦ deriv q x / x) p volume := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hq1 := (contDiffAt_two_sub_canonical_origin hg).derivWithin
    (m := 1) (by norm_num)
  exact Calculus.memLp_div_id_of_bounded_compactSupport hc.deriv
    (measurable_deriv q) (fun x ↦ norm_deriv_le_of_lipschitz hK (x₀ := x))
    (hq1.differentiableAt one_ne_zero).hasDerivAt
    (deriv_sub_canonical_zero_of_weighted_energy hg henergy) p

/-- The velocity curvature and vorticity derivative remain a Hilbert
pair after division by the coordinate. This proves their L² domains globally. -/
theorem isHilbertPair_derivative_quotients_sub_canonical
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IsHilbertPair (fun x ↦ deriv q x / x) (fun x ↦ deriv (deriv u) x / x) := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hright : ∀ y, 10 ≤ y → q y = 0 := sub_interpolatedProfile_eq_zero hgs exactSlopes
  have hs : ∀ x, 10 ≤ |x| → q x = 0 := by
    intro x hx
    rcases le_total 0 x with hp | hn
    · exact hright x (by simpa only [abs_of_nonneg hp] using hx)
    · have h := hright (-x) (by simpa only [abs_of_nonpos hn] using hx)
      rw [hodd x] at h
      exact neg_eq_zero.mp h
  apply (isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK hc).div_id_of_even
  · exact memLp_one_iff_integrable.mp
      (Calculus.memLp_deriv_of_lipschitzWith_compactSupport hK hc 1)
  · exact Calculus.ae_differentiableAt_deriv_of_contDiffOn_support (by norm_num)
      (contDiffOn_two_sub_interpolatedProfile hg) hs
  · exact even_deriv_of_odd hodd
  · exact memLp_one_iff_integrable.mp (memLp_deriv_sub_canonical_div_id hg hgc henergy 1)
  · exact memLp_deriv_sub_canonical_div_id hg hgc henergy 2

end DeGregorio.Profiles
end
end

/-!
## Curvature bounds from the canonical perturbation energy

The derivative Hilbert pair gives an L² comparison both before and after
division by the coordinate. Combining these comparisons gives the paper's
singular weight `ψ₁`: the `ψ₁`-weighted velocity curvature is at most the
`ψ₁`-weighted vorticity derivative.

The compact reference may have slope jumps at its endpoints. All Hilbert
comparisons use its weak derivative, identified almost everywhere with the
classical derivative in these integrals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Stability Stability.TimeDerivative.Coercivity
open Certificates

local notation "f₀" => interpolatedProfile exactSlopes

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q

private theorem comparisonPsi_eq_inv_square_add :
    comparisonPsi = fun x ↦ (97 / 100 : ℝ) / x ^ 2 + 97 / 10000 := by
  funext x
  unfold comparisonPsi
  cas

/-- The vorticity derivative has finite square integral against `ψ₁`. The
ordinary and inverse-coordinate Hilbert pairs supply its two summands. -/
theorem integrable_derivative_comparisonPsi
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ deriv q x ^ 2 * comparisonPsi x) (Ioo 0 10) := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hp := isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK (hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes))
  have hpq := isHilbertPair_derivative_quotients_sub_canonical hg hgodd hgs henergy
  rw [comparisonPsi_eq_inv_square_add]
  exact integrable_sq_mul_inv_square_add (hpq.memLp_left.restrict _)
    (hp.memLp_left.restrict _) _ _

/-- The velocity curvature has finite square integral with the singular
comparison weight, including when the reference has endpoint slope jumps. -/
theorem integrable_velocity_curvature_comparisonPsi
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ deriv (deriv u) x ^ 2 * comparisonPsi x) (Ioo 0 10) := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hp := isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK hc
  have hpq := isHilbertPair_derivative_quotients_sub_canonical hg hgodd hgs henergy
  rw [comparisonPsi_eq_inv_square_add]
  exact integrable_sq_mul_inv_square_add (hpq.memLp_right.restrict _)
    (hp.memLp_right.restrict _) _ _

/-- The `ψ₁`-weighted velocity curvature is bounded by the same weighted
vorticity derivative. Reflection accounts for both halves of the support. -/
theorem integral_velocity_curvature_comparisonPsi_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    (∫ x in Ioo 0 10, deriv (deriv u) x ^ 2 * comparisonPsi x) ≤
      ∫ x in Ioo 0 10, deriv q x ^ 2 * comparisonPsi x := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hs : ∀ x, 10 ≤ x → q x = 0 := sub_interpolatedProfile_eq_zero hgs exactSlopes
  have hp := isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK hc
  have hpq := isHilbertPair_derivative_quotients_sub_canonical hg hgodd hgs henergy
  rw [comparisonPsi_eq_inv_square_add]
  apply hp.integral_sq_inv_square_weight_le hpq
  · intro x
    dsimp only
    rw [even_deriv_of_odd hodd x]
  · intro x
    dsimp only
    rw [odd_deriv_of_even (even_deriv_hilbertPVVelocity_of_odd hK hc hodd) x, neg_sq]
  · exact fun x hx ↦ Calculus.deriv_eq_zero_of_zero_on_Ici hs hx
  · norm_num
  · norm_num

end DeGregorio.Profiles
end
end


/-!
## Comparison energies for the velocity derivative

The Hilbert quotient identities control the velocity derivative after subtracting
its value at either endpoint. Their rational weights are below the certified
vorticity weight. The curvature comparison supplies the derivative part, so each
mixed comparison energy is bounded by the perturbation energy.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Stability Stability.TimeDerivative.Coercivity
open MixedMoment Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q

private theorem origin_comparison_data
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ (deriv u x - deriv u 0) ^ 2 * comparisonPhi x) (Ioo 0 10) ∧
      (∫ x in Ioo 0 10, (deriv u x - deriv u 0) ^ 2 * comparisonPhi x) ≤
        ∫ x in Ioo 0 10, q x ^ 2 * weight x := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hsecond := Calculus.memLp_div_sq_of_contDiffAt hK.continuous hc
    (contDiffAt_two_sub_canonical_origin hg) hodd.map_zero
    (deriv_sub_canonical_zero_of_weighted_energy hg henergy) 2
  have hp2 := isHilbertPair_div_sq hK hc hodd hsecond
  have hp1 := isHilbertPair_div_sub hK hc hodd.map_zero
  simp only [sub_zero] at hp1
  have hu : deriv u = hilbertPV q := funext fun x ↦
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hc x).deriv
  have hw : comparisonPhi = fun x ↦ (23 / 20 : ℝ) / x ^ 4 + (23 / 1000) / x ^ 2 := by
    funext x
    unfold comparisonPhi
    cas
  rw [hu, hw]
  have hv := integrable_sq_mul_origin_weight (hp2.memLp_right.restrict (Ioo 0 10))
    (hp1.memLp_right.restrict _) (23 / 20) (23 / 1000)
  have hq := integrable_sq_mul_origin_weight (hsecond.restrict (Ioo 0 10))
    (hp1.memLp_left.restrict _) (23 / 20) (23 / 1000)
  refine ⟨hv, (integral_hilbertPV_origin_weight_le hK hc hodd
    (sub_interpolatedProfile_eq_zero hgs exactSlopes) hsecond (by norm_num) (by norm_num)).trans ?_⟩
  apply integral_mono_ae hq henergy.vorticity
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_le_mul_of_nonneg_left (by simpa only [hw, weight] using
    OriginFloor.comparisonPhi_le_weight hx) (sq_nonneg _)

private theorem endpoint_comparison_data
    (hg : ContDiff ℝ 1 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ (deriv u x - deriv u 10) ^ 2 * endpointPhi x) (Ioo 0 10) ∧
      (∫ x in Ioo 0 10, (deriv u x - deriv u 10) ^ 2 * endpointPhi x) ≤
        ∫ x in Ioo 0 10, q x ^ 2 * weight x := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical hg hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hs : ∀ x, 10 ≤ x → q x = 0 := sub_interpolatedProfile_eq_zero hgs exactSlopes
  have hp := isHilbertPair_div_sub hK hc (hs 10 le_rfl)
  have hright := memLp_div_add_of_even
    (show Function.Even (fun x ↦ hilbertPV q x - hilbertPV q 10) from
      fun x ↦ by simp only [hilbertPV_even_of_odd hodd x]) hp.memLp_right
  have hqright : MemLp (fun x ↦ q x / (x + 10)) 2 volume := by
    apply (hp.memLp_left.comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq
    exact Eventually.of_forall fun x ↦ by
      simp only [Function.comp_def, hodd x, show -x - 10 = -(x + 10) by ring,
        neg_div_neg_eq]
  have hu : deriv u = hilbertPV q := funext fun x ↦
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hc x).deriv
  rw [hu]
  have hv := integrable_sq_mul_endpoint_weight (hp.memLp_right.restrict (Ioo 0 10))
    (hright.restrict _) (17 / 2000)
  have hq := integrable_sq_mul_endpoint_weight (hp.memLp_left.restrict (Ioo 0 10))
    (hqright.restrict _) (17 / 2000)
  refine ⟨hv, (integral_hilbertPV_endpoint_weight_le hK hc hodd hs
    (by norm_num : (0 : ℝ) ≤ 17 / 2000)).trans ?_⟩
  apply integral_mono_ae hq henergy.vorticity
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_le_mul_of_nonneg_left (EndpointFloor.endpointPhi_le_weight hx) (sq_nonneg _)

private theorem curvature_comparison_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    (∫ x in Ioo 0 10, deriv (deriv u) x ^ 2 * comparisonPsi x) ≤
      ∫ x in Ioo 0 10, deriv q x ^ 2 * ψ x := by
  have hq := integrable_derivative_comparisonPsi hg hgodd hgs henergy
  apply (integral_velocity_curvature_comparisonPsi_le hg hgodd hgs henergy).trans
  apply integral_mono_ae hq henergy.derivative
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_le_mul_of_nonneg_left (comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx)
    (sq_nonneg _)

private theorem integral_comparison_energy_le {v φ : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (hv : IntegrableOn (fun x ↦ v x ^ 2 * φ x) (Ioo 0 10))
    (hbound : (∫ x in Ioo 0 10, v x ^ 2 * φ x) ≤ ∫ x in Ioo 0 10, q x ^ 2 * weight x) :
    (∫ x in Ioo 0 10,
      v x ^ 2 * φ x + deriv (deriv u) x ^ 2 * (comparisonPsi x / 50)) ≤ E² := by
  have hc := (integrable_velocity_curvature_comparisonPsi hg hgodd hgs henergy).div_const 50
  simp_rw [← mul_div_assoc]
  rw [integral_add hv hc, integral_div]
  have h := add_le_add hbound (div_le_div_of_nonneg_right
    (curvature_comparison_le hg hgodd hgs henergy) (by norm_num : (0 : ℝ) ≤ 50))
  convert h using 1
  unfold weightedEnergySquared weightedEnergy energyMix weight
  ring

/-- The origin comparison energy is integrable for the perturbation. -/
private theorem integrable_velocity_origin_energy
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ (deriv u x - deriv u 0) ^ 2 * comparisonPhi x +
      deriv (deriv u) x ^ 2 * (comparisonPsi x / 50)) (Ioo 0 10) := by
  simpa only [Pi.add_def, ← mul_div_assoc] using
    (origin_comparison_data hg hgodd hgs henergy).1.add
      ((integrable_velocity_curvature_comparisonPsi hg hgodd hgs henergy).div_const 50)

/-- The origin velocity comparison costs at most the full perturbation energy. -/
private theorem integral_velocity_origin_energy_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    (∫ x in Ioo 0 10, (deriv u x - deriv u 0) ^ 2 * comparisonPhi x +
      deriv (deriv u) x ^ 2 * (comparisonPsi x / 50)) ≤ E² := by
  obtain ⟨hi, hb⟩ := origin_comparison_data hg hgodd hgs henergy
  exact integral_comparison_energy_le hg hgodd hgs henergy hi hb

/-- The reflected endpoint comparison energy is integrable for the perturbation, including a compact
reference with endpoint slope jumps. -/
private theorem integrable_velocity_endpoint_energy
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ (deriv u x - deriv u 10) ^ 2 * endpointPhi x +
      deriv (deriv u) x ^ 2 * (comparisonPsi x / 50)) (Ioo 0 10) := by
  simpa only [Pi.add_def, ← mul_div_assoc] using
    (endpoint_comparison_data (hg.of_le (by norm_num)) hgodd hgs henergy).1.add
      ((integrable_velocity_curvature_comparisonPsi hg hgodd hgs henergy).div_const 50)

/-- The reflected endpoint velocity comparison is bounded by the same
perturbation energy as the origin comparison. -/
private theorem integral_velocity_endpoint_energy_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    (∫ x in Ioo 0 10, (deriv u x - deriv u 10) ^ 2 * endpointPhi x +
      deriv (deriv u) x ^ 2 * (comparisonPsi x / 50)) ≤ E² := by
  obtain ⟨hi, hb⟩ := endpoint_comparison_data (hg.of_le (by norm_num)) hgodd hgs henergy
  exact integral_comparison_energy_le hg hgodd hgs henergy hi hb

end DeGregorio.Profiles
end
end

/-!
## Endpoint fluxes for the velocity derivative

The velocity derivative is continuous at the compact support boundary, but its
derivative need not have a finite boundary value. The weighted Hilbert L² bounds
are enough to make both singular multiplier fluxes vanish. These are the boundary
conditions used in the sharp pointwise velocity estimates.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Stability Stability.TimeDerivative.Coercivity
open MixedMoment

local notation "f₀" => interpolatedProfile exactSlopes

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q

/-- The cubic-pole origin flux vanishes by the inverse-coordinate curvature
bound. Only interior differentiability of the velocity derivative is needed. -/
private theorem tendsto_origin_velocity_flux
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x) :
    Tendsto (fun x ↦ interiorXi x * (deriv u x - deriv u 0) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hcont := (contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK hc).continuous_deriv_one
  have hp := isHilbertPair_derivative_quotients_sub_canonical hg hgodd hgs henergy
  have h := SobolevSpace.WeightedEndpoint.tendsto_sub_sq_div_cube_left
    (by norm_num : (0 : ℝ) < 10) hcont.continuousOn
    (fun x hx ↦ (huX x hx).hasDerivAt) (hp.memLp_right.restrict _)
  have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := h.mul ((hi.pow 2 |>.div_const 80).const_add 1)
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold interiorXi
  cas using (show x ≠ 0 from ne_of_gt hx)

/-- The right multiplier flux vanishes by finite curvature energy. A slope
jump of the compact reference does not require a separate boundary hypothesis. -/
private theorem tendsto_endpoint_velocity_flux
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    Tendsto (fun x ↦ endpointXi x * (deriv u x - deriv u 10) ^ 2)
      (𝓝[<] 10) (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical hg hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hcont := (contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK hc).continuous_deriv_one
  have hp := isHilbertPair_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hc
  obtain ⟨w, hw, hweak⟩ := hp.exists_hasWeakTimeDerivativeOn
    (Calculus.memLp_deriv_of_lipschitzWith_compactSupport hK hc 2)
    (Calculus.hasWeakTimeDerivativeOn_of_lipschitzWith_compactSupport hK hc)
  have h := (hweak.mono (subset_univ (Ioo 0 10))).tendsto_sub_sq_div_right
    (by norm_num : (0 : ℝ) < 10) hcont.continuousOn (hw.memLp_right.restrict _)
  have hi : Tendsto (fun x : ℝ ↦ 10 - x) (𝓝[<] 10) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ ↦ x) (𝓝[<] 10) (𝓝 10)).const_sub 10
  have ht := h.mul ((hi.pow 2 |>.const_mul (11 / 500 : ℝ)).const_add 1)
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold endpointXi
  cas using (show 10 - x ≠ 0 from (sub_pos.mpr hx).ne')

end DeGregorio.Profiles
end
end


/-!
## Pointwise velocity differences from the perturbation energy

The singular multipliers control the velocity derivative relative to its value
at either endpoint. The endpoint fluxes vanish by the Hilbert curvature bounds;
the comparison energies are bounded by the canonical perturbation energy.
The resulting constants are `α₁ = 5.6` and `α₂ = 500`.

Only the velocity derivative's differentiability inside the support is assumed.
There is no curvature value or Taylor expansion at the support boundary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Stability Stability.TimeDerivative.Coercivity
open MixedMoment SobolevSpace.WeightedEndpoint

local notation "f₀" => interpolatedProfile exactSlopes

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q

/-- The origin multiplier gives the squared velocity difference with the
paper's factor `5.6`, measured against the perturbation energy. -/
private theorem interiorXi_mul_velocity_difference_sq_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    interiorXi x * (deriv u x - deriv u 0) ^ 2 ≤ (28 / 5 : ℝ) * E² := by
  have h := mul_sq_le_energy_left
    («q» := fun y ↦ deriv u y - deriv u 0)
    (φ := comparisonPhi) (σ := fun y ↦ comparisonPsi y / 50) (ξ := interiorXi)
    hx (by norm_num : (0 : ℝ) < 28 / 5)
    (fun y hy ↦ by simpa only [deriv_sub_const] using
      (huX y hy).hasDerivAt.sub_const (deriv u 0))
    (fun y hy ↦ (hasDerivAt_interiorXi y hy.1).differentiableAt.hasDerivAt)
    (fun y _ ↦ by unfold comparisonPhi; positivity)
    (fun y _ ↦ by unfold comparisonPsi; positivity)
    (fun y hy ↦ by
      convert interior_weight_condition y hy.1 hy.2 using 1
      ring)
    (tendsto_origin_velocity_flux hg hgodd hgs henergy huX)
    (by simpa only [deriv_sub_const] using
      integrable_velocity_origin_energy hg hgodd hgs henergy)
  simp only [deriv_sub_const] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (integral_velocity_origin_energy_le hg hgodd hgs henergy) (by norm_num))

/-- The reflected multiplier gives the squared endpoint velocity difference
with factor `500`. The compact spline's slope jump is allowed. -/
private theorem endpointXi_mul_velocity_difference_sq_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    endpointXi x * (deriv u x - deriv u 10) ^ 2 ≤ 500 * E² := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  have h := mul_sq_le_energy_right
    («q» := fun y ↦ deriv u y - deriv u 10)
    (φ := endpointPhi) (σ := fun y ↦ comparisonPsi y / 50) (ξ := endpointXi)
    hx (by norm_num : (0 : ℝ) < 500)
    (fun y hy ↦ by simpa only [deriv_sub_const] using
      (huX y hy).hasDerivAt.sub_const (deriv u 10))
    (fun _ hy ↦ (hasDerivAt_endpointXi hy.2).differentiableAt.hasDerivAt)
    (fun y _ ↦ by unfold endpointPhi; positivity)
    (fun y _ ↦ by unfold comparisonPsi; positivity)
    (fun _ hy ↦ endpoint_weight_condition hy)
    (tendsto_endpoint_velocity_flux (hg.of_le (by norm_num)) hgc)
    (by simpa only [deriv_sub_const] using
      integrable_velocity_endpoint_energy hg hgodd hgs henergy)
  simp only [deriv_sub_const] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (integral_velocity_endpoint_energy_le hg hgodd hgs henergy) (by norm_num))

/-- The origin velocity derivative difference has the sharp rational envelope
`√(5.6 / ξ₁)` times the perturbation energy amplitude. -/
theorem abs_velocity_origin_difference_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    |deriv u x - deriv u 0| ≤ √((28 / 5) / interiorXi x) * √E² := by
  have hξ : 0 < interiorXi x := by
    unfold interiorXi
    have hx0 := hx.1
    positivity
  have h : (deriv u x - deriv u 0) ^ 2 ≤ (28 / 5 : ℝ) * E² / interiorXi x :=
    (le_div_iff₀ hξ).mpr (by simpa only [mul_comm] using
    interiorXi_mul_velocity_difference_sq_le hg hgodd hgs henergy huX hx)
  have hfactor : (28 / 5 : ℝ) * E² / interiorXi x = (28 / 5 / interiorXi x) * E² := by ring
  rw [hfactor] at h
  simpa only [Real.sqrt_mul (div_nonneg (by norm_num : (0 : ℝ) ≤ 28 / 5) hξ.le)] using
    Real.abs_le_sqrt h

/-- The endpoint velocity derivative difference has envelope `√(500 / ξL)`.
It tends to zero at the boundary without a finite boundary curvature. -/
theorem abs_velocity_endpoint_difference_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    |deriv u x - deriv u 10| ≤ √(500 / endpointXi x) * √E² := by
  have hξ : 0 < endpointXi x := by
    unfold endpointXi
    have hxL := sub_pos.mpr hx.2
    positivity
  have h : (deriv u x - deriv u 10) ^ 2 ≤ 500 * E² / endpointXi x :=
    (le_div_iff₀ hξ).mpr (by simpa only [mul_comm] using
    endpointXi_mul_velocity_difference_sq_le hg hgodd hgs henergy huX hx)
  have hfactor : 500 * E² / endpointXi x = (500 / endpointXi x) * E² := by ring
  rw [hfactor] at h
  simpa only [Real.sqrt_mul (div_nonneg (by norm_num : (0 : ℝ) ≤ 500) hξ.le)] using
    Real.abs_le_sqrt h

end DeGregorio.Profiles
end
end

/-!
## Velocity remainders for the canonical perturbation

The rational derivative envelopes have simpler power bounds near each endpoint.
Integrating these bounds gives the factors `2/5` and `2/3` in the velocity
remainders. Keeping these factors matters when estimating nonlinear transport.

The velocity here is the normalized Hilbert primitive of the perturbation.
Its continuity and first derivative come from compact Lipschitz regularity; no
extra endpoint Taylor expansion is needed.

This is supplementary Lemma 10.4 of Chen, Hou and Huang.
-/

@[expose] public section

noncomputable section

open Set PDE.Analysis

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Stability Stability.TimeDerivative.Coercivity
open MixedMoment

/-- Dropping the positive lower-order term in `ξ₁` gives its origin power bound. -/
theorem sqrt_div_interiorXi_le {x : ℝ} (hx : 0 < x) :
    √((28 / 5) / interiorXi x) ≤ √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ) := by
  have hξ : 1 / x ^ 3 ≤ interiorXi x := by
    unfold interiorXi
    exact le_add_of_nonneg_right (by positivity)
  have hdiv : (28 / 5 : ℝ) / interiorXi x ≤ (28 / 5) * x ^ 3 := by
    simpa only [div_div_eq_mul_div, div_one] using div_le_div_of_nonneg_left
      (by norm_num : (0 : ℝ) ≤ 28 / 5) (one_div_pos.mpr (pow_pos hx 3)) hξ
  calc
    _ ≤ √((28 / 5 : ℝ) * x ^ 3) := Real.sqrt_le_sqrt hdiv
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 28 / 5),
        Real.sqrt_eq_rpow (x ^ 3), ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
      norm_num

/-- The reflected rational envelope is bounded by the square root of the
distance to the support boundary. -/
theorem sqrt_div_endpointXi_le {x : ℝ} (hx : x < 10) :
    √(500 / endpointXi x) ≤ √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) := by
  have hξ : 1 / (10 - x) ≤ endpointXi x := by
    unfold endpointXi
    have hxL := sub_pos.mpr hx
    exact le_add_of_nonneg_right (by positivity)
  have hdiv : (500 : ℝ) / endpointXi x ≤ 500 * (10 - x) := by
    simpa only [div_div_eq_mul_div, div_one] using div_le_div_of_nonneg_left
      (by norm_num : (0 : ℝ) ≤ 500) (one_div_pos.mpr (sub_pos.mpr hx)) hξ
  calc
    _ ≤ √((500 : ℝ) * (10 - x)) := Real.sqrt_le_sqrt hdiv
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 500), Real.sqrt_eq_rpow (10 - x)]

local notation "f₀" => interpolatedProfile exactSlopes

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q

/-- The velocity differs from its origin tangent by the integrated
`x^(3/2)` envelope, with the exact factor `2/5`. -/
theorem abs_velocity_origin_remainder_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    {x : ℝ} (hx : x ∈ Icc 0 10) :
    |u x - deriv u 0 * x| ≤
      (2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ)) * |x| * √E² := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu := hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hc
  have hcont : Continuous u := Differentiable.continuous (fun y ↦ (hu y).differentiableAt)
  have hbound : ∀ y ∈ Ioo 0 x,
      |deriv u y - deriv u 0| ≤ √(28 / 5 : ℝ) * y ^ (3 / 2 : ℝ) * √E² := by
    intro y hy
    exact (abs_velocity_origin_difference_le hg hgodd hgs henergy huX
      ⟨hy.1, hy.2.trans_le hx.2⟩).trans
      (mul_le_mul_of_nonneg_right (sqrt_div_interiorXi_le hy.1) (Real.sqrt_nonneg _))
  simpa only [hilbertPVVelocity_zero, sub_zero] using
    origin_velocity_remainder_le_of_derivative_bound hx.1 hcont.continuousOn
      (fun y _ ↦ (hu y).differentiableAt.hasDerivAt) hbound

/-- The velocity differs from its endpoint tangent by the integrated
square-root envelope, with the exact factor `2/3`. -/
theorem abs_velocity_endpoint_remainder_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    {x : ℝ} (hx : x ∈ Icc 0 10) :
    |u x - u 10 - deriv u 10 * (x - 10)| ≤
      (2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ)) * |x - 10| * √E² := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hu := hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hc
  have hcont : Continuous u := Differentiable.continuous (fun y ↦ (hu y).differentiableAt)
  apply endpoint_velocity_remainder_le_of_derivative_bound hx.2 hcont.continuousOn
    (fun y _ ↦ (hu y).differentiableAt.hasDerivAt)
  intro y hy
  exact (abs_velocity_endpoint_difference_le hg hgodd hgs henergy huX
    ⟨hx.1.trans_lt hy.1, hy.2⟩).trans
    (mul_le_mul_of_nonneg_right (sqrt_div_endpointXi_le hy.2) (Real.sqrt_nonneg _))

end DeGregorio.Profiles
end
end

/-!
## Normalization traces for the canonical perturbation

The normalization rate is fixed by the velocity at the right endpoint. Its
combinations with the endpoint velocity derivatives are logarithmic moments of
the perturbation. Cauchy–Schwarz bounds them by the exact moment constants,
which remain integrals of the canonical weight.

These are the estimates (10.9) of the supplementary material of Chen, Hou and
Huang, with their constants `γ₁` and `γ₂` of (10.10).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Stability Stability.TimeDerivative.Coercivity
open MixedMoment VelocityMoments

local notation "f₀" => interpolatedProfile exactSlopes

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q

/-- Both normalization traces are bounded by the full perturbation energy.
The constants are the finite logarithmic moments of the canonical weight. -/
theorem normalization_trace_bounds
    (hg : ContDiff ℝ 1 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    |c + deriv u 0| ≤ originRateTraceConstant 10 weight * √E² ∧
      |c + deriv u 10| ≤ endpointRateTraceConstant 10 weight * √E² := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical hg hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hs : ∀ x, 10 ≤ x → q x = 0 := sub_interpolatedProfile_eq_zero hgs exactSlopes
  have hp := isHilbertPair_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport hK hc
  have hcont := (contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK hc).continuous_deriv_one
  have hu : ∀ x, HasDerivAt u (deriv u x) x := fun x ↦
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport
      hK hc x).differentiableAt.hasDerivAt
  have hnormal : c * 10 + u 10 = 0 := by ring
  have hfloorL (x : ℝ) (hx : x ∈ Ioo 0 10) :
      (17 / 2000 : ℝ) / (x - 10) ^ 2 ≤ weight x :=
    (le_add_of_nonneg_right
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 2000) (sq_nonneg (x + 10)))).trans
        (EndpointFloor.endpointPhi_le_weight hx)
  have hleft := abs_normalization_add_origin_le hp hcont hK hodd hs hu
    (hilbertPVVelocity_zero q) hnormal (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 23 / 20) (by norm_num : (0 : ℝ) < 17 / 2000)
    measurable_weight.aestronglyMeasurable
    (fun _ hx ↦ origin_floor_of_comparison (OriginFloor.comparisonPhi_le_weight hx))
    hfloorL henergy.vorticity
  have hright := abs_normalization_add_endpoint_le hp hcont hK hodd hs hu
    (hilbertPVVelocity_zero q) hnormal (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 17 / 2000) measurable_weight.aestronglyMeasurable
    hfloorL henergy.vorticity
  have henergy_le : (∫ x in Ioo 0 10, q x ^ 2 * weight x) ≤ E² := by
    change weightedEnergy 10 (1 / 200) (1 / 250)
      originCutoff rightCutoff f₀ (deriv f₀) q ≤ _
    unfold weightedEnergySquared
    apply le_add_of_nonneg_right
    exact mul_nonneg (by norm_num [Certificates.energyMix]) (integral_weighted_sq_nonneg
      (fun _ hx ↦ (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).le))
  exact ⟨hleft.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy_le)
      (Real.sqrt_nonneg _)),
    hright.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy_le)
      (Real.sqrt_nonneg _))⟩

end DeGregorio.Profiles
end
end
