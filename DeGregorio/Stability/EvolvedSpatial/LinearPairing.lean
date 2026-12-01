/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.EvolvedSpatial.NonlinearEnergy
public import DeGregorio.Profiles.Perturbations.Velocity
public import DeGregorio.Stability.LinearDerivativePairing

/-!
# The linearized weighted pairing

The perturbation transport domain makes the interaction integrable.
The linear residual pairing then agrees with the shared linearized
production, with the singular endpoint traces discharged.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equations (4.7) and (4.8).
-/

/-!
## Absolute integrability of the nonlocal interaction

The exact interaction decomposition and the derived Hardy domains give the
integrability needed to split the vorticity residual pairing.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10

/-- Finite slice energy and the fixed nonlocal certificate imply absolute
integrability of the interaction. -/
theorem integrable_interaction_of_evolved_energy
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    (cert : NonlocalCertificate c₀) :
    IntegrableOn (fun x ↦ interactionCoefficient c c u (deriv u) f₀ (deriv f₀) x *
      (q x * φ x)) (Ioo 0 10) := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hql := hgl.sub hf
  have hqc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hqodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hqs : ∀ x, 10 ≤ x → q x = 0 := sub_interpolatedProfile_eq_zero hgs exactSlopes
  have hq2 := (contDiffOn_two_sub_interpolatedProfile hg).contDiffAt
    (Ioo_mem_nhds (by norm_num : (-10 : ℝ) < 0) (by norm_num))
  have hqd0 := derivative_zero_of_derivativeEnergy (by norm_num : (0 : ℝ) < 10)
    hf (odd_interpolatedProfile exactSlopes).map_zero
    (interpolatedProfile_eq_zero exactSlopes (by norm_num))
    (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx)
    (hq2.derivWithin (m := 1) (by norm_num)).continuousAt henergy.derivative
  have hsecond := Calculus.memLp_div_sq_of_contDiffAt hql.continuous hqc hq2 hqodd.map_zero hqd0 2
  have hHardy := interactionHardyDomain_hilbertPVVelocity_of_contDiffAt (by norm_num)
    hql hqc hqodd (hqs 10 le_rfl) hq2 hqd0
  have hu := hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport hql hqc
  have huL : u 10 = -c * 10 := by ring
  obtain ⟨hG0, hG1, hqW, _⟩ := cert.domains hql.continuous.measurable.aestronglyMeasurable
    henergy.vorticity
  have hn := integrable_numerator_moments cert.weight_pos cert.vectors hqW
  obtain ⟨hI0, hI1⟩ := integrable_interiorInteractionIntegrands hql hqodd hqs
    hsecond hHardy hG0 hG1
  obtain ⟨hB, _⟩ := integral_boundaryMomentDensity («c» := c) (uX := hilbertPV q) hn
  obtain ⟨hC, _⟩ := integral_momentCancellationDensity (deriv f₀) originCutoff rightCutoff φ
    (by norm_num) hql hqodd hqs hsecond hu (hilbertPVVelocity_zero q) huL hn
  apply (((hI0.add hI1).add hB).add hC).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.add_apply]
  change _ = interactionCoefficient c c u (deriv u) f₀ (deriv f₀) x * (q x * φ x)
  rw [show deriv u = hilbertPV q from funext fun y ↦ (hu y).deriv]
  exact (interactionIntegrand_eq_interior_moments_cancellation hx huL
    (originCutoff_add_rightCutoff x) (profileCombination_exactSlopes_neg hx).ne).symm

end DeGregorio.Stability.EvolvedSpatial
end
end

/-!
## Linear derivative pairing from finite paper energy

Every derivative-domain and Hilbert-cancellation hypothesis is constructed from
the smooth odd compact slice and fixed certificates. Interior differentiability
of the two velocity derivatives is the one analytic regularity hypothesis.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal ENNReal

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀

variable {g : ℝ → ℝ}
local notation "q" => (fun x : ℝ ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10

/-- Finite energy and the fixed comparison certificate derive the complete
linear derivative pairing, including its absolute integrability. -/
theorem linear_derivative_pairing_of_evolved_energy
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (cert : RefinedCertificate)
    (hvX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u₀) x)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x) :
    IntegrableOn (fun x ↦ deriv q x *
      deriv (linearizedTransport 1 c₀ c₀ c c f₀ u₀ q u) x * ψ x) (Ioo 0 10) ∧
    (∫ x in Ioo (0 : ℝ) 10, deriv q x *
      deriv (linearizedTransport 1 c₀ c₀ c c f₀ u₀ q u) x * ψ x) =
      derivativeLinearProduction 10 c₀ c u₀ (deriv (deriv u₀)) u (deriv (deriv f₀))
        q (deriv q) (deriv (deriv q)) ψ := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  obtain ⟨CD, _, hDbound⟩ := exists_bound_derivativeDampingCoefficient_exactSlopes
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hql := hgl.sub hf
  have hqc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hqodd : Function.Odd q := odd_sub_interpolatedProfile hgodd exactSlopes
  have hqs : ∀ x, 10 ≤ x → q x = 0 := sub_interpolatedProfile_eq_zero hgs exactSlopes
  have hqsabs : ∀ x, 10 ≤ |x| → q x = 0 := by
    intro x hx
    rcases le_total 0 x with hp | hn
    · exact hqs x (by simpa only [abs_of_nonneg hp] using hx)
    · rw [← neg_neg (q x), ← hqodd x,
        hqs (-x) (by simpa only [abs_of_nonpos hn] using hx), neg_zero]
  have hq2 := contDiffOn_two_sub_interpolatedProfile hg
  have hquot (p : ℝ≥0∞) := memLp_deriv_sub_canonical_div_id hg hgc henergy p
  have hmoment (p : ℝ≥0∞) := Calculus.memLp_id_mul_of_bounded_compactSupport hqc.deriv
    (measurable_deriv q) (fun x ↦ norm_deriv_le_of_lipschitz hql (x₀ := x)) p
  have hp := isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport hql hqc
  have hfne : ∀ x ∈ Ioo 0 10, f₀ x ≠ 0 := fun _ hx ↦ (interpolatedProfile_exactSlopes_neg hx).ne
  have hcompare : ∀ x ∈ Ioo 0 10,
      |deriv (deriv u₀) x * ψ x - Comparison.coefficient x| ≤ (1 / 10 : ℝ) *
        √(energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀) x) *
          √(ψ x) := by
    intro x hx
    exact Comparison.comparison_of_factor_margins hx (Comparison.coefficient x)
      (fun hl ↦ cert.origin_margin x ⟨hx.1, hl⟩)
      (fun hr ↦ cert.right_margin x ⟨hr, hx.2⟩)
  have hd := derivativeDomain_evolved_interpolatedProfile_of_weighted_energy hg hgodd hgs
    measurable_refinedCoefficientRightDeriv Comparison.measurable_rightDeriv
    Comparison.continuous_coefficient hDbound
    (fun x _ ↦ Comparison.abs_rightDeriv_le x) hcompare cert.weight_pos cert.vectors henergy
  have htd := derivativeTransportDomain_evolved_interpolatedProfile_of_weighted_energy hg
    hDbound henergy
  have ht : IntegrableOn (dampingTransportIntegrand c₀ u₀ (deriv q) (deriv (deriv q)) ψ)
      (Ioo 0 10) := by
    apply (htd.transport_term.const_mul (-1 / 2 : ℝ)).congr
    filter_upwards with x
    unfold dampingTransportIntegrand transportWeight
    ring
  have hb : IntegrableOn (fun x ↦ q x * deriv q x * (deriv (deriv u₀) x * ψ x))
      (Ioo 0 10) := by
    apply (hd.comparison_pairing.add hd.comparison_error).congr
    filter_upwards with x
    simp only [Pi.add_apply]
    ring
  have ha : IntegrableOn (fun x ↦ transportProfile c u x * deriv q x *
      (deriv (deriv f₀) x * ψ x)) (Ioo 0 10) := by
    apply hd.velocity_raw.congr
    filter_upwards with x
    ring
  have hfd : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ f₀ x := fun x hx ↦
    (contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).differentiableAt two_ne_zero
  have hfdX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv f₀) x := fun x hx ↦
    ((contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (Ioo_mem_nhds (by linarith [hx.1]) hx.2)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hud : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ u x := fun x _ ↦
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport hql hqc x).differentiableAt
  have hvd : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ u₀ x := fun x _ ↦
    (contDiff_one_interpolatedVelocity exactSlopes).differentiable one_ne_zero x
  refine ⟨?_, integral_deriv_linearizedTransport_eq (by norm_num) hfd hfdX hvd hvX
    hd.omega_deriv (fun x hx ↦ (htd.derivative x hx).differentiableAt) hud huX hp
    (memLp_one_iff_integrable.mp
      (Calculus.memLp_deriv_of_lipschitzWith_compactSupport hql hqc 1))
    (Calculus.ae_differentiableAt_deriv_of_contDiffOn_support (by norm_num) hq2 hqsabs)
    (even_deriv_of_odd hqodd) (fun x hx ↦ Calculus.deriv_eq_zero_of_zero_on_Ici hqs hx)
    (memLp_one_iff_integrable.mp (hquot 1)) (hquot 2)
    (memLp_one_iff_integrable.mp (hmoment 1)) (hmoment 2)
    hql.continuous.continuousOn hqodd.map_zero (hqs 10 le_rfl) hfne ht hb ha⟩
  have hs := integrable_profile_stretching hp (hquot 2) (hmoment 2) hfne
  apply (((ht.add hb).add hs).sub ha).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [deriv_linearizedTransport_equal_rates (hfd x hx) (hfdX x hx) (hvd x hx)
    (hvX x hx) (hd.omega_deriv x hx).differentiableAt
    (htd.derivative x hx).differentiableAt (hud x hx) (huX x hx)]
  unfold dampingTransportIntegrand
  ring

end DeGregorio.Stability.EvolvedSpatial
end
end
