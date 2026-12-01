/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.EndpointQuotient
public import DeGregorio.Profiles.Perturbations.Domains
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Certificate
public import DeGregorio.Stability.TimeDerivative.Decay
public import PDE.Spaces.Sobolev.Inequalities.WeightedEndpoint

/-!
# Mixed Sobolev amplitude for perturbations

The amplitude input `PerturbationAmplitudeBound` of `Decay` follows from the paper energy. The
origin, endpoint, and derivative-weight comparisons are certified for the exact canonical spline.
The rational endpoint multiplier condition is proved in `Weights`, and
`SobolevSpace.WeightedEndpoint` assembles the two halves without doubling the energy.

No additional trajectory trace condition is imposed: finite derivative energy
forces the zero origin slope, and the canonical spline has the required
one-sided endpoint derivative. The moment integral bounds and the coefficient
bound `M ≤ 160` are hypotheses of `energy_le_exp_of_mixed_moment_targets`, and
`MixedMoment.Canonical` proves them.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Lemma 10.3, the pointwise bound (10.6) of the perturbation by `E(t)`,
  which Section 12 uses as (12.6).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

open Profiles _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes

/-- The singular origin multiplier has zero flux from the vanishing first jet. -/
private theorem tendsto_interior_flux {q : ℝ → ℝ}
    (hq : ContDiffAt ℝ 2 q 0) (hq0 : q 0 = 0) (hqd0 : deriv q 0 = 0) :
    Tendsto (fun x ↦ interiorXi x * q x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := Calculus.tendsto_origin_hardy_flux_of_contDiffAt hq hq0 hqd0
  have hp : Tendsto (fun x : ℝ ↦ 1 + x ^ 2 / 80) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.pow 2 |>.div_const 80).const_add 1
  have ht := h.mul hp
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold interiorXi
  cas using (show x ≠ 0 from ne_of_gt hx)

/-- A finite normalized endpoint quotient makes the right multiplier flux zero. -/
private theorem tendsto_endpoint_flux {q : ℝ → ℝ} {r : ℝ}
    (hquot : Tendsto (fun x ↦ q x / (10 - x)) (𝓝[<] 10) (𝓝 r)) :
    Tendsto (fun x ↦ endpointXi x * q x ^ 2) (𝓝[<] 10) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ ↦ 10 - x) (𝓝[<] 10) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ ↦ x) (𝓝[<] 10) (𝓝 10)).const_sub 10
  have hp := hi.add ((hi.pow 3).const_mul (11 / 500))
  simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero] at hp
  have ht := (hquot.pow 2).mul hp
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold endpointXi
  cas using (show 10 - x ≠ 0 from (sub_pos.mpr hx).ne')

/-- The mixed envelope controls a canonical perturbation. All inputs are
spatial: smoothness, zero boundary values, and finite energy. -/
theorem abs_sub_canonical_le_mixed_energy
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0) (hgL : g 10 = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    |g x - f₀ x| ≤ envelope x *
      √(weightedEnergySquared originCutoff rightCutoff f₀ (fun y ↦ g y - f₀ y)) := by
  let q := fun y ↦ g y - f₀ y
  have hq0 : q 0 = 0 := by
    simp only [q, hg0, (odd_interpolatedProfile exactSlopes).map_zero, sub_self]
  have hqL : q 10 = 0 := by
    have hfL : f₀ 10 = 0 := interpolatedProfile_eq_zero exactSlopes (by norm_num)
    simp only [q, hgL, hfL, sub_self]
  have hqC := contDiffOn_two_sub_interpolatedProfile hg
  have hqd : ∀ y ∈ Ioo 0 10, HasDerivAt q (deriv q y) y := by
    intro y hy
    exact ((hqC.contDiffAt (isOpen_Ioo.mem_nhds
      ⟨by linarith [hy.1], hy.2⟩)).differentiableAt two_ne_zero).hasDerivAt
  have hqcont : Continuous q :=
    hg.continuous.sub (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
  have hevent : ∀ᶠ y in 𝓝[<] (10 : ℝ), y ∈ Ioo 0 10 := Ioo_mem_nhdsLT (by norm_num)
  have hquot := Calculus.tendsto_div_endpoint_of_derivative_trace
    (hevent.mono fun y hy ↦ hqd y hy)
    (by simpa only [hqL] using (hqcont.tendsto 10).mono_left nhdsWithin_le_nhds)
    (tendsto_deriv_sub_interpolatedProfile_left hg)
  have hflux₀ := tendsto_interior_flux (contDiffAt_two_sub_canonical_origin hg) hq0
    (deriv_sub_canonical_zero_of_weighted_energy hg henergy)
  have hX : IntegrableOn (fun y ↦ deriv q y ^ 2 * derivativeWeight y) (Ioo 0 10) :=
    integrableOn_deriv_sq_mul_derivativeWeight henergy.derivative
  have hV : IntegrableOn (fun y ↦ q y ^ 2 * weight y) (Ioo 0 10) := henergy.vorticity
  have hbound := SobolevSpace.WeightedEndpoint.mixed_sq_le_energy hx
    (by norm_num : (0 : ℝ) < 28 / 5)
    (by norm_num : (0 : ℝ) < 500) hqd
    (fun y hy ↦ (hasDerivAt_interiorXi y hy.1).differentiableAt.hasDerivAt)
    (fun _ hy ↦ (hasDerivAt_endpointXi hy.2).differentiableAt.hasDerivAt)
    (fun _ hy ↦ derivativeWeight_pos hy)
    (fun _ hy ↦ interior_condition hy (OriginFloor.comparisonPhi_le_weight hy))
    (fun _ hy ↦ endpoint_condition hy (EndpointFloor.endpointPhi_le_weight hy))
    hflux₀ (tendsto_endpoint_flux hquot) (hV.add hX)
  rw [integral_add hV hX,
    ← weightedEnergySquared_eq_weak_energies] at hbound
  have hsum := multiplier_sum_pos hx
  have hs : q x ^ 2 ≤ (1 / (interiorXi x / (28 / 5) + endpointXi x / 500)) *
      weightedEnergySquared originCutoff rightCutoff f₀ q := by
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hsum).mpr (by simpa only [mul_comm] using hbound)
  calc
    _ = √(q x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hs
    _ = _ := Real.sqrt_mul (one_div_nonneg.mpr hsum.le) _

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

namespace DeGregorio.Stability.TimeDerivative

open Profiles _root_.DeGregorio.LinearStability Coercivity

local notation "f₀" => interpolatedProfile exactSlopes

/-- At the paper energy threshold the spatial slice supplies the amplitude
input to time decay. No time-derivative energy or decay assumption is used. -/
private theorem SpatialSlice.perturbationAmplitudeBound_of_mixed_weights
    {g : ℝ → ℝ → ℝ} {t : ℝ} (slice : SpatialSlice g t) :
    PerturbationAmplitudeBound g MixedMoment.envelope t := by
  intro x hx
  apply (MixedMoment.abs_sub_canonical_le_mixed_energy slice.regular
    slice.odd.map_zero (slice.support 10 le_rfl) slice.spatial_energy hx).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt slice.energy_bound).trans_eq
    (Real.sqrt_sq (by norm_num [Certificates.energyThreshold]))

/-- Discharging the stated spatial certification targets gives energy decay with
rate `1/125`. The amplitude hypothesis is derived from each spatial slice.
The independent profile coercivity certificate and nonlinear log bound remain
explicit. `MixedMoment.Canonical` supplies the numerical moment and coefficient bounds. -/
theorem energy_le_exp_of_mixed_moment_targets
    {g : ℝ → ℝ → ℝ} {a b B : ℝ}
    (profile : ProfileCertificate (-(interpolatedVelocity exactSlopes) 10 / 10))
    (hQ : MixedMoment.MomentIntegralBounds)
    (hC : ∀ x ∈ Ioo 0 10, MixedMoment.coefficientMajorant x ≤
      (MixedMoment.canonicalMomentParameters.budget : ℝ))
    (hB : 0 ≤ B) (hB4 : B ≤ 4)
    (hlog : ∀ x ∈ Ioo 0 10, min x (10 - x) * |deriv weight x| ≤ B * weight x)
    (evolution : ∀ s ∈ Icc a b, LocalEvolution g s)
    (slice : ∀ s ∈ Ico a b, SpatialSlice g s) :
    ∀ s ∈ Icc a b,
      energy g s ≤ energy g a * Real.exp (-(1 / 125 : ℝ) * (s - a)) :=
  energy_le_exp_of_amplitude_budget profile
    (MixedMoment.timeMomentCertificate hQ hC) hB hlog hB4
    (by
      change (MixedMoment.canonicalMomentParameters.budget : ℝ) ≤ 160
      norm_num [MixedMoment.canonicalMomentParameters])
    evolution slice (fun s hs ↦ (slice s hs).perturbationAmplitudeBound_of_mixed_weights)

end DeGregorio.Stability.TimeDerivative
