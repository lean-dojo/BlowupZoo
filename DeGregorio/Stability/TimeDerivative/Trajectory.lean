/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Profile
public import DeGregorio.Stability.EvolvedSpatial.ResidualPairing
public import DeGregorio.Stability.TimeDerivative.Coercivity.Profile
public import DeGregorio.Stability.TimeDerivative.Coercivity.Velocity
public import DeGregorio.LinearStability.Estimates.MomentCertificate
public import DeGregorio.LinearStability.Estimates.PerturbationDamping

/-!
# The time energy along a Hilbert-velocity trajectory

The velocity is the principal-value primitive of the evolving vorticity and the
rate is its endpoint normalization. `LocalEvolution` holds the hypotheses at one time: the
transport equation on an open time neighborhood, the regularity of the vorticity, the velocity
and the endpoint velocity, and local weighted L² majorants. They give the derivative of the
weighted time-vorticity energy and the integrability of the energy and of its production.

`SpatialSlice` holds the spatial hypotheses on one slice and its time derivative: regularity,
oddness, vanishing on `[10, ∞)`, the Hilbert law of the time-differentiated fields, the paper
energy bound `E² ≤ (1/2000)²`, and separate transport domains for the profile and the
perturbation. With the weight floor `1/650`, oddness and support put the time derivative in
global L². The coercive bound on the energy derivative is in `Decay`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, the energy identity (12.2) for `⟨ω_t², φ⟩`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.TimeDerivative

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles EvolvedSpatial Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The time-vorticity energy, with the canonical singular weight. -/
def energy (g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioo 0 10, deriv (g x) t ^ 2 * weight x

/-- The weighted energy is nonnegative, including when the total integral is zero. -/
theorem energy_nonneg (g : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ energy g t :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ mul_nonneg (sq_nonneg _) (weight_pos hx).le)

/-- Local assumptions for differentiating the time energy. The time
neighborhood and the two majorants may depend on the time under consideration. -/
structure LocalEvolution (g : ℝ → ℝ → ℝ) (t : ℝ) where
  /-- An open neighborhood on which the differentiated PDE can be used. -/
  times : Set ℝ
  /-- The time neighborhood is open, allowing ordinary time derivatives near t. -/
  isOpen : IsOpen times
  /-- The distinguished time t belongs to the evolution neighborhood. -/
  mem : t ∈ times
  /-- On the neighborhood, the actual fields satisfy the rescaled transport equation with
  parameter one and equal rates actualRate g. -/
  transport : SatisfiesRescaledTransportEquationOn 1 (actualFields g)
    (actualRate g) (actualRate g) times
  /-- Vorticity g(x,s) is jointly twice continuously differentiable for 0 < x < 10 and s in the
  neighborhood. -/
  vorticity_regular : ∀ x ∈ Ioo 0 10, ∀ s ∈ times,
    ContDiffAt ℝ 2 (Function.uncurry g) (x, s)
  /-- The actual velocity is jointly twice continuously differentiable for 0 < x < 10 and s in
  the neighborhood. -/
  velocity_regular : ∀ x ∈ Ioo 0 10, ∀ s ∈ times,
    ContDiffAt ℝ 2 (Function.uncurry (actualFields g).velocity) (x, s)
  /-- The actual velocity at the fixed endpoint x = 10 is differentiable in time throughout the
  neighborhood. -/
  endpoint_regular : ∀ s ∈ times, DifferentiableAt ℝ ((actualFields g).velocity 10) s
  /-- Near t, the weighted time derivative ∂t g sqrt(weight) is almost everywhere strongly
  measurable on (0,10). -/
  measurable : ∀ᶠ s in 𝓝 t,
    AEStronglyMeasurable (fun x ↦ deriv (g x) s * √(weight x)) ν
  /-- At t, weighted time-transport production is almost everywhere strongly measurable on
  (0,10). -/
  production_measurable : AEStronglyMeasurable
    (fun x ↦ timeTransportProduction 1 (actualFields g) (actualRate g) (actualRate g) x t *
      √(weight x)) ν
  /-- A local L² majorant for the weighted time vorticity. -/
  majorant₀ : ℝ → ℝ
  /-- A local L² majorant for its weighted production. -/
  majorant₁ : ℝ → ℝ
  /-- The majorant for weighted time vorticity belongs to L² on (0,10). -/
  majorant₀_memLp : MemLp majorant₀ 2 ν
  /-- The majorant for weighted time-transport production belongs to L² on (0,10). -/
  majorant₁_memLp : MemLp majorant₁ 2 ν
  /-- Outside one spatial null set, the two fixed majorants bound weighted time vorticity and
  weighted production at every time in the neighborhood. -/
  majorant : ∀ᵐ x ∂ν, ∀ s ∈ times,
    |deriv (g x) s * √(weight x)| ≤ majorant₀ x ∧
      |timeTransportProduction 1 (actualFields g) (actualRate g) (actualRate g) x s *
        √(weight x)| ≤ majorant₁ x

variable {g : ℝ → ℝ → ℝ} {t : ℝ}

local notation "q" => (fun x ↦ deriv (g x) t)

/-- Endpoint time differentiability also gives differentiability of the rate. -/
theorem LocalEvolution.rate_differentiable (evolution : LocalEvolution g t) :
    ∀ s ∈ evolution.times, DifferentiableAt ℝ (actualRate g) s :=
  fun s hs ↦ ((evolution.endpoint_regular s hs).neg.div_const 10)

/-- The weighted time energy has the derivative supplied by the rescaled PDE. -/
theorem LocalEvolution.hasDerivAt_energy (evolution : LocalEvolution g t) :
    HasDerivAt (energy g)
      (2 * ∫ x in Ioo 0 10, deriv (g x) t *
        timeTransportProduction 1 (actualFields g) (actualRate g) (actualRate g) x t *
          weight x) t := by
  exact hasDerivAt_weighted_time_vorticity_energy_of_rescaledTransport
    evolution.isOpen evolution.mem evolution.transport
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (weight_pos hx).le)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ evolution.vorticity_regular x hx)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ evolution.velocity_regular x hx)
    evolution.rate_differentiable evolution.rate_differentiable evolution.measurable
    evolution.production_measurable evolution.majorant₀_memLp evolution.majorant₁_memLp
    evolution.majorant

/-- The local majorant puts the weighted time vorticity in L² on `(0,10)`. -/
theorem LocalEvolution.memLp_time_vorticity_weighted (evolution : LocalEvolution g t) :
    MemLp (fun x ↦ q x * √(weight x)) 2 ν := by
  apply evolution.majorant₀_memLp.of_le evolution.measurable.self_of_nhds
  filter_upwards [evolution.majorant] with x hx
  exact (hx t evolution.mem).1.trans (le_abs_self _)

/-- The same local majorant supplies finite weighted energy of the time vorticity. -/
theorem LocalEvolution.integrable_energy (evolution : LocalEvolution g t) :
    IntegrableOn (fun x ↦ q x ^ 2 * weight x) (Ioo 0 10) := by
  refine evolution.memLp_time_vorticity_weighted.integrable_sq.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [mul_pow, Real.sq_sqrt (weight_pos hx).le]

/-- The two local majorants also justify the energy-production pairing. -/
theorem LocalEvolution.integrable_production (evolution : LocalEvolution g t) :
    IntegrableOn (fun x ↦ q x *
      timeTransportProduction 1 (actualFields g) (actualRate g) (actualRate g) x t * weight x)
      (Ioo 0 10) := by
  have hp : MemLp (fun x ↦
      timeTransportProduction 1 (actualFields g) (actualRate g) (actualRate g) x t *
        √(weight x)) 2 ν := by
    apply evolution.majorant₁_memLp.of_le evolution.production_measurable
    filter_upwards [evolution.majorant] with x hx
    exact (hx t evolution.mem).2.trans (le_abs_self _)
  refine (evolution.memLp_time_vorticity_weighted.integrable_mul hp).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  calc
    _ = q x * timeTransportProduction 1 (actualFields g) (actualRate g) (actualRate g) x t *
        (√(weight x)) ^ 2 := by cas
    _ = _ := by rw [Real.sq_sqrt (weight_pos hx).le]

/-- Spatial hypotheses on a trajectory slice at the paper energy level.
The Hilbert law here concerns the time-differentiated fields. -/
structure SpatialSlice (g : ℝ → ℝ → ℝ) (t : ℝ) : Prop where
  /-- The vorticity slice x ↦ g(x,t) is twice continuously differentiable on the real line. -/
  regular : ContDiff ℝ 2 (fun x ↦ g x t)
  /-- The vorticity slice is odd in x. -/
  odd : Function.Odd (fun x ↦ g x t)
  /-- The vorticity slice vanishes on the closed right half-line [10, ∞). -/
  support : ∀ x, 10 ≤ x → g x t = 0
  /-- The time-vorticity slice x ↦ ∂t g(x,t) is continuously differentiable on the real line. -/
  time_regular : ContDiff ℝ 1 (fun x ↦ deriv (g x) t)
  /-- The time-vorticity slice is odd in x. -/
  time_odd : Function.Odd (fun x ↦ deriv (g x) t)
  /-- The time-vorticity slice vanishes on [10, ∞). -/
  time_support : ∀ x, 10 ≤ x → deriv (g x) t = 0
  /-- Time vorticity is a Hilbert pair with the spatial derivative of the time derivative of
  actual velocity. -/
  time_hilbert : IsHilbertPair (fun x ↦ deriv (g x) t)
    (deriv (fun x ↦ deriv ((actualFields g).velocity x) t))
  /-- The time derivative of actual velocity is continuously differentiable in space. -/
  time_velocity_regular : ContDiff ℝ 1 (fun x ↦ deriv ((actualFields g).velocity x) t)
  /-- The perturbation from the canonical profile f₀ has integrable weighted energy. -/
  spatial_energy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x t - f₀ x)
  /-- The squared weighted perturbation energy is at most energyThreshold². -/
  energy_bound : weightedEnergySquared originCutoff rightCutoff f₀ (fun x ↦ g x t - f₀ x) ≤
    Certificates.energyThreshold ^ 2
  /-- Time vorticity has the integration-by-parts domain for the canonical profile transport on
  (0,10). -/
  profile_transport : TransportIBPDomain 10 c₀ u₀ (fun x ↦ deriv (g x) t) weight (deriv weight)
  /-- Time vorticity has the integration-by-parts domain for the perturbation Hilbert velocity,
  rescaled by minus its endpoint value divided by ten. -/
  perturbation_transport : TransportIBPDomain 10
    (-hilbertPVVelocity (fun x ↦ g x t - f₀ x) 10 / 10)
    (hilbertPVVelocity (fun x ↦ g x t - f₀ x)) (fun x ↦ deriv (g x) t) weight (deriv weight)

/-- Oddness and the fixed right support give compact support of the slice. -/
theorem SpatialSlice.hasCompactSupport (slice : SpatialSlice g t) :
    HasCompactSupport (fun x ↦ g x t) :=
  hasCompactSupport_of_odd slice.odd slice.support

/-- The time derivative belongs to global L². Its membership is derived
from the local majorant, the certified weight floor, oddness and support. -/
theorem memLp_time_vorticity (evolution : LocalEvolution g t) (slice : SpatialSlice g t) :
    MemLp (fun x ↦ deriv (g x) t) 2 volume :=
  memLp_two_of_odd_supported_weighted_energy (by norm_num : (0 : ℝ) < 1 / 650)
    slice.time_regular.continuous.aestronglyMeasurable slice.time_odd slice.time_support
    ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ hx ↦ TimeCoercivity.one_div_650_le_weight hx) evolution.integrable_energy

end DeGregorio.Stability.TimeDerivative
