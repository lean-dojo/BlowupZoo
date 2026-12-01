/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.DecayRate
public import DeGregorio.Stability.TimeDerivative.Trajectory
public import PDE.Analysis.Evolution.Time.ExponentialConvergence

/-!
# Exponential decay of the time vorticity

`deriv_energy_le_of_amplitude` bounds the derivative of the time energy `Y² = ⟨ω_t², φ⟩` along a
trajectory by `Y²' ≤ -2δ Y²` with `δ = decayRate B moment.bound`, the form of (12.1) in the
supplementary material of Chen, Hou and Huang, where they have `δ = 0.15`. The moment interaction
only needs a pointwise bound for the perturbation, `PerturbationAmplitudeBound`, which is a
hypothesis here; `Coercivity.MixedMoment` derives it from the paper energy. The four-term
interaction and its integrability domains, the splittings of the velocity and of the rate, the
differentiated endpoint normalization and the velocity estimate `|u_x| ≤ 36 E` are derived. The
other inputs are the profile and moment certificates and the logarithmic weight bound `B`.

Grönwall then gives exponential decay with rate `2 * decayRate B moment.bound`, which is positive
when `72 B + moment.bound < 456`. The targets `B ≤ 4` and `moment.bound ≤ 160` leave the
half-energy rate `1/250`, hence the energy rate `1/125` of `energy_le_exp_of_amplitude_budget`.

These results are conditional on a trajectory at the paper energy threshold and on the
certificates. They do not construct the trajectory or prove propagation of its assumptions.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.3, the exponential decay of `⟨ω_t², φ⟩` that follows (3.38), and supplementary material,
  Section 12, the estimate (12.1), here with the rate `decayRate B moment.bound` in place of `0.15`,
  and the pointwise bound (12.6) on the perturbation, which comes from (10.6) in Lemma 10.3.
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

/-- A pointwise estimate for the spatial perturbation at the paper threshold.
This is independent of the time-vorticity energy and its decay. -/
def PerturbationAmplitudeBound (g : ℝ → ℝ → ℝ) (k : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 10, |g x t - f₀ x| ≤ k x * Certificates.energyThreshold

variable {g : ℝ → ℝ → ℝ} {t : ℝ}

local notation "q" => (fun x ↦ deriv (g x) t)
local notation "v" => (fun x ↦ Fields.velocity (timeDifferentiatedFields (actualFields g)) x t)
local notation "ω" => (fun x ↦ g x t - f₀ x)
local notation "u" => hilbertPVVelocity ω
local notation "c" => -u 10 / 10

/-- The PDE gives the coercive differential inequality using any
established pointwise amplitude bound for its spatial perturbation.
The four-term interaction, all its integrability domains, and the sharp
velocity estimate are derived; the amplitude bound is the extra input. -/
private theorem deriv_energy_le_of_amplitude
    (profile : ProfileCertificate c₀)
    (moment : TimeMomentCertificate 10 weight derivativeWeight)
    {B : ℝ} (hB : 0 ≤ B)
    (hlog : ∀ x ∈ Ioo 0 10, min x (10 - x) * |deriv weight x| ≤ B * weight x)
    (evolution : LocalEvolution g t) (slice : SpatialSlice g t)
    (hamplitude : PerturbationAmplitudeBound g moment.k t) :
    deriv (energy g) t ≤ -(2 * decayRate B moment.bound) * energy g t := by
  have hE : 0 < Certificates.energyThreshold := by
    norm_num [Certificates.energyThreshold]
  have hgcompact := slice.hasCompactSupport
  obtain ⟨K, hK⟩ :=
    exists_lipschitzWith_sub_canonical (slice.regular.of_le (by norm_num)) hgcompact
  have huC : ContDiff ℝ 1 u :=
    contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport hK
      (hgcompact.sub (hasCompactSupport_interpolatedProfile exactSlopes))
  have hu : ∀ x, HasDerivAt u (deriv u x) x :=
    fun x ↦ (huC.differentiable one_ne_zero x).hasDerivAt
  have hv : ∀ x, HasDerivAt v (deriv v x) x :=
    fun x ↦ (slice.time_velocity_regular.differentiable one_ne_zero x).hasDerivAt
  have hv0 : v 0 = 0 := by
    change deriv (fun s ↦ hilbertPVVelocity (fun y ↦ g y s) 0) t = 0
    simp only [hilbertPVVelocity_zero, deriv_const]
  have hnormal : deriv (actualRate g) t * 10 + v 10 = 0 :=
    boundary_normalization_time_cancellation (by norm_num : (10 : ℝ) ≠ 0)
      (evolution.endpoint_regular t evolution.mem) (Eventually.of_forall fun _ ↦ rfl)
  have henergy := evolution.integrable_energy
  have hωX : IntegrableOn (fun x ↦ deriv ω x ^ 2 * derivativeWeight x) (Ioo 0 10) :=
    integrableOn_deriv_sq_mul_derivativeWeight slice.spatial_energy.derivative
  have hnonneg : 0 ≤ ∫ x in Ioo 0 10, ω x ^ 2 * weight x :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ hx ↦ mul_nonneg (sq_nonneg _) (weight_pos hx).le)
  have hnonnegX : 0 ≤ ∫ x in Ioo 0 10, deriv ω x ^ 2 * derivativeWeight x :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ hx ↦ mul_nonneg (sq_nonneg _) (derivativeWeight_pos hx).le)
  have hbackground := slice.energy_bound
  rw [weightedEnergySquared_eq_weak_energies] at hbackground
  have hN := moment.integrable_interaction slice.time_hilbert
    slice.time_velocity_regular.continuous_deriv_one slice.time_regular slice.time_odd
    slice.time_support hv hv0 hnormal hE
    hK.continuous.aestronglyMeasurable (measurable_deriv ω).aestronglyMeasurable
    hamplitude henergy slice.spatial_energy.vorticity hωX
  have hNbound := moment.integral_interaction_le slice.time_hilbert
    slice.time_velocity_regular.continuous_deriv_one slice.time_regular slice.time_odd
    slice.time_support hv hv0 hnormal hE
    hK.continuous.aestronglyMeasurable (measurable_deriv ω).aestronglyMeasurable
    hamplitude henergy slice.spatial_energy.vorticity hωX (by linarith) (by linarith)
  have hf : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ f₀ x := by
    intro x hx
    exact (contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], hx.2⟩)).differentiableAt (by norm_num)
  have hωdiff : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ ω x :=
    fun x hx ↦ (slice.regular.differentiable (by norm_num) x).sub (hf x hx)
  have hωsplit : (fun x ↦ (actualFields g).vorticity x t) = fun x ↦ f₀ x + ω x := by
    funext x
    dsimp [actualFields]
    cas
  have hsplit : (fun x ↦ timeTransportProduction 1 (actualFields g)
      (actualRate g) (actualRate g) x t) =
      fun x ↦ linearizedTransport 1 (c₀ + c) (c₀ + c)
        (deriv (actualRate g) t) (deriv (actualRate g) t)
        (fun y ↦ f₀ y + ω y) (fun y ↦ u₀ y + u y) q v x := by
    funext x
    unfold timeTransportProduction
    rw [hωsplit, actual_velocity_eq_add slice.regular hgcompact,
      actualRate_eq_add slice.regular hgcompact]
    rfl
  have hactual := evolution.integrable_production
  have hsplit_apply := congrFun hsplit
  simp_rw [hsplit_apply] at hactual
  have hproductionBound := integral_linearizedTransport_add_base_le
    (by norm_num : (0 : ℝ) < 10) hf
    (fun x _ ↦ (contDiff_one_interpolatedVelocity exactSlopes).differentiable one_ne_zero x)
    hωdiff (fun x _ ↦ hu x)
    (fun x _ ↦ (slice.time_regular.differentiable one_ne_zero x).hasDerivAt)
    (fun _ hx ↦ hasDerivAt_weight hx) (fun _ hx ↦ weight_pos hx)
    slice.perturbation_transport hactual hN hNbound
  have hfixed := profile.integral_linearized_le slice.time_regular slice.time_odd
    slice.time_support slice.time_hilbert slice.time_velocity_regular.continuous_deriv_one
    hv hv0 hnormal henergy slice.profile_transport
  have hvelocity := abs_deriv_hilbertPVVelocity_sub_canonical_le
    (slice.regular.of_le (by norm_num)) slice.odd slice.support hE.le
    slice.spatial_energy slice.energy_bound
  have hperturb := integral_perturbation_damping_le_of_velocity_bound («c» := c)
    (by norm_num : (0 : ℝ) < 10) hB (by norm_num [Certificates.energyThreshold] :
      (0 : ℝ) ≤ 36 * Certificates.energyThreshold)
    hu (fun x _ ↦ hvelocity x) (hilbertPVVelocity_zero ω) (by norm_num)
    measurable_weight (fun _ hx ↦ weight_pos hx) hlog henergy
  rw [evolution.hasDerivAt_energy.deriv]
  simp_rw [hsplit_apply]
  have hscalar := congrArg (fun r ↦ r * energy g t)
    (timeEnergyCoefficient_eq B moment.bound)
  dsimp only [energy, timeDifferentiatedFields] at hfixed hproductionBound hperturb hscalar ⊢
  nlinarith only [hproductionBound, hfixed, hperturb, hscalar]

section Decay

variable {a b B : ℝ}
variable (profile : ProfileCertificate c₀)
variable (moment : TimeMomentCertificate 10 weight derivativeWeight)
variable (hB : 0 ≤ B)
variable (hlog : ∀ x ∈ Ioo 0 10,
  min x (10 - x) * |deriv weight x| ≤ B * weight x)

include profile hB hlog in
/-- Exponential decay from the PDE and a separate spatial amplitude estimate. -/
private theorem energy_le_exp_of_amplitude
    (evolution : ∀ s ∈ Icc a b, LocalEvolution g s)
    (slice : ∀ s ∈ Ico a b, SpatialSlice g s)
    (hamplitude : ∀ s ∈ Ico a b, PerturbationAmplitudeBound g moment.k s) :
    ∀ s ∈ Icc a b, energy g s ≤ energy g a *
      Real.exp (-(2 * decayRate B moment.bound) * (s - a)) :=
  Evolution.energy_le_exp_of_differential_inequality
    (fun s hs ↦ (evolution s hs).hasDerivAt_energy.differentiableAt.hasDerivAt)
    (fun s hs ↦ deriv_energy_le_of_amplitude profile moment hB hlog
      (evolution s (Ico_subset_Icc_self hs)) (slice s hs) (hamplitude s hs))

include profile hB hlog in
/-- The spatial targets `B ≤ 4` and `moment.bound ≤ 160` give energy rate `1/125`.
The two target bounds and the amplitude estimate remain explicit inputs. -/
theorem energy_le_exp_of_amplitude_budget
    (hlog_bound : B ≤ 4) (hmoment : moment.bound ≤ 160)
    (evolution : ∀ s ∈ Icc a b, LocalEvolution g s)
    (slice : ∀ s ∈ Ico a b, SpatialSlice g s)
    (hamplitude : ∀ s ∈ Ico a b, PerturbationAmplitudeBound g moment.k s) :
    ∀ s ∈ Icc a b,
      energy g s ≤ energy g a * Real.exp (-(1 / 125 : ℝ) * (s - a)) := by
  intro s hs
  have h := energy_le_exp_of_amplitude profile moment hB hlog evolution slice hamplitude s hs
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (energy_nonneg g a)
  apply Real.exp_le_exp.mpr
  have hmargin : (1 / 250 : ℝ) ≤ decayRate B moment.bound := by
    norm_num [decayRate, Certificates.energyDecay, Certificates.energyThreshold,
      nonlinearTransportConstant]
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hmargin) (sub_nonneg.mpr hs.1)]

end Decay

end DeGregorio.Stability.TimeDerivative
