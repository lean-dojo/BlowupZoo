/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.GlobalExistence
public import DeGregorio.Dynamics.Continuation.TimeTransport
public import DeGregorio.Stability.TimeDerivative.Trajectory

/-!
# Spatial slices on the continued normalized trajectory

The propagated C² spatial traces and the differentiated Hilbert law supply
the spatial contract of the time-energy estimate. The two singular transport
domains follow from the time-vorticity origin traces. Applying this
construction on a finite slab gives a `SpatialSlice` at every positive time
of the global trajectory under the proved trapping bound.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial TimeDerivative Coercivity Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "F₀" => stationaryResidual 1 c₀ c₀ f₀ u₀

/-- The canonical Hilbert primitive has the same time derivative as
the constructed velocity on the open time interval. -/
private theorem LocalInitialization.deriv_actual_velocity
    {ε : ℝ} (p : LocalInitialization ε) {t : ℝ} (ht : t ∈ Ioo 0 p.duration) :
    (fun x ↦ deriv ((actualFields p.fields.vorticity).velocity x) t) =
      fun x ↦ deriv (p.fields.velocity x) t := by
  funext x
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (congrFun (p.velocity_eq_hilbertPVVelocity hs) x).symm

/-- A continued initializer supplies every spatial hypothesis for the
time-energy theorem as soon as its paper energy is below the threshold. -/
private theorem LocalInitialization.spatialSlice
    {ε : ℝ} (p : LocalInitialization ε) {t : ℝ} (ht : t ∈ Ioo 0 p.duration)
    (henergy : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ p.fields.vorticity x t - f₀ x) ≤ Certificates.energyThreshold ^ 2) :
    SpatialSlice p.fields.vorticity t := by
  have hcc := Ioo_subset_Icc_self ht
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical
    (p.trajectory.spatial_vorticity t hcc) (p.hasCompactSupport_vorticity hcc)
  have hu : ContDiff ℝ 1 (hilbertPVVelocity (fun x ↦ p.fields.vorticity x t - f₀ x)) :=
    contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport hK
      ((p.hasCompactSupport_vorticity hcc).sub
        (hasCompactSupport_interpolatedProfile exactSlopes))
  refine ⟨p.spatial_vorticity_two t hcc, (p.trajectory.odd t hcc).1,
    fun _ hx ↦ p.eq_zero_of_ten_le hcc hx, p.contDiff_one_time_vorticity ht,
    p.odd_time_vorticity ht, fun _ hx ↦ p.time_vorticity_eq_zero_of_ten_le ht hx,
    ?_, ?_, p.weightedEnergyIntegrable hcc, henergy, ?_, ?_⟩
  · rw [p.deriv_actual_velocity ht]
    exact p.isHilbertPair_time_vorticity_velocity ht
  · rw [p.deriv_actual_velocity ht]
    exact p.contDiff_one_time_velocity ht
  · exact p.transportIBPDomain_time_vorticity ht
      (contDiff_one_interpolatedVelocity exactSlopes)
      (interpolatedVelocity_zero exactSlopes) (by ring)
  · exact p.transportIBPDomain_time_vorticity ht hu (hilbertPVVelocity_zero _) (by ring)

/-- Finite-slab propagation constructs the global spatial slice at a
positive time from just the energy bound at that time. -/
private theorem LocalInitialization.global_spatialSlice_of_energy
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) {t : ℝ} (ht : 0 < t)
    (henergy : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g.fields.vorticity x t - f₀ x) ≤ Certificates.energyThreshold ^ 2) :
    SpatialSlice g.fields.vorticity t :=
  (p.globalSlab g (show 0 < t + 1 by linarith)).spatialSlice
    ⟨ht, lt_add_one t⟩ henergy

/-- Fixed-profile certificates and trapping give the spatial slice contract
`SpatialSlice` at every positive time of a global continuation. -/
theorem LocalInitialization.global_spatialSlice
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy)
    {t : ℝ} (ht : 0 < t) :
    SpatialSlice g.fields.vorticity t :=
  p.global_spatialSlice_of_energy g ht
    (p.global_weightedEnergySquared_le_threshold g hε nonlocalCert refinedCert herror ht.le)

end DeGregorio.Dynamics
