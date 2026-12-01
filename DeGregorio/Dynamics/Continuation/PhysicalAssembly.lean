/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.GlobalSlices
public import DeGregorio.Dynamics.Continuation.GlobalTraces
public import DeGregorio.Dynamics.Initialization.LocalEvolution
public import DeGregorio.Stability.TimeDerivative.CanonicalPhysicalConvergence

/-!
# Physical stationary blowup from the constructed smooth datum

The global trajectory is jointly right continuous at its initial trace and solves
the rescaled PDE at every positive time. Its continuous normalization rate agrees
with `-u(10)/10` for the principal-value velocity `u` on the forward axis. These
facts supply the initial and boundary hypotheses of
`MixedMoment.Canonical.exists_physical_stationary_blowup_on_Ioo`.

Trapping supplies the spatial slices, and the finite-slab construction supplies
local time-energy evolution for the same trajectory. The inputs are the
fixed-profile certificates and the numerical forcing bound. The resulting physical
solution starts from the smooth compact datum, solves the PDE on the open lifespan,
and converges in both L² norms to one nonzero stationary H¹ profile in the evolving
coordinates.

## Main results

* `LocalInitialization.physical_stationary_blowup`: the physical fields reconstructed from a
  global continuation of the constructed datum form a `PhysicalStationaryBlowup`, start from the
  datum with its principal-value velocity, and are jointly right continuous at `t = 0`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, the last paragraph: the bootstrap, the time-derivative estimate and the
  convergence argument of Section 3.3 give the expanding blowup.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology ContDiff

namespace DeGregorio.GlobalNormalizedH2Trajectory

open DeGregorio.Stability.EvolvedSpatial
open DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

variable {w₀ : ℝ → ℝ} (g : GlobalNormalizedH2Trajectory w₀)

/-- The rate `-u(10)/10` of the principal-value velocity is continuous on
`[0, ∞)`, since it agrees there with the continued rate. -/
private theorem continuousOn_actualRate :
    ContinuousOn (actualRate g.fields.vorticity) (Ici 0) :=
  g.continuousOn_rate.congr fun _ ht ↦ (g.rate_eq_actualRate ht).symm

/-- The canonical clock extension equals the extension of the global
trajectory's common rate. -/
private theorem canonical_forwardRate_eq :
    Canonical.forwardRate g.fields.vorticity = g.forwardRate := by
  funext t
  change actualRate g.fields.vorticity (max 0 t) = g.rate (max t 0)
  rw [max_comm 0 t, ← g.rate_eq_actualRate (le_max_right t 0)]

end DeGregorio.GlobalNormalizedH2Trajectory

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial TimeDerivative Coercivity MixedMoment Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "F₀" => stationaryResidual 1 c₀ c₀ f₀ u₀

/-- A global continuation of the constructed datum has the canonical
time-energy evolution contract `LocalEvolution` at every positive time. -/
private def LocalInitialization.globalLocalEvolution
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) {t : ℝ} (ht : 0 < t) :
    Stability.TimeDerivative.LocalEvolution g.fields.vorticity t :=
  (p.globalSlab g (show 0 < t + 1 by linarith)).localEvolution ⟨ht, lt_add_one t⟩

/-- The stationary limit and the physical blowup: given the profile and refined certificates and
the forcing bound for `f₀`, the physical fields reconstructed from a global continuation `g` of
the constructed datum form a `PhysicalStationaryBlowup` on the open lifespan, start from the
datum with its principal-value velocity, have a smooth compactly supported initial slice, and are
jointly right continuous at `t = 0`. The certificates give the spatial slices and the time-decay
budget, finite slabs give the local time-energy evolution, and the initial and boundary traces
come from `g`. -/
theorem LocalInitialization.physical_stationary_blowup
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) (hε : ε ≤ energyThreshold ^ 2)
    (profile : ProfileCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy) :
    let data := DynamicRescalingData.ofRates g.forwardRate g.forwardRate
    let fields := actualFields g.fields.vorticity
    let physical := physicallyReconstructedFields data fields
    Nonempty (PhysicalStationaryBlowup fields g.forwardRate g.forwardRate
      (Ioo 0 data.lifetime)) ∧
      (fun x ↦ physical.vorticity x 0) = p.datum ∧
      (fun x ↦ physical.velocity x 0) = hilbertPVVelocity p.datum ∧
      ContDiff ℝ ∞ (fun x ↦ physical.vorticity x 0) ∧
      HasCompactSupport (fun x ↦ physical.vorticity x 0) ∧
      ∀ x, ContinuousWithinAt (Function.uncurry physical.vorticity)
        (univ ×ˢ Ici 0) (x, 0) := by
  have hinitial (x : ℝ) :
      ContinuousWithinAt (Function.uncurry g.fields.vorticity) (univ ×ˢ Ici 0) (x, 0) :=
    g.continuousOn_vorticity (x, 0) ⟨mem_univ _, le_rfl⟩
  have hboundary (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (x : ℝ)
      (_ : x ∈ ({0, 10} : Set ℝ)) :
      DifferentiableAt ℝ (Function.uncurry g.fields.vorticity) (x, t) :=
    g.solution.regularity.vorticity_differentiableAt ht
  have hslice (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : SpatialSlice g.fields.vorticity t :=
    p.global_spatialSlice g hε profile.toNonlocalCertificate refinedCert herror ht
  obtain ⟨result, hw, hu, htrace⟩ :=
    Canonical.exists_physical_stationary_blowup_on_Ioo profile hinitial
      (g.continuousOn_actualRate 0 le_rfl) hboundary
      (fun _ ht ↦ p.globalLocalEvolution g ht) hslice
  rw [g.canonical_forwardRate_eq] at result hw hu htrace
  have hdatum : (fun x ↦ g.fields.vorticity x 0) = p.datum := funext g.initial
  have hw₀ := funext fun x ↦ (hw x).trans (g.initial x)
  have hu₀ := funext hu
  rw [hdatum] at hu₀
  refine ⟨result, hw₀, hu₀, ?_, ?_, htrace⟩
  · simpa only [hw₀] using p.smooth
  · simpa only [hw₀] using p.compact

end DeGregorio.Dynamics
