/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.GlobalExistence
public import DeGregorio.Dynamics.Normalization
public import PDE.Analysis.Calculus.PartialRegularity

/-!
# Initial traces and the global normalization rate

Closed finite slabs give joint continuity on the forward half-line, including
at the constructed initial datum. Extending the rate constantly before zero gives
a continuous rate on the real line for the physical clock. Trapped paper energy
gives the negative rate bound for this same trajectory.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.GlobalNormalizedH2Trajectory

open DeGregorio.Dynamics DeGregorio.Stability.EvolvedSpatial

variable {w₀ : ℝ → ℝ} (g : GlobalNormalizedH2Trajectory w₀)

/-- The global continuation keeps the original initial vorticity exactly. -/
theorem initial (x : ℝ) : g.fields.vorticity x 0 = w₀ x :=
  (g.trajectory 1 (by norm_num)).initial x

/-- The vorticity is jointly continuous on `ℝ × [0, ∞)`, including from the
right at time zero. -/
theorem continuousOn_vorticity :
    ContinuousOn (Function.uncurry g.fields.vorticity) (univ ×ˢ Ici 0) :=
  continuousOn_Ici_of_closed_time_slabs fun T hT ↦ (g.trajectory T hT).continuous_vorticity

/-- The velocity is jointly continuous on `ℝ × [0, ∞)`. -/
theorem continuousOn_velocity :
    ContinuousOn (Function.uncurry g.fields.velocity) (univ ×ˢ Ici 0) :=
  continuousOn_Ici_of_closed_time_slabs fun T hT ↦ (g.trajectory T hT).continuous_velocity

/-- The rate is continuous on the entire forward time axis. -/
theorem continuousOn_rate : ContinuousOn g.rate (Ici 0) := by
  have hu : ContinuousOn (fun t ↦ g.fields.velocity 10 t) (Ici 0) :=
    g.continuousOn_velocity.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨mem_univ _, ht⟩)
  apply (hu.neg.div_const 10).congr
  intro t ht
  exact ((g.trajectory (t + 1) (by linarith [show 0 ≤ t from ht])).endpoint t
    ⟨ht, (lt_add_one t).le⟩)

/-- Every nonnegative velocity slice is exactly the canonical Hilbert
primitive, including the initial slice. -/
theorem velocity_eq_hilbertPVVelocity {t : ℝ} (ht : 0 ≤ t) :
    (fun x ↦ g.fields.velocity x t) = hilbertPVVelocity (fun x ↦ g.fields.vorticity x t) :=
  (g.toSegment (show 0 < t + 1 by linarith)).trajectory.velocity_eq_hilbertPVVelocity
    ⟨ht, lt_add_one t⟩

/-- The trajectory's common rate is the endpoint normalization `-u(10)/10` used
in the canonical energy and decay estimates. -/
theorem rate_eq_actualRate {t : ℝ} (ht : 0 ≤ t) :
    g.rate t = actualRate g.fields.vorticity t := by
  rw [(g.trajectory (t + 1) (by linarith)).endpoint t ⟨ht, (lt_add_one t).le⟩]
  exact congrArg (fun u : ℝ → ℝ ↦ -u 10 / 10) (g.velocity_eq_hilbertPVVelocity ht)

/-- A continuous real-line extension of the forward rate for the scale ODE.
Its values before zero are constant. -/
def forwardRate (t : ℝ) : ℝ := g.rate (max t 0)

/-- The extended rate agrees with the trajectory's rate at all forward times. -/
theorem forwardRate_of_nonneg {t : ℝ} (ht : 0 ≤ t) : g.forwardRate t = g.rate t := by
  simp only [forwardRate, max_eq_left ht]

/-- The extended rate is continuous on the whole real line. -/
theorem continuous_forwardRate : Continuous g.forwardRate :=
  g.continuousOn_rate.comp_continuous (continuous_id.max continuous_const)
    fun t ↦ le_max_right t 0

end DeGregorio.GlobalNormalizedH2Trajectory

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "F₀" => stationaryResidual 1 c₀ c₀ f₀ u₀

/-- The propagated first spatial derivative also has a joint initial right
trace on every global continuation of the smooth datum. -/
theorem LocalInitialization.global_continuousOn_spatial_deriv
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ g.fields.vorticity y q.2) q.1)
      (univ ×ˢ Ici 0) :=
  continuousOn_Ici_of_closed_time_slabs
    (f := fun x t ↦ deriv (fun y ↦ g.fields.vorticity y t) x) fun T hT ↦
    (p.globalSlab g (T := T) hT).continuous_spatial_deriv

/-- Paper energy at a nonnegative time bounds the normalization rate,
using propagated spatial regularity rather than an assumed global C² bound. -/
theorem LocalInitialization.global_rate_le_neg_of_energy
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) {t : ℝ} (ht : 0 ≤ t)
    (henergy : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g.fields.vorticity x t - f₀ x) ≤ Certificates.energyThreshold ^ 2) :
    g.rate t ≤ -67 / 100 := by
  let q := p.globalSlab g (show 0 < t + 1 by linarith)
  have hcc : t ∈ Icc 0 q.duration := ⟨ht, (lt_add_one t).le⟩
  rw [g.rate_eq_actualRate ht]
  exact actualRate_le_neg_of_weightedEnergySquared (q.spatial_vorticity_two t hcc)
    (q.trajectory.odd t hcc).1 (fun _ hx ↦ q.eq_zero_of_ten_le hcc hx)
    (by norm_num [Certificates.energyThreshold]) le_rfl
    (q.weightedEnergyIntegrable hcc) henergy

/-- Trapping gives the uniform negative rate needed by the physical clock
on all nonnegative times, including the original initial slice. -/
theorem LocalInitialization.global_rate_le_neg
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy)
    {t : ℝ} (ht : 0 ≤ t) :
    g.rate t ≤ -67 / 100 :=
  p.global_rate_le_neg_of_energy g ht
    (p.global_weightedEnergySquared_le_threshold g hε nonlocalCert refinedCert herror ht)

end DeGregorio.Dynamics
