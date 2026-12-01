/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.JointRegularity
public import DeGregorio.Dynamics.Initialization.ProductionBounds
public import DeGregorio.Stability.TimeDerivative.Trajectory

/-!
# The positive-time local evolution contract

The constructed normalized trajectory supplies joint C² fields, the transport
equation, and both weighted local majorants. The principal-value
velocity and endpoint rate agree locally with these fields and rates, so the
canonical `LocalEvolution` contract follows at every positive local time.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open _root_.DeGregorio
open scoped Topology

namespace DeGregorio.Dynamics

open Stability EvolvedSpatial TimeDerivative Coercivity

local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- The principal-value fields have exactly the same differentiated production
as the constructed fields at every positive local time. -/
theorem LocalInitialization.timeTransportProduction_actualFields_eq
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) (x : ℝ) :
    timeTransportProduction 1 (actualFields p.fields.vorticity)
      (actualRate p.fields.vorticity) (actualRate p.fields.vorticity) x τ =
      timeTransportProduction 1 p.fields p.rate p.rate x τ := by
  have hu : (fun y ↦ (actualFields p.fields.vorticity).velocity y τ) =
      fun y ↦ p.fields.velocity y τ := (p.velocity_eq_hilbertPVVelocity hτ).symm
  have hut : (fun y ↦ deriv ((actualFields p.fields.vorticity).velocity y) τ) =
      fun y ↦ deriv (p.fields.velocity y) τ := by
    funext y
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    exact (congrFun (p.velocity_eq_hilbertPVVelocity hs) y).symm
  have hr : actualRate p.fields.vorticity =ᶠ[𝓝 τ] p.rate := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    exact (p.rate_eq_actualRate hs).symm
  simp only [timeTransportProduction, timeDifferentiatedFields]
  rw [hu, hut, hr.eq_of_nhds, hr.deriv_eq]
  rfl

/-- The full time-energy local evolution contract is derived from the initializer at positive times.
Both weighted majorants are constructed, and
all temporal differentiability is confined to an open positive-time interval. -/
def LocalInitialization.localEvolution
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration) : LocalEvolution p.fields.vorticity τ := by
  let a := τ / 2
  let b := (τ + p.duration) / 2
  have ha : 0 < a := by dsimp [a]; linarith [hτ.1]
  have hb : b < p.duration := by dsimp [b]; linarith [hτ.2]
  have hτa : a < τ := by dsimp [a]; linarith [hτ.1]
  have hτb : τ < b := by dsimp [b]; linarith [hτ.2]
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) p.duration :=
    fun _ hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
  let A₀ := p.exists_time_vorticity_majorant.choose
  have hA₀ := p.exists_time_vorticity_majorant.choose_spec
  let A₁ := (p.exists_time_production_majorant ha hb).choose
  have hA₁ := (p.exists_time_production_majorant ha hb).choose_spec
  have hu : ContDiffOn ℝ 2 (Function.uncurry (actualFields p.fields.vorticity).velocity)
      (univ ×ˢ Ioo (0 : ℝ) p.duration) :=
    p.contDiffOn_two_velocity.congr fun z hz ↦
      (congrFun (p.velocity_eq_hilbertPVVelocity hz.2) z.1).symm
  refine {
    times := Ioo a b
    isOpen := isOpen_Ioo
    mem := ⟨hτa, hτb⟩
    transport := ?_
    vorticity_regular := fun x _ s hs ↦ p.contDiffOn_two_vorticity.contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, hsub hs⟩)
    velocity_regular := fun x _ s hs ↦ hu.contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, hsub hs⟩)
    endpoint_regular := ?_
    measurable := ?_
    production_measurable := ?_
    majorant₀ := A₀
    majorant₁ := A₁
    majorant₀_memLp := hA₀.1
    majorant₁_memLp := hA₁.1
    majorant := ?_
  }
  · intro x s hs
    have hv := p.velocity_eq_hilbertPVVelocity (hsub hs)
    change deriv (p.fields.vorticity x) s +
      (actualRate p.fields.vorticity s * x +
        1 * hilbertPVVelocity (fun y ↦ p.fields.vorticity y s) x) *
        deriv (fun y ↦ p.fields.vorticity y s) x =
      (actualRate p.fields.vorticity s +
        deriv (hilbertPVVelocity (fun y ↦ p.fields.vorticity y s)) x) *
        p.fields.vorticity x s
    rw [← p.rate_eq_actualRate (hsub hs), ← hv]
    exact p.trajectory.solution.transport (hsub hs)
  · intro s hs
    apply (p.hasDerivAt_time_velocity (hsub hs) 10).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (hsub hs).1 (hsub hs).2] with r hr
    exact (congrFun (p.velocity_eq_hilbertPVVelocity hr) 10).symm
  · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    exact (p.memLp_time_vorticity hs).aestronglyMeasurable
  · have hc : Continuous (fun x ↦ timeTransportProduction 1 p.fields p.rate p.rate x τ) :=
      p.continuous_time_production.comp (continuous_id.prodMk
        (continuous_const (y := (⟨τ, hτ⟩ : Ioo (0 : ℝ) p.duration))))
    have he : (fun x ↦ timeTransportProduction 1 (actualFields p.fields.vorticity)
        (actualRate p.fields.vorticity) (actualRate p.fields.vorticity) x τ * √(weight x)) =
        fun x ↦ timeTransportProduction 1 p.fields p.rate p.rate x τ * √(weight x) :=
      funext fun x ↦ congrArg (· * √(weight x)) (p.timeTransportProduction_actualFields_eq hτ x)
    rw [he]
    exact (hc.measurable.mul measurable_weight.sqrt).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro s hs
    refine ⟨hA₀.2 x hx s (hsub hs), ?_⟩
    rw [p.timeTransportProduction_actualFields_eq (hsub hs) x]
    exact hA₁.2 x hx s (Ioo_subset_Icc_self hs)

end DeGregorio.Dynamics
