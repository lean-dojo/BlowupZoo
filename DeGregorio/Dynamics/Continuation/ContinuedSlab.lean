/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Basic

public import DeGregorio.Dynamics.Continuation.MixedTraces
public import DeGregorio.Dynamics.Continuation.SpatialRegularity

/-!
# The full analytic contract on every continued closed slab

Transport persistence and the conserved origin slope supply every regularity
field of the initializer contract on an arbitrary finite continued slab.
The initial data and initial energy are those of the initializer, so its
weighted-domain and energy-differentiation theorems apply to every continued
slab.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace _root_.DeGregorio
open scoped Topology Sobolev

namespace DeGregorio.Dynamics

open Profiles Stability

local notation "f₀" => interpolatedProfile exactSlopes

/-- A finite continued slab has the initializer's full analytic contract,
with its original datum and energy, and with the continued fields.
All evolved regularity and origin bounds are proved by transport persistence. -/
def LocalInitialization.continuedSlab {ε : ℝ} (p : LocalInitialization ε)
    (a : NormalizedH2Segment p.datum) {s : ℝ} (hs : s ∈ Ioo 0 a.duration) :
    LocalInitialization ε := by
  classical
  let h := a.trajectory.restriction s hs
  have hinitial : (fun x ↦ a.fields.vorticity x 0) = fun x ↦ p.fields.vorticity x 0 :=
    funext fun x ↦ (h.initial x).trans (p.trajectory.initial x).symm
  have hperturb : (fun x ↦ a.fields.vorticity x 0 - f₀ x) =
      fun x ↦ p.fields.vorticity x 0 - f₀ x :=
    funext fun x ↦ congrArg (fun z ↦ z - f₀ x) (congrFun hinitial x)
  have hreg := a.spatial_regularity_on_Icc p.smooth p.compact hs
  have hw := hreg.1
  have hwxx := hreg.2.1
  have hcoupled := a.coupled_spatial_traces_on_Icc hs
  let B := (a.locally_bounded s hs).choose
  have hB := (a.locally_bounded s hs).choose_spec
  have hgraphs (t : Icc (0 : ℝ) s) := (hB t t.property).1
  let W (t : Icc (0 : ℝ) s) := (hgraphs t).choose
  have hWnorm (t : Icc (0 : ℝ) s) := (hgraphs t).choose_spec.1
  have hWbase (t : Icc (0 : ℝ) s) := (hgraphs t).choose_spec.2
  refine {
    datum := p.datum
    duration := s
    fields := a.fields
    rate := a.rate
    smooth := p.smooth
    compact := p.compact
    odd := p.odd
    support := p.support
    origin_germ := p.origin_germ
    slope := p.slope
    perturbation_slope := p.perturbation_slope
    quotient_memLp := ?_
    trajectory := h
    origin_slope_on_Icc := ?_
    origin_second_jet := fun t ht ↦ (hw t ht).differentiable_deriv_two 0
    origin_deriv_bound := ?_
    continuous_spatial_deriv := hcoupled.2.1
    spatial_vorticity_two := hw
    continuous_spatial_second_deriv := hwxx
    spatial_second_deriv_bound := by
      obtain ⟨C, hC, hb⟩ := hreg.2.2
      exact ⟨C, hC, fun t ht x ↦ hb ⟨t, ht⟩ x⟩
    continuous_velocity_deriv := hcoupled.2.2.1
    spatial_velocity := hcoupled.1
    continuous_velocity_second_deriv := hcoupled.2.2.2
    sobolevGraph := W
    sobolev_representative := ?_
    sobolev_bound := ⟨B, B.coe_nonneg, hWnorm⟩
    initial_domain := ?_
    initial_energy := ?_
  }
  · intro r
    simpa only [show (fun x ↦ (a.fields.vorticity x 0 - f₀ x) / x ^ 2) =
        (fun x ↦ (p.fields.vorticity x 0 - f₀ x) / x ^ 2) from
      funext fun x ↦ congrArg (fun z ↦ (z - f₀ x) / x ^ 2) (congrFun hinitial x)]
      using p.quotient_memLp r
  · intro t ht
    exact (a.origin_slope p.smooth p.compact ⟨ht.1, ht.2.trans_lt hs.2⟩).trans p.slope
  · simpa only [p.slope] using a.exists_origin_deriv_bound p.smooth p.compact hs
  · intro t
    rw [hWbase t]
    exact a.representative t ⟨t.property.1, t.property.2.trans_lt hs.2⟩
  · simpa only [hperturb] using p.initial_domain
  · simpa only [hperturb] using p.initial_energy

end DeGregorio.Dynamics
