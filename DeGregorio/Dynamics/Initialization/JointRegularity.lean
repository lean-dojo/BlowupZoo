/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.SecondTime
public import PDE.Analysis.Calculus.PartialRegularity

/-!
# Joint C² regularity at positive times

The constructed spatial derivatives, mixed transport traces, and second time
derivatives are continuous. The partial derivative criterion gives joint C²
regularity of both fields on the open slab.
-/

@[expose] public noncomputable section

open Set PDE.Analysis
open _root_.DeGregorio
open scoped Topology

namespace DeGregorio.Dynamics

/-- The initialized vorticity is jointly C² at positive local times. -/
theorem LocalInitialization.contDiffOn_two_vorticity
    {ε : ℝ} (p : LocalInitialization ε) :
    ContDiffOn ℝ 2 (Function.uncurry p.fields.vorticity)
      (univ ×ˢ Ioo (0 : ℝ) p.duration) := by
  let D : ℝ × ℝ → ℝ := fun z ↦
    p.fields.vorticity z.1 z.2 * deriv (deriv (fun y ↦ p.fields.velocity y z.2)) z.1 -
      (p.rate z.2 * z.1 + p.fields.velocity z.1 z.2) *
        deriv (deriv (fun y ↦ p.fields.vorticity y z.2)) z.1
  have hsub : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) p.duration ⊆
      univ ×ˢ Icc (0 : ℝ) p.duration := prod_mono Subset.rfl Ioo_subset_Icc_self
  have hD : ContinuousOn D (univ ×ˢ Ioo (0 : ℝ) p.duration) :=
    (PDE.Analysis.continuousOn_of_continuous_slab p.continuous_derivative_transport_rhs).mono hsub
  apply PDE.Analysis.contDiffOn_two_of_continuous_second_partials
    (dx := fun z ↦ deriv (fun y ↦ p.fields.vorticity y z.2) z.1)
    (dt := fun z ↦ deriv (p.fields.vorticity z.1) z.2)
    (dxx := fun z ↦ deriv (deriv (fun y ↦ p.fields.vorticity y z.2)) z.1)
    (dxt := D) (dtx := D)
    (dtt := fun z ↦ timeTransportProduction 1 p.fields p.rate p.rate z.1 z.2)
    (isOpen_univ.prod isOpen_Ioo)
    ((PDE.Analysis.continuousOn_of_continuous_slab p.continuous_spatial_second_deriv).mono hsub)
    hD hD (PDE.Analysis.continuousOn_of_continuous_slab p.continuous_time_production)
  · intro z hz
    exact ((p.spatial_vorticity_two z.2 (Ioo_subset_Icc_self hz.2)).differentiable
      two_ne_zero z.1).hasDerivAt
  · intro z hz
    exact (p.trajectory.solution.regularity.vorticity_time_differentiableAt
      (x := z.1) hz.2).hasDerivAt
  · intro z hz
    exact ((p.spatial_vorticity_two z.2 (Ioo_subset_Icc_self hz.2)).differentiable_deriv_two
      z.1).hasDerivAt
  · intro z hz
    exact p.hasDerivAt_time_spatial_deriv z.1 hz.2
  · intro z hz
    exact p.hasDerivAt_spatial_deriv_time z.1 hz.2
  · intro z hz
    exact p.hasDerivAt_time_vorticity hz.2 z.1

/-- The initialized velocity is jointly C² at positive local times.
Its second time derivative is supplied by the logarithmic potential. -/
theorem LocalInitialization.contDiffOn_two_velocity
    {ε : ℝ} (p : LocalInitialization ε) :
    ContDiffOn ℝ 2 (Function.uncurry p.fields.velocity)
      (univ ×ˢ Ioo (0 : ℝ) p.duration) := by
  have hsub : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) p.duration ⊆
      univ ×ˢ Icc (0 : ℝ) p.duration := prod_mono Subset.rfl Ioo_subset_Icc_self
  have hmix : ContinuousOn
      (fun z : ℝ × ℝ ↦ deriv (fun y ↦ deriv (p.fields.velocity y) z.2) z.1)
      (univ ×ˢ Ioo (0 : ℝ) p.duration) :=
    PDE.Analysis.continuousOn_of_continuous_slab p.continuous_spatial_deriv_time_velocity
  apply PDE.Analysis.contDiffOn_two_of_continuous_second_partials
    (dx := fun z ↦ deriv (fun y ↦ p.fields.velocity y z.2) z.1)
    (dt := fun z ↦ deriv (p.fields.velocity z.1) z.2)
    (dxx := fun z ↦ deriv (deriv (fun y ↦ p.fields.velocity y z.2)) z.1)
    (dxt := fun z ↦ deriv (fun y ↦ deriv (p.fields.velocity y) z.2) z.1)
    (dtx := fun z ↦ deriv (fun y ↦ deriv (p.fields.velocity y) z.2) z.1)
    (dtt := fun z ↦ deriv (deriv (p.fields.velocity z.1)) z.2)
    (isOpen_univ.prod isOpen_Ioo)
    ((PDE.Analysis.continuousOn_of_continuous_slab p.continuous_velocity_second_deriv).mono hsub)
    hmix hmix (PDE.Analysis.continuousOn_of_continuous_slab p.continuous_second_time_velocity)
  · intro z hz
    exact ((p.spatial_velocity z.2 (Ioo_subset_Icc_self hz.2)).differentiable
      two_ne_zero z.1).hasDerivAt
  · intro z hz
    exact (p.hasDerivAt_time_velocity hz.2 z.1).differentiableAt.hasDerivAt
  · intro z hz
    exact ((p.spatial_velocity z.2 (Ioo_subset_Icc_self hz.2)).differentiable_deriv_two
      z.1).hasDerivAt
  · intro z hz
    exact p.hasDerivAt_time_velocity_deriv hz.2 z.1
  · intro z hz
    exact ((p.contDiff_one_time_velocity hz.2).differentiable one_ne_zero z.1).hasDerivAt
  · intro z hz
    exact (p.hasDerivAt_second_time_velocity hz.2 z.1).differentiableAt.hasDerivAt

end DeGregorio.Dynamics
