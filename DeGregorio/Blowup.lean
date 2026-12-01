/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Outline
public import DeGregorio.Dynamics.Classical.Smoothness
public import DeGregorio.Dynamics.Classical.Uniqueness

/-!
# Uniqueness and smoothness of the blowup solution

`DeGregorio.Outline` constructs smooth compact initial data and a global normalized trajectory
whose physical reconstruction blows up in finite time. This module proves uniqueness and joint
smoothness for that same solution.

## How it works

The proof of `DeGregorio.blowup_unique` starts from `DeGregorio.blowup` and its initial trace.
The bound `LocalInitialization.forwardRate_le` supplies the common normalization rate needed
by the three regularity and uniqueness steps.

1. `LocalInitialization.physical_isClassicalSolutionFrom`
   (`DeGregorio.Dynamics.Classical.Uniqueness`) gives a normalized classical solution from the
   datum: jointly `C¹` vorticity up to time zero, the equation at positive times, the Hilbert
   relation, and a common compact support interval on every shorter time interval.
2. `LocalInitialization.physical_contDiff_vorticity` and
   `LocalInitialization.physical_contDiffOn` (`DeGregorio.Dynamics.Classical.Smoothness`) give
   smooth vorticity slices and joint smoothness of both physical fields. The velocity slices are
   smooth by LeanPDE's `IsClassicalSolutionFrom.contDiff_velocity`.
3. LeanPDE's `IsClassicalSolutionFrom.eq_of_min` identifies any other normalized classical
   solution from the same datum with this one on their common lifetime.

## Main results

* `DeGregorio.blowup_unique`: finite-time blowup with uniqueness among normalized classical
  solutions with locally uniform compact support, and joint smoothness on `ℝ × [0, T)`.

The existence theorem and the forcing and rate bounds remain available through the public
import of `DeGregorio.Outline`. The Comparator solutions use the same declarations.
-/

public noncomputable section

open MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped ContDiff

namespace DeGregorio.Dynamics

open Profiles Stability Certificates

/-- Theorem 1 for *the* solution. For a datum `p.datum` and its physical fields, the conclusions
include all those of `DeGregorio.blowup`, and add uniqueness among normalized classical
solutions with locally uniform compact support and smoothness in space and time on `ℝ × [0, T)`,
`T` the lifetime:

* the physical fields are a classical solution from `p.datum` on `[0, T)`
  (`IsClassicalSolutionFrom`): the vorticity is jointly `C¹` on `ℝ × [0, T)`, the equation holds
  at every positive time, at every time the velocity slice is differentiable with derivative
  the Hilbert transform of the vorticity and vanishes at `x = 0`, and on every `[0, T']` with
  `T' < T` the vorticity vanishes outside one bounded interval;
* every classical solution from `p.datum` in this sense, on any interval `[0, T')`, has the same
  vorticity and velocity at every point of `ℝ × [0, min T T')`;
* the vorticity and velocity slices at every time of `[0, T)` are `C^∞`, and the vorticity and
  velocity are jointly `C^∞` on `ℝ × [0, T)`, with one-sided time derivatives at `t = 0`. -/
theorem _root_.DeGregorio.blowup_unique :
    ∃ (p : LocalInitialization (Certificates.energyThreshold ^ 2))
      (g : GlobalNormalizedH2Trajectory p.datum),
      let data := DynamicRescalingData.ofRates g.forwardRate g.forwardRate
      let fields := EvolvedSpatial.actualFields g.fields.vorticity
      let physical := physicallyReconstructedFields data fields
      (∀ t ∈ Ico 0 p.duration,
        (∀ x, g.fields.vorticity x t = p.fields.vorticity x t) ∧
        (∀ x, g.fields.velocity x t = p.fields.velocity x t) ∧ g.rate t = p.rate t) ∧
      Nonempty (PhysicalStationaryBlowup fields g.forwardRate g.forwardRate
        (Ioo 0 data.lifetime)) ∧
        (fun x ↦ physical.vorticity x 0) = p.datum ∧
        (fun x ↦ physical.velocity x 0) = hilbertPVVelocity p.datum ∧
        ContDiff ℝ ∞ (fun x ↦ physical.vorticity x 0) ∧
        HasCompactSupport (fun x ↦ physical.vorticity x 0) ∧
        (∀ x, ContinuousWithinAt (Function.uncurry physical.vorticity)
          (univ ×ˢ Ici 0) (x, 0)) ∧
        ContDiffOn ℝ 1 (Function.uncurry physical.vorticity) (univ ×ˢ Ico 0 data.lifetime) ∧
        (∀ x, HasDerivWithinAt (physical.vorticity x)
          (deriv (fun y ↦ physical.velocity y 0) x * p.datum x -
            physical.velocity x 0 * deriv p.datum x) (Ici 0) 0) ∧
        IsClassicalSolutionFrom p.datum data.lifetime physical ∧
        (∀ (T' : ℝ) (other : Fields), IsClassicalSolutionFrom p.datum T' other →
          ∀ t ∈ Ico 0 (min data.lifetime T'), ∀ x,
            other.vorticity x t = physical.vorticity x t ∧
              other.velocity x t = physical.velocity x t) ∧
        (∀ t ∈ Ico 0 data.lifetime, ContDiff ℝ ∞ (fun x ↦ physical.vorticity x t) ∧
          ContDiff ℝ ∞ (fun x ↦ physical.velocity x t)) ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ physical.vorticity q.1 q.2)
          (univ ×ˢ Ico 0 data.lifetime) ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ physical.velocity q.1 q.2)
          (univ ×ˢ Ico 0 data.lifetime) := by
  obtain ⟨p, g, hagree, hblowup, hw, hu, hsmooth, hcompact, htrace, hC1, hinitial⟩ :=
    DeGregorio.blowup
  have hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -(67 / 100) := fun _ hτ ↦
    p.forwardRate_le g hτ
  have hclass := p.physical_isClassicalSolutionFrom g (by norm_num) hrate
  have hsmoothSlice (t : ℝ) (ht : t ∈ Ico 0 (DynamicRescalingData.ofRates g.forwardRate
      g.forwardRate).lifetime) := p.physical_contDiff_vorticity g (by norm_num) hrate ht
  obtain ⟨hjointVorticity, hjointVelocity⟩ := p.physical_contDiffOn g (by norm_num) hrate
  exact ⟨p, g, hagree, hblowup, hw, hu, hsmooth, hcompact, htrace, hC1, hinitial, hclass,
    fun T' other hother t ht x ↦
      let h := hclass.eq_of_min hother t ht x
      ⟨h.1.symm, h.2.symm⟩,
    fun t ht ↦ ⟨hsmoothSlice t ht, hclass.contDiff_velocity ht (hsmoothSlice t ht)⟩,
    hjointVorticity, hjointVelocity⟩

end DeGregorio.Dynamics
