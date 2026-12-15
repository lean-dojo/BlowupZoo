/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Velocity
import PDE.FDeriv.Calculus

/-!
# Half-plane stream functions are linear

## Motivation

The modes are finite sums of products of functions of time and spatial states, and so are their
stream functions. Is the stream function of a mode at each time the half-plane stream function of
its vorticity when those of the spatial states are? (step 2 of the outline, the finite-rank
split: the streams of the modes; question `bb-steps`)

## The idea

The conditions of `IsHalfPlaneStream` are linear: the Poisson equation on the open upper
half-plane, the vanishing on the boundary, the oddness in `x₁` and the growth `o(|x|²)`. So stream
pairs add, scale and sum, and the condition sees the vorticity on the open upper half-plane only.

## Main results

* `IsHalfPlaneStream.zero`, `IsHalfPlaneStream.add`, `IsHalfPlaneStream.const_smul`,
  `IsHalfPlaneStream.sub`, `IsHalfPlaneStream.sum`: half-plane stream functions are linear in the
  vorticity, and `IsHalfPlaneStream.congr_vorticity`: they see the vorticity on the open upper
  half-plane only (all stream pairs).

## Relations

`IsHalfPlaneStream` is defined in `Interfaces/Velocity.lean`. The lemmas give the streams of the
modes in `FiniteRank/KernelJets.lean`
(`FiniteRankData.SeparatedSolution.isHalfPlaneStream_solution`, from the separated representation
of `Interfaces/SeparatedModes.lean`), the stream of the finite-rank part in
`Stability/SplitState.lean`, and are used by modules of `Stability/` and of
`EulerBlowup/Boundary/Stability/`.

## What stays open

Nothing.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Section 4.3.
-/

@[expose] public section

open PDE (laplacian_add laplacian_const laplacian_const_smul)
open Asymptotics Filter

namespace Boussinesq.BoundaryBlowup

namespace IsHalfPlaneStream

variable {ω ω' ψ ψ' : ℝ^2 → ℝ}

/-- The zero stream function of the zero vorticity. -/
theorem zero : IsHalfPlaneStream 0 0 where
  contDiffOn := contDiffOn_const
  poisson x _ := by
    change -PDE.laplacian (fun _ : ℝ^2 ↦ (0 : ℝ)) x = 0
    rw [laplacian_const, neg_zero]
  boundary _ := rfl
  odd x _ := by simp
  growth := isLittleO_zero _ _

/-- The sum of two stream pairs is a stream pair. -/
theorem add (h : IsHalfPlaneStream ω ψ) (h' : IsHalfPlaneStream ω' ψ') :
    IsHalfPlaneStream (ω + ω') (ψ + ψ') where
  contDiffOn := h.contDiffOn.add h'.contDiffOn
  poisson x hx := by
    have hU : {y : ℝ^2 | 0 ≤ y 1} ∈ nhds x :=
      mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦ hy.le
    change -PDE.laplacian (fun y ↦ ψ y + ψ' y) x = ω x + ω' x
    rw [laplacian_add _ _ _ (h.contDiffOn.contDiffAt hU) (h'.contDiffOn.contDiffAt hU),
      ← h.poisson x hx, ← h'.poisson x hx]
    ring
  boundary x₁ := by simp [h.boundary x₁, h'.boundary x₁]
  odd x hx := by simp [h.odd x hx, h'.odd x hx]; ring
  growth := h.growth.add h'.growth

/-- A constant multiple of a stream pair is a stream pair. -/
theorem const_smul (c : ℝ) (h : IsHalfPlaneStream ω ψ) :
    IsHalfPlaneStream (c • ω) (c • ψ) where
  contDiffOn := contDiffOn_const.smul h.contDiffOn
  poisson x hx := by
    change -PDE.laplacian (fun y ↦ c * ψ y) x = c * ω x
    rw [laplacian_const_smul, ← h.poisson x hx]
    ring
  boundary x₁ := by simp [h.boundary x₁]
  odd x hx := by simp [h.odd x hx]
  growth := h.growth.const_smul_left c

/-- The difference of two stream pairs is a stream pair. -/
theorem sub (h : IsHalfPlaneStream ω ψ) (h' : IsHalfPlaneStream ω' ψ') :
    IsHalfPlaneStream (ω - ω') (ψ - ψ') := by
  have := h.add (h'.const_smul (-1))
  simpa [sub_eq_add_neg] using this

/-- The half-plane stream function depends only on the vorticity on the open upper half-plane. -/
theorem congr_vorticity (hψ : IsHalfPlaneStream ω ψ) (h : ∀ x ∈ upperHalfPlane, ω' x = ω x) :
    IsHalfPlaneStream ω' ψ where
  contDiffOn := hψ.contDiffOn
  poisson x hx := by rw [h x hx]; exact hψ.poisson x hx
  boundary := hψ.boundary
  odd := hψ.odd
  growth := hψ.growth

/-- A finite sum of stream pairs is a stream pair. -/
theorem sum {ι : Type*} (s : Finset ι) {ω ψ : ι → ℝ^2 → ℝ}
    (h : ∀ i ∈ s, IsHalfPlaneStream (ω i) (ψ i)) :
    IsHalfPlaneStream (∑ i ∈ s, ω i) (∑ i ∈ s, ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end IsHalfPlaneStream

end Boussinesq.BoundaryBlowup
