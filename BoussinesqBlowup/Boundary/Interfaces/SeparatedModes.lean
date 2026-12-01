/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates

/-!
# Separated representations of the approximate space-time solutions

## Motivation

The approximate solutions of the modes are functions of space and time. Which structure in time
is assumed of them, so that integrals in time and operations in space can be exchanged without
further analysis? (question `bb-assumed`)

## The idea

The approximate space-time solutions `F̂_m` of the modes (Part I (4.22), Part II, Section 3) are
built from finitely many spatial fields: snapshots in space interpolated piecewise cubically in
time on blocks, stopped at `T_m`, plus analytic corrections with exponential time factors. So
`F̂_m(τ) = ∑_{k < N_m} φ_{m k}(τ) G_{m k}` with scalar time coefficients, and likewise for the
stream functions. The finite-rank part `Ŵ₂` is then a finite combination of the spatial fields
with the Duhamel integrals of the coefficients. The split (4.19), the evolution of its jets at
the origin (Part I, Lemma 4.7) and the bounds (5.88)-(5.89) use this: a linear operation in
space acts on the finitely many fields `G_{m k}`, and the time integrals stay scalar.

## Main results

* `FiniteRankData.SeparatedSolution`: a separated representation of the solutions and of their
  stream functions, with time coefficients that are measurable and bounded on every `[0, T]`,
  differentiable spatial states and `C²` stream functions (definition).
* `FiniteRankData.SeparatedSolution.HasCoefficientDerivatives`: the time regularity of the
  coefficients: each is the integral of its derivative plus one jump at the stopping time, and
  all are differentiable at positive times off a countable set (definition).
* `FiniteRankData.HasSeparatedModes`: the data have a separated representation with `C³` spatial
  states, coefficients with this time regularity, vorticity states whose strain integrands are
  integrable on the quadrant, and half-plane stream functions (definition; one field,
  `exists_separated`).

## Relations

`FiniteRankData.solution` is defined in `Interfaces/FiniteRank.lean`,
`FiniteRankData.solutionStream` in `Interfaces/Certificates.lean`, `IsHalfPlaneStream` in
`Interfaces/Velocity.lean`; `PDE.Analysis.Evolution.HasDerivWithJump` is of PDEAtlas.

In `Interfaces/Bundle.lean`, `HasSeparatedModes` is the field `FiniteRankData.Spec.separated`.
The folder `FiniteRank/` works with a `SeparatedSolution`: `FiniteRank/JetEvolution.lean` and
`FiniteRank/KernelJets.lean` for the jets at the origin, `FiniteRank/NearField.lean` for the
regularity near the origin, `FiniteRank/LocalResidualOperator.lean` for the residual. About
thirty-five modules of `FiniteRank/`, `Stability/` and `EulerBlowup/Boundary/Stability/` use it.

## What stays open

`HasSeparatedModes` is a hypothesis: no representation is constructed here. The papers do not
state it; it is the form of the construction of Part II, Sections 3.2-3.5.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set

set_option linter.missingDocs true

namespace FiniteRankData

variable (D : FiniteRankData)

/-- A separated representation of the approximate solutions and their stream functions:
`F̂_m(τ) = ∑_{k < N_m} φ_{m k}(τ) G_{m k}` and `Ψ̂_m(τ) = ∑_k φ_{m k}(τ) Ψ_{m k}` with locally
bounded measurable time coefficients, differentiable components and `C²` stream functions. -/
structure SeparatedSolution where
  /-- The number of spatial fields of each mode. -/
  size : D.Mode → ℕ
  /-- The time coefficients `φ_{m k}`. -/
  coeff : ∀ m, Fin (size m) → ℝ → ℝ
  /-- The spatial states `G_{m k}`. -/
  field : ∀ m, Fin (size m) → PerturbationState
  /-- The stream functions `Ψ_{m k}`. -/
  stream : ∀ m, Fin (size m) → ℝ^2 → ℝ
  /-- The representation of the approximate solutions. -/
  solution_eq : ∀ m τ, D.solution m τ = ∑ k, coeff m k τ • field m k
  /-- The representation of their stream functions. -/
  solutionStream_eq : ∀ m τ, D.solutionStream m τ = ∑ k, coeff m k τ • stream m k
  /-- The coefficients are a.e. strongly measurable on every `[0, T]`. -/
  aestronglyMeasurable_coeff : ∀ m k T,
    AEStronglyMeasurable (coeff m k) (volume.restrict (Icc 0 T))
  /-- The coefficients are bounded on every `[0, T]`. -/
  bounded_coeff : ∀ m k T, ∃ M, ∀ s ∈ Icc 0 T, |coeff m k s| ≤ M
  /-- The components of the spatial states are differentiable. -/
  differentiable_field : ∀ m k j, Differentiable ℝ ((field m k).component j)
  /-- The stream functions are `C²`. -/
  contDiff_stream : ∀ m k, ContDiff ℝ 2 (stream m k)

namespace SeparatedSolution

variable {D} (R : D.SeparatedSolution)

/-- **Time regularity of the coefficients** of a separated representation: each `φ_{mk}` is the
integral of its derivative plus a jump at the stopping time `T_m`, and at positive times off a
countable set every coefficient is differentiable. The piecewise cubic interpolants in time and
the exponential corrections of Part II, Section 3 have this form. -/
structure HasCoefficientDerivatives : Prop where
  /-- Each coefficient is the integral of its derivative plus a jump at the stopping time. -/
  hasDerivWithJump : ∀ m k, ∃ J,
    PDE.Analysis.Evolution.HasDerivWithJump (R.coeff m k) (deriv (R.coeff m k)) (D.stoppingTime m) J
  /-- At positive times off a countable set every coefficient is differentiable. -/
  differentiableAt : ∃ S : Set ℝ, S.Countable ∧
    ∀ m k τ, 0 < τ → τ ∉ S → DifferentiableAt ℝ (R.coeff m k) τ

end SeparatedSolution

/-- **The modes are separated**: the approximate space-time solutions have a separated
representation whose spatial states are `C³`, whose coefficients are integrals of their
derivatives with one jump at the stopping time and differentiable at positive times off a
countable set, whose vorticity states have integrable strain integrands on the quadrant, and
whose vorticity states have the given half-plane stream functions. -/
structure HasSeparatedModes : Prop where
  /-- There is a separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}` of the approximate
  solutions and of their stream functions such that: the spatial states `G_{mk}` are `C³`; the
  coefficients `φ_{mk}` are integrals of their derivatives with one jump at the stopping time and
  are differentiable at positive times off a countable set; the vorticity states are integrable
  against the strain kernel on the quadrant; and each `Ψ_{mk}` is the half-plane stream function of
  the vorticity state. The papers do not state it. It is the form of the construction of Part II,
  Sections 3.2-3.5, with the formulas (3.33)-(3.34). -/
  exists_separated : ∃ R : D.SeparatedSolution,
    (∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) ∧ R.HasCoefficientDerivatives ∧
      (∀ m k, IntegrableOn (fun y ↦ strainKernel y * (R.field m k).omega y) quadrant) ∧
      ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k)

end FiniteRankData

end Boussinesq.BoundaryBlowup
