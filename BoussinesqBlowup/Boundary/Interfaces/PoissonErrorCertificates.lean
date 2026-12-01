/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates

/-!
# Localized norms of the Poisson error

## Motivation

The profile does not solve the Poisson equation of the stream function exactly. How is the
size of this error measured in the bound of the velocity that it produces, and which numbers
are assumed? (question `bb-assumed`)

## The idea

Chen and Hou estimate the nonlocal error `u_A(ε̄₁)` of the profile with the localized estimates of
Part II, Lemma 2.3 and Section 4.7: instead of the global norm `‖ε̄₁ φ_elli‖`, the velocity
constants act on the norms of `ε̄₁ φ_elli` over the regions `D_j(x)` of the velocity estimate and
on the Hölder seminorms of `ε̄₁ ψ₁` over the singular regions, which are small away from the origin
and the anisotropic far field (Part II, Figure 4). `PoissonErrorCertificates P A b e` records these
localized norms of `ε̄₁ = FrozenProfile.poissonErrorRemainder` as numbers and tables `e`, for the
regions of the velocity budget `b`, together with the global directional Hölder seminorms of
`ε̄₁ ψ₁` (the localized velocity estimates assume finite global control), the values `aᵢ(ε̄₁)` of
the functionals of the approximation, and the mixed jet `ε̄_xy(0)`, which enter the finite-mode
velocity `U_FM` and the local residual. This is the family of hypotheses on the velocities of
the Poisson error (Part II, Section 4.7 and Supplementary Section 6.4); the global weighted norm
of `ε̄₁` is `ResidualCertificates.poissonNorm`.

## Main results

* `PoissonErrorBudget`: the numbers `holder`, `functional`, `mixed` and the tables `region`,
  `singular`, `holderRegion`, `holderSingular` (definition).
* `PoissonErrorCertificates`: the localized norms of `ε̄₁` are at most these numbers and tables
  (definition; fields `holder`, `region`, `singular`, `holderRegion`, `holderSingular`,
  `functional`, `mixed`).

## Relations

The velocity budget `VelocityBudget` with its regions, and the Poisson error
`FrozenProfile.poissonError` with its remainder `FrozenProfile.poissonErrorRemainder`, are
defined in `Interfaces/Certificates.lean` and `Interfaces/Profile.lean`.

In `Interfaces/Bundle.lean` the structure is the field `NumericalBounds.poissonError`, for the
budget `Budgets.poissonError`. `Stability/PoissonErrorVelocity.lean` combines it with the
localized velocity bounds (`VelocityCertificates.localSup`, `VelocityCertificates.localHolder`) to
bound the velocity remainder of `ε̄₁`; `Interfaces/NonlinearTables.lean` and
`Stability/NonlinearTables.lean` use the budgets in the formulas of the nonlinear tables.

## What stays open

`PoissonErrorCertificates` is a hypothesis: no field is proved here for a profile. The paper
plots bounds of `ε̄₁` (Part II, Figure 4) and prints no values.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

set_option linter.missingDocs true

/-- The budgets of the Poisson-error certificates for the regions of a velocity budget `b`. -/
structure PoissonErrorBudget {A : VelocityApproximation} (b : VelocityBudget A) where
  /-- Bounds of the global seminorms `[ε̄₁ ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)}`. -/
  holder : Fin 2 → ℝ
  /-- Bounds of `‖ε̄₁ φ_elli‖_{L^∞(D_j(x))}`. -/
  region : Fin b.regions → ℝ^2 → ℝ
  /-- Bounds of `max_j γ_j [ε̄₁ ψ₁]_{C^{1/2}_{x_j}(D_S(x))}`. -/
  singular : ℝ^2 → ℝ
  /-- Bounds of `‖ε̄₁ φ_elli‖_{L^∞(D_j(x, z))}`. -/
  holderRegion : Fin b.regions → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `max_j γ_j [ε̄₁ ψ₁]_{C^{1/2}_{x_j}(D_S(x, z))}`. -/
  holderSingular : ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `|aᵢ(ε̄₁)|`. -/
  functional : Fin A.rank → ℝ
  /-- Bound of `|ε̄_xy(0)|`. -/
  mixed : ℝ

/-- The localized norms of the Poisson-error remainder `ε̄₁` of Part II, Section 4.7, for the
regions of the velocity budget `b`: the bounds that the localized velocity estimates
(`VelocityCertificates.localSup`, `VelocityCertificates.localHolder`) need in place of the global
norms. -/
structure PoissonErrorCertificates (P : FrozenProfile) (A : VelocityApproximation)
    (b : VelocityBudget A) (e : PoissonErrorBudget b) : Prop where
  /-- Two numbers bound the Hölder seminorms of exponent `1/2` of `ε̄₁ ψ₁` in the directions `x₁`
  and `x₂` over the upper half-plane. So the control of `ε̄₁` in Part II, Lemma 2.3 is finite; the
  lemma is applied to `ε̄₁` in Part I (5.94). The paper prints no values. -/
  holder : ∀ j : Fin 2, HolderSpace.directionalSeminorm j (1 / 2) upperHalfPlane
    (fun y ↦ P.poissonErrorRemainder y * holderWeight 0 y) ≤ ENNReal.ofReal (e.holder j)
  /-- At every point `x` of the quadrant and for every region `D_j(x)` of the localized sup
  estimate, a table bounds the sup norm of `ε̄₁ φ_elli` on `D_j(x)`. Part II, Lemma 2.3 in the
  localized form of Section 4.7. Part II, Figure 4 plots piecewise bounds of `ε̄₁` in this weight;
  the paper prints no values. -/
  region : ∀ j, ∀ x ∈ quadrant,
    supNormOn (b.region j x) (fun y ↦ P.poissonErrorRemainder y * ellipticWeight y) ≤
      ENNReal.ofReal (e.region j x)
  /-- At every point `x` of the quadrant a table bounds the Hölder control of `ε̄₁ ψ₁` on the
  singular region `D_S(x)`: the larger of the two directional seminorms of exponent `1/2`, weighted
  by `γ₁`, `γ₂`. Part II, Lemma 2.3 in the localized form of Section 4.7. The paper prints no
  values. -/
  singular : ∀ x ∈ quadrant,
    (⨆ j : Fin 2, ENNReal.ofReal (b.gamma j) * HolderSpace.directionalSeminorm j (1 / 2)
      (b.singularRegion x) (fun y ↦ P.poissonErrorRemainder y * holderWeight 0 y)) ≤
      ENNReal.ofReal (e.singular x)
  /-- For every pair of points `x`, `z` of the quadrant and every region `D_j(x, z)` of the
  localized Hölder estimate, a table bounds the sup norm of `ε̄₁ φ_elli` on `D_j(x, z)`. Part II,
  Lemma 2.3 in the localized form of Section 4.7. The paper prints no values. -/
  holderRegion : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant,
    supNormOn (b.holderRegion j x z) (fun y ↦ P.poissonErrorRemainder y * ellipticWeight y) ≤
      ENNReal.ofReal (e.holderRegion j x z)
  /-- For every pair of points `x`, `z` of the quadrant a table bounds the Hölder control of
  `ε̄₁ ψ₁` on the singular region `D_S(x, z)`. Part II, Lemma 2.3 in the localized form of
  Section 4.7. The paper prints no values. -/
  holderSingular : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
    (⨆ j : Fin 2, ENNReal.ofReal (b.gamma j) * HolderSpace.directionalSeminorm j (1 / 2)
      (b.holderSingularRegion x z) (fun y ↦ P.poissonErrorRemainder y * holderWeight 0 y)) ≤
      ENNReal.ofReal (e.holderSingular x z)
  /-- Numbers bound the values `|aᵢ(ε̄₁)|` of the linear functionals of the velocity approximation
  on `ε̄₁`. They enter the finite-mode part of the combined velocity, Part I (5.92a). The paper uses
  fewer than `50` such integrals, Part I, Section 5.8, and prints no values. -/
  functional : ∀ i, |A.functional i P.poissonErrorRemainder| ≤ e.functional i
  /-- A number bounds the mixed second derivative of the Poisson error at the origin:
  `|ε̄_xy(0)| ≤ e`. It is the coefficient of the explicit part `ε̄₂ = ε̄_xy(0) Δ((x y³/6) χ_ε̄)` and
  of its velocity, Part I (5.91) and Part II (C.19). The paper prints no value. -/
  mixed : |mixedDerivAtOrigin P.poissonError| ≤ e.mixed

end Boussinesq.BoundaryBlowup
