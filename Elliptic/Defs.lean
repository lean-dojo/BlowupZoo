/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib

/-!
# Linear elliptic systems in divergence form: the notions of De Giorgi's counterexample

## Motivation

Is every weak solution of a linear elliptic system with bounded measurable coefficients continuous,
as De Giorgi and Nash proved for one equation? This module fixes what the question means: a weak
gradient, a system `div (A ∇u) = 0` with its ellipticity, a weak solution in `W^{1,2}`, the space
`W₀^{1,2}` of a set, a minimizer of the energy, and a map that is unbounded near a point.

## The idea

A map `u : ℝⁿ → ℝᵐ` has the matrix `∇u(x)` for a gradient, which we write as a linear map
`ℝⁿ → ℝᵐ`. The coefficients of a linear system are a bilinear form `A(x)` on such matrices at each
point, and the system is `∫ A(x)(∇u, ∇φ) dx = 0` for every smooth `φ` with compact support. The
form is elliptic in the sense of Legendre when `λ |ξ|² ≤ A(x)(ξ, ξ)` for every matrix `ξ`, with the
Frobenius norm `|ξ|² = ∑ᵢ |ξ eᵢ|²`. De Giorgi's coefficients are
`A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)` with `b(x) = (n - 2) I + n x ⊗ x / |x|²`, and his map is
`u(x) = x |x|^(-γ)`. The definitions here keep the two numbers of `b` and the exponent as
parameters, so that De Giorgi's example is one member of a family, which Podio Guidugli wrote
down in 1977 for `a ≠ 0`.

## Main results

This module proves no theorem. It defines:

* `Elliptic.frob`: the Frobenius pairing `ξ : η` of two matrices.
* `Elliptic.Coeff`, `Elliptic.Legendre`: a coefficient field, and what makes it bilinear,
  measurable, elliptic with constant `λ` and bounded by `Λ`.
* `Elliptic.HasWeakGradient`, `Elliptic.IsWeakSolution`: the weak gradient on an open set and a
  weak solution in `W^{1,2}`.
* `Elliptic.MemH10`, `Elliptic.IsMinimizer`: the space `W₀^{1,2}(U; ℝᵐ)`, as the closure of the
  smooth maps with compact support in `U`, and a minimizer of `∫ A(∇v, ∇v)`: on every open
  subset `U`, among the maps `u + ψ` with `ψ ∈ W₀^{1,2}(U; ℝᵐ)`.
* `Elliptic.UnboundedNear`: no function that agrees with `u` almost everywhere is bounded near
  the point.
* `Elliptic.radial`, `Elliptic.radialGrad`, `Elliptic.weight`, `Elliptic.coeff`: the map
  `x |x|^(-γ)`, its gradient away from the origin, the matrix `a I + c x ⊗ x / |x|²` and the
  coefficients built on it; `Elliptic.DeGiorgi.exponent`: De Giorgi's exponent.

## Relations

`ComparatorChallenges/DeGiorgiCounterexample.lean` repeats these definitions word for word and
states `Elliptic.DeGiorgi.counterexample` with them, so this module imports Mathlib only.
`Elliptic.System` proves the general facts, `Elliptic.WeakGradient` links `HasWeakGradient` to the
weak derivatives of PDEAtlas (`SobolevSpace.HasWeakDerivativeOn` for the components and
`SobolevSpace.VectorValued.HasWeakDerivativeOn` for the map), `Elliptic.Frob` links `outer` and the
pairing with the identity to Mathlib's `InnerProductSpace.rankOne` and `LinearMap.trace`, and
`Elliptic.DeGiorgi.Counterexample` proves the theorem.

## What stays open

The definitions accept every set `Ω`. They are the usual notions when `Ω` is open, and the
headline theorems of the library are for open sets: a set with empty interior carries no test map
but zero, so there the definitions ask for little. The space `W₀^{1,2}(U)` is defined as a closure;
that it is the kernel of the trace on a set with a smooth boundary is not stated.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace Elliptic

/-- `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, in this file only. -/
local notation "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

/-- The Frobenius pairing `ξ : η = ∑ᵢ ⟨ξ eᵢ, η eᵢ⟩` of two `m × n` matrices, written as linear
maps `ℝⁿ → ℝᵐ`. For gradients it is `∇u : ∇v = ∑ᵢⱼ ∂ᵢuʲ ∂ᵢvʲ`. -/
noncomputable def frob {n m : ℕ} (ξ η : (ℝ^n) →L[ℝ] ℝ^m) : ℝ :=
  ∑ i, ⟪ξ (EuclideanSpace.single i 1), η (EuclideanSpace.single i 1)⟫_ℝ

/-- The coefficients of a linear system in divergence form for maps `ℝⁿ → ℝᵐ`: at each point a
function of two matrices, which `Elliptic.Legendre` asks to be bilinear. In indices,
`A x ξ η = ∑ A^{αβ}_{ij}(x) ξ^i_α η^j_β`. -/
abbrev Coeff (n m : ℕ) : Type :=
  (ℝ^n) → ((ℝ^n) →L[ℝ] ℝ^m) → ((ℝ^n) →L[ℝ] ℝ^m) → ℝ

/-- The coefficients `A` are bilinear at every point, measurable, elliptic in the sense of
Legendre with constant `lam`, and bounded by `Lam`:
`lam |ξ|² ≤ A(x)(ξ, ξ)` and `|A(x)(ξ, η)| ≤ Lam |ξ| |η|` for all matrices, with the Frobenius norm.
This is the Legendre condition: it asks the lower bound for all matrices, not only for those of
rank one. -/
structure Legendre {n m : ℕ} (A : Coeff n m) (lam Lam : ℝ) : Prop where
  /-- `A(x)` is additive in its first argument. -/
  add_left : ∀ x ξ₁ ξ₂ η, A x (ξ₁ + ξ₂) η = A x ξ₁ η + A x ξ₂ η
  /-- `A(x)` is homogeneous in its first argument. -/
  smul_left : ∀ x (t : ℝ) ξ η, A x (t • ξ) η = t * A x ξ η
  /-- `A(x)` is additive in its second argument. -/
  add_right : ∀ x ξ η₁ η₂, A x ξ (η₁ + η₂) = A x ξ η₁ + A x ξ η₂
  /-- `A(x)` is homogeneous in its second argument. -/
  smul_right : ∀ x (t : ℝ) ξ η, A x ξ (t • η) = t * A x ξ η
  /-- Every coefficient is a measurable function of the point. -/
  measurable : ∀ ξ η, Measurable fun x ↦ A x ξ η
  /-- Ellipticity: `lam |ξ|² ≤ A(x)(ξ, ξ)`. -/
  lower : ∀ x ξ, lam * frob ξ ξ ≤ A x ξ ξ
  /-- Boundedness: `|A(x)(ξ, η)| ≤ Lam |ξ| |η|`. -/
  upper : ∀ x ξ η, |A x ξ η| ≤ Lam * (√(frob ξ ξ) * √(frob η η))

/-- `G` is the weak gradient of `u` on the open set `Ω`: both are locally integrable on `Ω`, and
`∫_Ω ∂ᵢφ u = -∫_Ω φ G eᵢ` for every smooth `φ` with compact support in `Ω` and every coordinate
direction `eᵢ`. The definition is meant for an open `Ω`: a set with empty interior carries no such
`φ` but zero. -/
structure HasWeakGradient {n m : ℕ} (Ω : Set (ℝ^n)) (u : (ℝ^n) → ℝ^m)
    (G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop where
  /-- `u` is locally integrable on `Ω`. -/
  locallyIntegrable : LocallyIntegrableOn u Ω
  /-- `G` is locally integrable on `Ω`. -/
  locallyIntegrable_gradient : LocallyIntegrableOn G Ω
  /-- Integration by parts against every test function, in every coordinate direction. -/
  integral_eq : ∀ φ : (ℝ^n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin n, ∫ x in Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x =
      -∫ x in Ω, φ x • G x (EuclideanSpace.single i 1)

/-- `u` is a weak solution of the system `div (A ∇u) = 0` on `Ω`, with gradient `G`: `u` is in
`W^{1,2}(Ω; ℝᵐ)` with weak gradient `G`, and `∫_Ω A(x)(G, ∇φ) dx = 0` for every smooth
`φ : ℝⁿ → ℝᵐ` with compact support in `Ω`. The integrand is asked to be integrable, so the
equation is not an equation between default values. -/
structure IsWeakSolution {n m : ℕ} (Ω : Set (ℝ^n)) (A : Coeff n m) (u : (ℝ^n) → ℝ^m)
    (G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop where
  /-- `G` is the weak gradient of `u` on `Ω`. -/
  weakGradient : HasWeakGradient Ω u G
  /-- `u` is square integrable on `Ω`. -/
  memLp : MemLp u 2 (volume.restrict Ω)
  /-- The gradient is square integrable on `Ω`. -/
  memLp_gradient : MemLp G 2 (volume.restrict Ω)
  /-- The integrand of the weak equation is integrable. -/
  integrable : ∀ φ : (ℝ^n) → ℝ^m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    IntegrableOn (fun x ↦ A x (G x) (fderiv ℝ φ x)) Ω
  /-- The weak equation. -/
  equation : ∀ φ : (ℝ^n) → ℝ^m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, A x (G x) (fderiv ℝ φ x) = 0

/-- `ψ` is in `W₀^{1,2}(U; ℝᵐ)` with gradient `H`: both are square integrable on `U`, and they are
the limits in `L²(U)` of smooth maps with compact support in `U` and of their gradients. -/
def MemH10 {n m : ℕ} (U : Set (ℝ^n)) (ψ : (ℝ^n) → ℝ^m) (H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop :=
  MemLp ψ 2 (volume.restrict U) ∧ MemLp H 2 (volume.restrict U) ∧
    ∃ φ : ℕ → (ℝ^n) → ℝ^m,
      (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ U) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ ψ x - φ k x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ H x - fderiv ℝ (φ k) x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- A map with gradient `G` minimizes the energy `∫ A(x)(∇v, ∇v) dx` on `Ω`: on every open
`U ⊆ Ω` the energy of `u` is finite and at most that of `u + ψ`, for every `ψ ∈ W₀^{1,2}(U; ℝᵐ)`
with gradient `H`. With `U = Ω` the competitors are the maps `u + ψ`, which have the boundary
values of `u`, and with `U` compactly inside `Ω` this is a local minimizer in the usual sense. -/
structure IsMinimizer {n m : ℕ} (Ω : Set (ℝ^n)) (A : Coeff n m)
    (G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : Prop where
  /-- The energy density of `u` is integrable. -/
  integrable : IntegrableOn (fun x ↦ A x (G x) (G x)) Ω
  /-- The energy density of `u + ψ` is integrable on `U`. -/
  integrable_add : ∀ U ⊆ Ω, IsOpen U → ∀ ψ H, MemH10 U ψ H →
    IntegrableOn (fun x ↦ A x (G x + H x) (G x + H x)) U
  /-- On `U` the energy of `u` is at most that of `u + ψ`. -/
  le : ∀ U ⊆ Ω, IsOpen U → ∀ ψ H, MemH10 U ψ H →
    ∫ x in U, A x (G x) (G x) ≤ ∫ x in U, A x (G x + H x) (G x + H x)

/-- `u` is essentially unbounded on every ball around `x₀`: no bound holds almost everywhere on
any of them. So no function that agrees with `u` almost everywhere is bounded near `x₀`, and none
is continuous at `x₀`. -/
def UnboundedNear {n m : ℕ} (u : (ℝ^n) → ℝ^m) (x₀ : ℝ^n) : Prop :=
  ∀ ε > 0, ∀ M : ℝ, ¬ ∀ᵐ x ∂volume.restrict (ball x₀ ε), ‖u x‖ ≤ M

/-- The matrix `x ⊗ x`, which sends `h` to `⟨x, h⟩ x`: Mathlib's rank-one operator of `x` and
`x`. -/
noncomputable def outer {n : ℕ} (x : ℝ^n) : (ℝ^n) →L[ℝ] ℝ^n :=
  InnerProductSpace.rankOne ℝ x x

/-- The map `u(x) = x |x|^(-γ)`. -/
noncomputable def radial {n : ℕ} (γ : ℝ) (x : ℝ^n) : ℝ^n :=
  ‖x‖ ^ (-γ) • x

/-- The gradient of `x |x|^(-γ)` away from the origin: `|x|^(-γ) (I - γ x ⊗ x / |x|²)`. -/
noncomputable def radialGrad {n : ℕ} (γ : ℝ) (x : ℝ^n) : (ℝ^n) →L[ℝ] ℝ^n :=
  ‖x‖ ^ (-γ) • (ContinuousLinearMap.id ℝ (ℝ^n) - (γ / ‖x‖ ^ 2) • outer x)

/-- The matrix `b(x) = a I + c x ⊗ x / |x|²`. De Giorgi's is the one with `a = n - 2`, `c = n`. -/
noncomputable def weight {n : ℕ} (a c : ℝ) (x : ℝ^n) : (ℝ^n) →L[ℝ] ℝ^n :=
  a • ContinuousLinearMap.id ℝ (ℝ^n) + (c / ‖x‖ ^ 2) • outer x

/-- The coefficients `A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)` with `b = a I + c x ⊗ x / |x|²`:
those of the functional `∫ |∇u|² + (b : ∇u)²`. De Giorgi's are `coeff (n - 2) n`. -/
noncomputable def coeff {n : ℕ} (a c : ℝ) : Coeff n n :=
  fun x ξ η ↦ frob ξ η + frob (weight a c x) ξ * frob (weight a c x) η

/-- De Giorgi's exponent `γ(n) = (n / 2) (1 - 1 / √((2n - 2)² + 1))`. -/
noncomputable def DeGiorgi.exponent (n : ℕ) : ℝ :=
  n / 2 * (1 - 1 / √((2 * n - 2) ^ 2 + 1))

end Elliptic
