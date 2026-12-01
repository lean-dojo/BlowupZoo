/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# An abstract setting for mild solutions: a heat semigroup, a bilinear term and a dilation

The transfer theorem uses no function space of the Navier–Stokes equations, only a real Hilbert
space with a contraction semigroup `G`, a symmetric bilinear term `K` with `‖K τ‖ ≤ CK τ^(-3/4)` for
`0 < τ ≤ 1` and a dilation `D`. `Breakdown.MildFramework` is this structure, and
`Breakdown.TransferHolds` and `Breakdown.DichotomyHolds` state the transfer theorem and the spectral
dichotomy. `Breakdown.dichotomyHolds` of `NavierStokes.Unforced.Spectral.RealDichotomy` proves the
second, and `Breakdown.transferHolds_of_dichotomy` of `NavierStokes.Unforced.Transfer.Exports`
derives the first from it.

## Motivation

The transfer theorem and the spectral dichotomy do not use the function spaces of the
Navier–Stokes equations. This module fixes the abstract setting in which they are stated: a
Hilbert space with a semigroup, a bilinear term and a dilation. It also states the two theorems
as propositions. All seven headline chains pass through it (question `unforced`).

## The idea

A `MildFramework` is a real Hilbert space `X` with three families of operators. `G t` is a
semigroup of contractions (the heat flow). `K τ` is a symmetric bilinear map with
`‖K τ‖ ≤ CK τ^(-3/4)` for `0 < τ ≤ 1` and `G s (K τ u v) = K (s + τ) u v` (the heat flow applied
to the quadratic term). `D μ` is a dilation with `‖D μ u‖ = μ^(1/4) ‖u‖` that intertwines `G`
and `K` as the scaling of the equations does. A mild solution on `[a, b)` is a continuous curve
with `u t = G (t - a) (u a) + ∫ₐᵗ K (t - s) (u s) (u s) ds`. In the self-similar time
`s = -log (1 - t)` the same equation has the semigroup `S τ = D (e^(-τ)) ∘ G (1 - e^(-τ))` and
the bilinear term `Ks τ u v = D (e^(-τ)) (K (1 - e^(-τ)) u v)`. An orbit is a continuous
solution `w` of that equation on the whole line, not identically zero, with
`w (s + P) = ρ (w s)` for an isometry `ρ` that commutes with `G`, `K` and `D`.

## Main results

The module has definitions only.

* **definition** `Breakdown.MildFramework`: the structure. `G` is a strongly continuous
  semigroup of contractions on `t ≥ 0`. `K` is symmetric, continuous in `τ > 0`, bounded by
  `CK τ^(-3/4)` on `(0, 1]`, and `G s (K τ u v) = K (s + τ) u v`. `D` is multiplicative with
  `‖D μ u‖ = μ^(1/4) ‖u‖`, `D μ ∘ G (μ t) = G t ∘ D μ` and
  `μ D μ (K (μ τ) u v) = K τ (D μ u) (D μ v)`. For `f` in a dense set, `K τ f` is a compact
  operator for every `τ > 0`.
* **definition** `Breakdown.MildFramework.IsMildOn`, `Breakdown.MildFramework.IsMildOnIcc`: `u`
  is continuous on `[a, b)` (on `[a, b]`) and satisfies the integral equation there.
* **definition** `Breakdown.MildFramework.S`, `Breakdown.MildFramework.Ks`: the semigroup and
  the bilinear term in self-similar time.
* **definition** `Breakdown.MildFramework.Commutes`: an isometry `ρ` of `X` commutes with `G`,
  `K` and `D`.
* **definition** `Breakdown.MildFramework.IsOrbit`: `w` is continuous and not identically zero,
  `0 < P`, `w (s + P) = ρ (w s)`, and `w` solves the self-similar integral equation between any
  two times `s' ≤ s`.
* **definition** `Breakdown.TransferHolds`: the proposition of the transfer theorem. For every
  framework, every commuting isometry `ρ`, every orbit `w`, every dense subspace `C'` and every
  `ε > 0` there is a mild solution `u` on `[0, 1)` with `u 0 ∈ C'`, `‖u 0 - w 0‖ < ε` and
  `‖D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C (1 - t)^κ` for some `κ > 0`.
* **definition** `Breakdown.DichotomyHolds`: the proposition of the spectral dichotomy. For
  `0 ≤ b ≤ α < β`, a bounded operator `T₀` with `‖T₀‖ ≤ b` and a compact operator `C` there are
  `α < r₁ < r₂ < β` and an idempotent `Pu` of finite rank that commutes with `T₀ + C`, such
  that `‖(T₀ + C)ⁿ (1 - Pu)‖ ≤ K r₁ⁿ`, `‖Pu x‖ ≤ K r₂⁻ⁿ ‖(T₀ + C)ⁿ (Pu x)‖`, and `T₀ + C` maps
  the range of `Pu` onto itself.

## Relations

The module imports only `NavierStokes.Unforced.Defs`. `NavierStokes.Unforced.Base.Realization`
says what it means to realize the Navier–Stokes equations in a framework.
`Breakdown.dichotomyHolds` of `NavierStokes.Unforced.Spectral.RealDichotomy` proves
`Breakdown.DichotomyHolds`, and `Breakdown.transferHolds_of_dichotomy` of
`NavierStokes.Unforced.Transfer.Exports` derives `Breakdown.TransferHolds` from it.
`Breakdown.breakdownOnSpace_of_exports` of `NavierStokes.Unforced.Uniqueness.Main` takes
`Breakdown.TransferHolds` as a hypothesis. The exponents `-3/4` and `1/4` are fixed in the
structure; the fractional chain uses a copy with another exponent,
`Breakdown.ScaledMildFramework`.

## What stays open

Nothing is proved here. `Breakdown.TransferHolds` and `Breakdown.DichotomyHolds` are
propositions; the modules named under Relations prove them.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- A semigroup `G`, a bilinear term `K` and a dilation `D` on a real Hilbert space `X`. `G` is a
strongly continuous semigroup of contractions, `K` is symmetric with `‖K τ‖ ≤ CK τ^(-3/4)` on
`(0, 1]` and `G s (K τ u v) = K (s + τ) u v`, `D` is multiplicative with `‖D μ u‖ = μ^(1/4) ‖u‖` and
intertwines `G` and `K` as the scaling of the equations does, and `K τ f` is a compact operator for
`f` in a dense set. Mild solutions, orbits and the proposition `Breakdown.TransferHolds` are stated
for such a structure. -/
structure MildFramework (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] where
  G : ℝ → X →L[ℝ] X
  G_zero : G 0 = ContinuousLinearMap.id ℝ X
  G_add : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = (G s).comp (G t)
  G_norm : ∀ t, 0 ≤ t → ‖G t‖ ≤ 1
  G_cont : ∀ x, ContinuousOn (fun t => G t x) (Ici 0)
  K : ℝ → X →L[ℝ] X →L[ℝ] X
  K_symm : ∀ τ u v, K τ u v = K τ v u
  CK : ℝ
  K_bound : ∀ τ, 0 < τ → τ ≤ 1 → ‖K τ‖ ≤ CK * τ ^ (-(3 / 4 : ℝ))
  K_cont : ∀ u v, ContinuousOn (fun τ => K τ u v) (Ioi 0)
  K_shift : ∀ s τ, 0 ≤ s → 0 < τ → ∀ u v, G s (K τ u v) = K (s + τ) u v
  D : ℝ → X →L[ℝ] X
  D_norm : ∀ μ, 0 < μ → ∀ u, ‖D μ u‖ = μ ^ (1 / 4 : ℝ) * ‖u‖
  D_one : D 1 = ContinuousLinearMap.id ℝ X
  D_mul : ∀ μ ν, 0 < μ → 0 < ν → D (μ * ν) = (D μ).comp (D ν)
  D_cont : ∀ u, ContinuousOn (fun μ => D μ u) (Ioi 0)
  D_G : ∀ μ t, 0 < μ → 0 ≤ t → (D μ).comp (G (μ * t)) = (G t).comp (D μ)
  D_K : ∀ μ τ, 0 < μ → 0 < τ → ∀ u v, μ • D μ (K (μ * τ) u v) = K τ (D μ u) (D μ v)
  compact : ∃ S : Set X, Dense S ∧ ∀ f ∈ S, ∀ τ, 0 < τ → IsCompactOperator (K τ f)

namespace MildFramework

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable (F : MildFramework X)

/-- The curve `u` is a mild solution of the framework on `[a, b)`. It is continuous on `[a, b)`, and
for every `t` there `s ↦ K (t - s) (u s) (u s)` is integrable on `[a, t]` and
`u t = G (t - a) (u a) + ∫ s in a..t, K (t - s) (u s) (u s)`. `Breakdown.TransferHolds` asks for
such a solution on `[0, 1)`. -/
def IsMildOn (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Ico a b) ∧
    ∀ t ∈ Ico a b, IntervalIntegrable (fun s => F.K (t - s) (u s) (u s)) volume a t ∧
      u t = F.G (t - a) (u a) + ∫ s in a..t, F.K (t - s) (u s) (u s)

def IsMildOnIcc (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => F.K (t - s) (u s) (u s)) volume a t ∧
      u t = F.G (t - a) (u a) + ∫ s in a..t, F.K (t - s) (u s) (u s)

def S (τ : ℝ) : X →L[ℝ] X := (F.D (exp (-τ))).comp (F.G (1 - exp (-τ)))

def Ks (τ : ℝ) (u v : X) : X := F.D (exp (-τ)) (F.K (1 - exp (-τ)) u v)

/-- The property that an isometry `ρ` of `X` commutes with `G`, `K` and `D` of the framework. That
is, `ρ (G t x) = G t (ρ x)`, `ρ (K τ u v) = K τ (ρ u) (ρ v)` and `ρ (D μ x) = D μ (ρ x)`. -/
structure Commutes (ρ : X ≃ₗᵢ[ℝ] X) : Prop where
  comm_G : ∀ t x, ρ (F.G t x) = F.G t (ρ x)
  comm_K : ∀ τ u v, ρ (F.K τ u v) = F.K τ (ρ u) (ρ v)
  comm_D : ∀ μ x, ρ (F.D μ x) = F.D μ (ρ x)

/-- The curve `w` is an orbit of period `P`: a solution in self-similar time with
`w (s + P) = ρ (w s)`. It is continuous and not identically zero, `0 < P`, and for any two times
`s' ≤ s` it satisfies `w s = S (s - s') (w s') + ∫ σ in s'..s, Ks (s - σ) (w σ) (w σ)`, with an
integrable integrand. `Breakdown.TransferHolds` starts from an orbit, and
`Breakdown.ProfileOrbitHolds` is the proposition that a profile gives one. -/
structure IsOrbit (ρ : X ≃ₗᵢ[ℝ] X) (w : ℝ → X) (P : ℝ) : Prop where
  cont : Continuous w
  nonzero : ∃ s, w s ≠ 0
  pos : 0 < P
  periodic : ∀ s, w (s + P) = ρ (w s)
  flow : ∀ s' s, s' ≤ s →
    IntervalIntegrable (fun σ => F.Ks (s - σ) (w σ) (w σ)) volume s' s ∧
      w s = F.S (s - s') (w s') + ∫ σ in s'..s, F.Ks (s - σ) (w σ) (w σ)

end MildFramework

/-- The transfer theorem as a proposition: near every orbit there is a mild solution that converges
to it in self-similar variables. For every framework, every isometry `ρ` that commutes with it,
every orbit `w`, every dense subspace `C'` and every `ε > 0` there is a mild solution `u` on
`[0, 1)` with `u 0 ∈ C'`, `‖u 0 - w 0‖ < ε` and `‖D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C (1 - t)^κ`
for some `C` and `κ > 0`. `Breakdown.transferHolds_of_dichotomy` of
`NavierStokes.Unforced.Transfer.Exports` proves it from `Breakdown.DichotomyHolds`. -/
def TransferHolds : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P →
    ∀ (C' : Submodule ℝ X), Dense (C' : Set X) → ∀ ε : ℝ, 0 < ε →
    ∃ u : ℝ → X, u 0 ∈ C' ∧ ‖u 0 - w 0‖ < ε ∧ F.IsMildOn u 0 1 ∧
      ∃ C κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico (0 : ℝ) 1,
        ‖F.D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C * (1 - t) ^ κ

/-- The spectral dichotomy as a proposition, for a bounded operator `T₀` plus a compact operator
`C`. On a real Hilbert space, for `0 ≤ b ≤ α < β` and `‖T₀‖ ≤ b` there are `α < r₁ < r₂ < β`,
`K > 0` and an idempotent `Pu` of finite rank that commutes with `T₀ + C`, such that
`‖(T₀ + C)ⁿ (1 - Pu)‖ ≤ K r₁ⁿ`, `‖Pu x‖ ≤ K r₂⁻ⁿ ‖(T₀ + C)ⁿ (Pu x)‖`, and `T₀ + C` maps the range of
`Pu` onto itself. `Breakdown.dichotomyHolds` of `NavierStokes.Unforced.Spectral.RealDichotomy`
proves it. -/
def DichotomyHolds : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (T₀ C : X →L[ℝ] X) (b α β : ℝ), 0 ≤ b → b ≤ α → α < β → ‖T₀‖ ≤ b → IsCompactOperator C →
    ∃ (r₁ r₂ K : ℝ) (Pu : X →L[ℝ] X),
      α < r₁ ∧ r₁ < r₂ ∧ r₂ < β ∧ 0 < K ∧
      Pu * Pu = Pu ∧ Pu * (T₀ + C) = (T₀ + C) * Pu ∧
      FiniteDimensional ℝ (LinearMap.range (Pu : X →ₗ[ℝ] X)) ∧
      (∀ n : ℕ, ‖(T₀ + C) ^ n * (1 - Pu)‖ ≤ K * r₁ ^ n) ∧
      (∀ n : ℕ, ∀ x, ‖Pu x‖ ≤ K * r₂⁻¹ ^ n * ‖((T₀ + C) ^ n) (Pu x)‖) ∧
      (∀ y ∈ LinearMap.range (Pu : X →ₗ[ℝ] X),
        ∃ x ∈ LinearMap.range (Pu : X →ₗ[ℝ] X), (T₀ + C) x = y)

end Breakdown
