/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Hypotheses

public import AffineCore.Design.Statement.Datum
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# Theorem 1, with and without the staircase

We state Theorem 1 of Alpöge–Buckmaster in the definitions of the library.
`StaircaseBlowupStatement` is the form that the assembly proves: for every amplitude `A₀ ≥ 1` and
every radial cutoff `χ₀` there are a finite time `T`, a staircase and a classical solution of the
forced Boussinesq system from the datum `thetaIn A₀ χ₀` at rest whose temperature gradient becomes
unbounded as `t → T`, with a smooth compactly supported force and uniqueness among Lipschitz
solutions.

`BlowupStatement` drops the staircase and its two clauses. It is the form that
`External.ForcedBoussinesqBlowup.proof` restates in the vocabulary of the published statement.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

/-- Theorem 1 with the internal staircase. For every `A₀ ≥ 1` and every radial cutoff `χ₀` there are
`T > 0`, a staircase `S` and a classical solution `(θ, p, u)` of the forced Boussinesq system with
buoyancy constant `1` on `[0, T)` from `θ(0) = thetaIn A₀ χ₀` and `u(0) = 0`. The solution and its
forces are odd, the forces are smooth, and the temperature, vorticity and forces vanish outside a
fixed ball. The velocity is the Biot-Savart velocity of its vorticity and `p(t, 0) = 0`. The
gradient of `θ(τ)` reaches `A_{S(τ)} / 2` somewhere, these amplitudes tend to infinity, and
`sup |∇θ(τ)|` tends to infinity as `τ → T` while `θ` stays bounded and the vorticity is unbounded.
The solution is unique among solutions of the Lipschitz class with the same forces and data on every
`[0, T']` with `T' < T`. -/
@[expose] def StaircaseBlowupStatement : Prop :=
  ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ χ₀ : R2 → ℝ, IsRadialCutoff χ₀ →
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T)
    (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq 1 T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
    (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass 1 T' θ u fθ fu) ∧
    HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
    θ 0 = thetaIn A₀ χ₀ ∧ u 0 = uIn ∧
    SmoothForce T (fun z ↦ fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) ∧
    (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
        θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) ∧
    (∀ t ∈ Ico 0 T, Differentiable ℝ (newtonPotential (curl2 (u t))) ∧
        ∀ x : R2, u t x = biotSavart (curl2 (u t)) x) ∧
    (∀ t ∈ Ico 0 T, p t 0 = 0) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, gradSize (θ τ) x ≥ S.A (S.stage τ) / 2) ∧
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] T) atTop ∧
    (∀ M : ℝ, ∀ᶠ τ in 𝓝[<] T, ∃ x, gradSize (θ τ) x ≥ M) ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
    (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
    (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass 1 T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t)

/-- Theorem 1 without the staircase: `StaircaseBlowupStatement` without the staircase `S` and its
two clauses on the amplitudes `A_{S(τ)}`. It has the seventeen clauses of the published statement
`External.ForcedBoussinesqBlowup`, written with the definitions of the library. -/
@[expose] def BlowupStatement : Prop :=
  ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ χ₀ : R2 → ℝ, IsRadialCutoff χ₀ →
  ∃ (T : ℝ) (_ : 0 < T) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq 1 T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
    (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass 1 T' θ u fθ fu) ∧
    HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
    θ 0 = thetaIn A₀ χ₀ ∧ u 0 = uIn ∧
    SmoothForce T (fun z ↦ fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) ∧
    (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
        θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) ∧
    (∀ t ∈ Ico 0 T, Differentiable ℝ (newtonPotential (curl2 (u t))) ∧
        ∀ x : R2, u t x = biotSavart (curl2 (u t)) x) ∧
    (∀ t ∈ Ico 0 T, p t 0 = 0) ∧
    (∀ M : ℝ, ∀ᶠ τ in 𝓝[<] T, ∃ x, gradSize (θ τ) x ≥ M) ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
    (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
    (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass 1 T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t)

end AffineCore
