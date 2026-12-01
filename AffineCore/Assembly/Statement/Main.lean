/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Blowup
public import AffineCore.Skeleton.Statement.StageAnalysis
public import AffineCore.Assembly.Statement.Data
public import AffineCore.Assembly.Statement.Readout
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
# Assembling Theorem 1

`XClassBlowupStatement` is Theorem 1 with one more clause, uniqueness in the class `InXClass` of
locally Lipschitz divergence free fields for the weak formulation `SolvesX`.
`XClassBlowupOfPartsStatement` is the proposition that twenty parts give it: Lemma S, the Theorem A
letters and Theorem A, the cascade, the interface and the thresholds, the design witness, the
profile bounds, the assembled fields, the propositions of Section 7 and uniqueness.
`StaircaseBlowupOfXClassStatement` drops the extra clause. Book chapter 18, "Assembling the
theorem", walks through the parts.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

/-- Theorem 1 with the uniqueness clause in `InXClass`. For every `A₀ ≥ 1` and radial cutoff `χ₀`
there are `T > 0`, a staircase `S` and a classical solution of the forced Boussinesq system from
`θ_in`, `u = 0`, odd in the sense of `InClassP`, with smooth odd forces, whose temperature,
vorticity and forces vanish outside a fixed ball. Its gradient is at least `A_{S(τ)}/2` with
`A_{S(τ)} → ∞` and exceeds every bound as `τ → T`, the temperature stays bounded and the vorticity
does not. The solution is unique among Lipschitz solutions with the same forces and data and, on
every `[0, τ]` with `τ < T`, among `InXClass` solutions of `SolvesX`. -/
@[expose] def XClassBlowupStatement : Prop :=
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
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t) ∧
    (∀ τ : ℝ, 0 < τ → τ < T →
      InXClass τ θ u ∧ SolvesX τ θ u fθ fu (θ 0) (u 0) ∧
      ∀ (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2), InXClass τ ϑ v → SolvesX τ ϑ v fθ fu (θ 0) (u 0) →
        ∀ t ∈ Icc 0 τ, ϑ t = θ t ∧ v t = u t)

/-- The twenty parts of the proof together imply `XClassBlowupStatement`. -/
@[expose] def XClassBlowupOfPartsStatement : Prop :=
  StageAnalysis.Statement → TimeRegularity.LettersForInhabited → TimeRegularity.Statement →
  Cascade.CascadeLemmaClosed → Cascade.LevelStructureStatement → Cascade.MasterKIndependent →
    Cascade.OrderChoiceStatement →
  Interface.DeliveredHypsStatement → Interface.ThresholdExists → Interface.OrderOfChoice →
  DesignParams.DesignForInhabited → ProfileBounds.HoldsInhabited →
  Fields.IsAssembledInhabitedClosed → AssemblyFactsStatement → AssembledDataClassStatement →
    LipschitzClassBelowStatement →
  ReadoutInitialClosed → BlowupReadoutStatement → ClassicalInXClassStatement →
    XClassUniquenessStatement →
    XClassBlowupStatement

/-- `XClassBlowupStatement` implies `StaircaseBlowupStatement`, which lacks only the `InXClass`
clause. -/
@[expose]
def StaircaseBlowupOfXClassStatement : Prop := XClassBlowupStatement → StaircaseBlowupStatement

end Assembly

end AffineCore
