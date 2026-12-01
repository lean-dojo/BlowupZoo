/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Fields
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
# Reading the blowup off the assembly

Theorem 7.6 reads the blowup off the assembled solution. Part (a) bounds the temperature uniformly
by the base bound plus the summable amplitudes `θ*_m`. Part (b) bounds the gradient at the origin
from below by `(1 - ε^2) c_A N_n^β` after the target time of stage `n`, so the gradient becomes
unbounded as `t → T_*`. Part (c) bounds the vorticity at the origin at each landing from below by
`c_W σ_{n-1}`, so the vorticity is unbounded too. `ReadoutInitial` covers the first stage before
its target time, where the gradient at the origin is at least `cos((1 + ε) s_*) A₀`.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

/-- Theorem 7.6(a): the amplitudes `θ*_m` are summable, and the temperature is bounded by the base
bound plus `2 F_0 ∑ θ*_m`, hence bounded on `[0, T_*)`. -/
@[expose] def TemperatureBounded (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (N1 : ℝ)
    (S : SkeletonReadout) (θ : ℝ → R2 → ℝ) : Prop :=
  Summable (fun m : ℕ ↦ thetaStar P N1 W.CTheta (m + 1)) ∧
  (∀ Cχ : ℝ, (∀ y : R2, |P.chi0 y| ≤ Cχ) →
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      |θ t x| ≤ P.A0 / P.N0 * Cχ * (2 * B.FN 0 + 1)
        + 2 * B.FN 0 * ∑' m : ℕ, thetaStar P N1 W.CTheta (m + 1)) ∧
  (∃ M : ℝ, ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, |θ t x| ≤ M)

/-- Theorem 7.6(b): after the target time of stage `n` the gradient at the origin is at least `(1 -
ε^2) c_A N_n^β`, and the gradient exceeds every bound near `T_*`. -/
@[expose]
def GradientBlowup (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (S : SkeletonReadout)
    (θ : ℝ → R2 → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ t ∈ Ico (S.tA n) S.Tstar,
    DifferentiableAt ℝ (θ t) 0 ∧ (1 - ε ^ 2) * W.cA * N P N1 n ^ beta ≤ gradSize (θ t) 0) ∧
  (∀ M : ℝ, ∀ᶠ t in 𝓝[<] S.Tstar, ∃ x : R2, gradSize (θ t) x ≥ M)

/-- Theorem 7.6(c): at the landing of stage `n ≥ 2` the vorticity at the origin is at least `c_W
σ_{n-1}`, and the vorticity is unbounded near `T_*`. -/
@[expose] def VorticityBlowup (W : StageWindows) (S : SkeletonReadout) (u : ℝ → R2 → R2) : Prop :=
  (∀ n : ℕ, 2 ≤ n → DifferentiableAt ℝ (u (S.tB n)) 0 ∧ W.cW * S.sigma (n - 1) ≤
    curl2 (u (S.tB n)) 0) ∧
  (∀ M : ℝ, ∃ᶠ t in 𝓝[<] S.Tstar, ∃ x : R2, |curl2 (u t) x| ≥ M)

/-- Before the target time of the first stage the gradient at the origin is at least `cos((1 + ε)
s_*) A₀`. -/
@[expose]
def ReadoutInitial (P : DesignParams) (ε : ℝ) (S : SkeletonReadout) (θ : ℝ → R2 → ℝ) : Prop :=
  ∀ t ∈ Ico 0 (S.tA 1),
    DifferentiableAt ℝ (θ t) 0 ∧ Real.cos ((1 + ε) * P.sStar) * P.A0 ≤ gradSize (θ t) 0

/-- Theorem 7.6, parts (a), (b) and (c). -/
@[expose]
def BlowupReadout (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ)
    (S : SkeletonReadout) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2) : Prop :=
  TemperatureBounded W P B N1 S θ ∧ GradientBlowup W P ε N1 S θ ∧ VorticityBlowup W S u

/-- The initial gradient bound holds for every assembled solution on a readout satisfying
`StdHypFull`. -/
@[expose] def ReadoutInitialClosed : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), Fields.IsAssembled W P ε N1 k S θ p fθ u fu →
      ReadoutInitial P ε S θ

/-- Part (a) holds for every assembled solution on a readout satisfying `StdHypFull`. -/
@[expose] def TemperatureBoundedStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), Fields.IsAssembled W P ε N1 k S θ p fθ u fu →
      TemperatureBounded W P B N1 S θ

/-- Part (b) holds for every assembled solution on a readout satisfying `StdHypFull`. -/
@[expose] def GradientBlowupStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), Fields.IsAssembled W P ε N1 k S θ p fθ u fu →
      GradientBlowup W P ε N1 S θ

/-- Part (c) holds for every assembled solution on a readout satisfying `StdHypFull`. -/
@[expose] def VorticityBlowupStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), Fields.IsAssembled W P ε N1 k S θ p fθ u fu →
      VorticityBlowup W S u

/-- Theorem 7.6 holds for every assembled solution on a readout satisfying `StdHypFull`. -/
@[expose] def BlowupReadoutStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    ∀ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), Fields.IsAssembled W P ε N1 k S θ p fθ u fu →
      BlowupReadout W P B ε N1 S θ u

end Assembly

end AffineCore
