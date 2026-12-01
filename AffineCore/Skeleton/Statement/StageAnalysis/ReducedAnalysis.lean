/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Windows
public import AffineCore.Skeleton.Statement.StageAnalysis.SteerModel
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
# Lemma 4.15, the analysis of the reduced steer model

We state the parts of Lemma 4.15 about the reduced model `SteerSystem`. Each part says that for
admissible steer profiles there are a constant `K` and a range `δ₀` such that every steer system
satisfying `ModelHyp` with error `δ ≤ δ₀` obeys an explicit bound up to `K δ`. The parts `C1` to
`C8` cover the first unit of clock, `C10` to `C14` the kick, and the remaining parts give the kick
strength at the landing (`ReducedKickStrengthStatement`), the signs of the landing function at the
two ends of the kick range (`ReducedLandingSignsStatement`), the landed vorticity, length and gain,
and the steer masses. The letters of a stage absorb these constants through `ModelLinks`.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff

namespace AffineCore

namespace StageAnalysis

/-- Lemma 4.15 (C1). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `W ≥ -K δ` in the first unit of clock. -/
@[expose] def ReducedRampVorticityLowerStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → -(K * δ) ≤ M.W τ

/-- Lemma 4.15 (C2). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `χ/χ₁ ≥ 1 - K δ` in the first unit of clock. -/
@[expose] def ReducedRampLengthLowerStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → 1 - K * δ ≤ M.chi τ / M.chi1

/-- Lemma 4.15 (C3). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `W ≤ (1 + K δ) τ + K δ` and `W ≤ 1 + K δ` in the first unit of
clock. -/
@[expose] def ReducedRampVorticityUpperStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
          M.W τ ≤ (1 + K * δ) * τ + K * δ ∧ M.W τ ≤ 1 + K * δ

/-- Lemma 4.15 (C4). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `χ/χ₁ ≤ (1 + K δ)(1 + τ²/2)` and `χ/χ₁ ≤ 3/2 + K δ` in the first
unit of clock. -/
@[expose] def ReducedRampLengthUpperStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
          M.chi τ / M.chi1 ≤ (1 + K * δ) * (1 + τ ^ 2 / 2) ∧ M.chi τ / M.chi1 ≤ 3 / 2 + K * δ

/-- Lemma 4.15 (C5). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `ksteer` between `(1 - K δ)/(1 + τ²/2)²` and `1 + K δ` in the
first unit of clock and at most `1 + K δ` after it. -/
@[expose] def ReducedSteerCoeffBoundsStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        (∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
            M.ksteer τ ≤ 1 + K * δ ∧ (1 - K * δ) / (1 + τ ^ 2 / 2) ^ 2 ≤ M.ksteer τ) ∧
          (∀ τ ∈ Icc 1 M.tauEnd, M.ksteer τ ≤ 1 + K * δ)

/-- Lemma 4.15 (C6). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `v > 0` and `v ≥ (1 - K δ)/(1 + τ)` in the first unit of clock,
and `v(1) ≥ 1/2 - K δ` when the clock reaches `1`. -/
@[expose] def ReducedRampSlopeLowerStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        (∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → 0 < M.v τ ∧ (1 - K * δ) / (1 + τ) ≤ M.v τ) ∧
          (1 ≤ M.tauEnd → 1 / 2 - K * δ ≤ M.v 1)

/-- Lemma 4.15 (C7). For `v̄ > 3/2` there is `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `f - ksteer v̄² < 0` and `v ≤ v̄` in the first unit of clock. -/
@[expose] def ReducedRampSlopeUpperStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar : ℝ), ProfileConditions pr → 3 / 2 < vBar →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        (∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
            M.c4 * (1 - pr.eta τ) / M.chi1 - M.ksteer τ * vBar ^ 2 < 0) ∧
          (∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → M.v τ ≤ vBar)

/-- Lemma 4.15 (C8). For `v̄ > 3/2`, there are `K ≥ 0` and `δ₀ > 0` such that every steer system
that satisfies `ModelHyp` with error `δ ≤ δ₀` and reaches clock `1` gains between `(1 - K δ) I0` and
`(1 + K δ) v̄` in `log P` over the first unit of clock. -/
@[expose] def ReducedRampGainStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar : ℝ), ProfileConditions pr → 3 / 2 < vBar →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ → 1 ≤ M.tauEnd →
        (1 - K * δ) * I0 ≤ M.logP 1 - M.logP 0 ∧ M.logP 1 - M.logP 0 ≤ (1 + K * δ) * vBar

/-- Lemma 4.15 (C10). There is `δ₀ > 0` such that every steer system that satisfies `ModelHyp` with
error `δ ≤ δ₀` has a positive rate of `W` during the kick, so `W` is strictly increasing there. -/
@[expose] def ReducedKickVorticityMonoStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        (∀ τ ∈ Ioo 1 M.tauEnd, 0 < M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ) ∧
          StrictMonoOn M.W (Icc 1 M.tauEnd)

/-- Lemma 4.15 (C11). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has, during the kick, `W ≤ 1 + K δ + (1 + K δ) μ ∫ η₂` with the mass
of `η₂` used so far, and `W ≤ 1 + cLam + K δ`. -/
@[expose] def ReducedKickVorticityUpperStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 1 M.tauEnd,
          M.W τ ≤ 1 + K * δ + (1 + K * δ) * M.mu * (∫ y in (0 : ℝ)..(M.Lm * (τ - 1)), pr.eta2 y) ∧
            M.W τ ≤ 1 + cLam + K * δ

/-- Lemma 4.15 (C12). There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` keeps `χ/χ₁` in `[1 - K δ, 3/2 + K δ]` during the kick. -/
@[expose] def ReducedKickLengthBoundsStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 1 M.tauEnd, 1 - K * δ ≤ M.chi τ / M.chi1 ∧ M.chi τ / M.chi1 ≤ 3 / 2 + K * δ

/-- Lemma 4.15 (C13). For `v̄ > 3/2` and `cV > max(v̄, cLam - 1/2)`, there are `K ≥ 0` and `δ₀ > 0`
such that every steer system that satisfies `ModelHyp` with error `δ ≤ δ₀` has a nonpositive rate of
`v` during the kick, so `v` decreases, with `v ≥ v(1) - μ ∫ η₂ - K δ`,
`|v| ≤ max(v̄, cLam - 1/2) + K δ` and `|v| < cV`. -/
@[expose] def ReducedKickSlopeAntitoneStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar cV : ℝ), ProfileConditions pr → 3 / 2 < vBar →
    max vBar (cLam - 1 / 2) < cV →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        (∀ τ ∈ Ioo 1 M.tauEnd, M.fsteerDip pr τ - M.ksteer τ * M.v τ ^ 2 ≤ 0) ∧
          AntitoneOn M.v (Icc 1 M.tauEnd) ∧
          ∀ τ ∈ Icc 1 M.tauEnd,
            M.v 1 - M.mu * (∫ y in (0 : ℝ)..(M.Lm * (τ - 1)), pr.eta2 y) - K * δ ≤ M.v τ ∧
              |M.v τ| ≤ max vBar (cLam - 1 / 2) + K * δ ∧ |M.v τ| < cV

/-- Lemma 4.15 (C14). For `v̄ > 3/2`, there are `K ≥ 0` and `δ₀ > 0` such that every steer system
that satisfies `ModelHyp` with error `δ ≤ δ₀` keeps `log P` within `K δ` of its value at clock `1`
during the kick. -/
@[expose] def ReducedKickGainStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar : ℝ), ProfileConditions pr → 3 / 2 < vBar →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 1 M.tauEnd, |M.logP τ - M.logP 1| ≤ K * δ

/-- The signs of the landing function. For `3/2 < v̄ < cLam`, there are `K ≥ 0` and `δ₀ > 0` such
that every steer system that satisfies `ModelHyp` with error `δ ≤ δ₀` and runs to the landing has,
with no kick, `v ≥ 1/2 - K δ > 0` at the landing, and with the largest kick `μ = cLam`,
`v ≤ v̄ - cLam + K δ < 0` there. -/
@[expose] def ReducedLandingSignsStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar : ℝ), ProfileConditions pr → 3 / 2 < vBar → vBar < cLam →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ → M.tauEnd = M.steerEnd →
        (M.mu = 0 → 1 / 2 - K * δ ≤ M.v M.steerEnd ∧ 0 < M.v M.steerEnd) ∧
          (M.mu = cLam → M.v M.steerEnd ≤ vBar - cLam + K * δ ∧ M.v M.steerEnd < 0)

/-- The kick window. For `v̄ > 3/2`, there are `K ≥ 0` and `δ₀ > 0` such that every steer system
that satisfies `ModelHyp` with error `δ ≤ δ₀` and lands with `v = 0` at `1 + 1/Λ` has `v(1)` in
`[1/2 - K δ, v̄]`, kick strength `μ = v(1) - ∫₁ ksteer v²`, and `μ` in `[1/2 - K δ, v̄]`. -/
@[expose] def ReducedKickStrengthStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar : ℝ), ProfileConditions pr → 3 / 2 < vBar →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ → M.tauEnd = M.steerEnd → M.v M.steerEnd = 0 →
        (1 / 2 - K * δ ≤ M.v 1 ∧ M.v 1 ≤ vBar) ∧
          M.mu = M.v 1 - (∫ τ in (1 : ℝ)..M.steerEnd, M.ksteer τ * M.v τ ^ 2) ∧
          (1 / 2 - K * δ ≤ M.mu ∧ M.mu ≤ vBar)

/-- The landed vorticity. For `v̄ > 3/2`, there are `K ≥ 0` and `δ₀ > 0` such that every steer
system that satisfies `ModelHyp` with error `δ ≤ δ₀` and lands with `v = 0` has `W` in
`[1/3 - K δ, 1 + v̄ + K δ]` at the landing. -/
@[expose] def ReducedLandedVorticityStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar : ℝ), ProfileConditions pr → 3 / 2 < vBar →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ → M.tauEnd = M.steerEnd → M.v M.steerEnd = 0 →
        1 / 3 - K * δ ≤ M.W M.steerEnd ∧ M.W M.steerEnd ≤ 1 + vBar + K * δ

/-- The covector length in the steer. There are `K ≥ 0` and `δ₀ > 0` such that every steer system
that satisfies `ModelHyp` with error `δ ≤ δ₀` keeps `log χ` in `[-K δ, log(3/2) + K δ]`. -/
@[expose] def ReducedLogLengthStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        ∀ τ ∈ Icc 0 M.tauEnd, -(K * δ) ≤ Real.log (M.chi τ) ∧
          Real.log (M.chi τ) ≤ Real.log (3 / 2) + K * δ

/-- The gain of the steer. For `v̄ > 3/2`, there are `K ≥ 0` and `δ₀ > 0` such that every steer
system that satisfies `ModelHyp` with error `δ ≤ δ₀` has `log P - log P(0)` in `[-K δ, v̄ + K δ]` on
the whole clock interval and at least `I0 - K δ` from clock `1` on. -/
@[expose] def ReducedSteerGainStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam vBar : ℝ), ProfileConditions pr → 3 / 2 < vBar →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        (∀ τ ∈ Icc 0 M.tauEnd,
            -(K * δ) ≤ M.logP τ - M.logP 0 ∧ M.logP τ - M.logP 0 ≤ vBar + K * δ) ∧
          (∀ τ ∈ Icc 1 M.tauEnd, I0 - K * δ ≤ M.logP τ - M.logP 0)

/-- The steer masses. There are `K ≥ 0` and `δ₀ > 0` such that every steer system that satisfies
`ModelHyp` with error `δ ≤ δ₀` has `∫ |ksteer| ≤ 1 + K δ` and `∫ |W| ≤ 1/2 + K δ` over the clock
interval. -/
@[expose] def ReducedSteerMassStatement : Prop :=
  ∀ (pr : SteerProfiles) (cLam : ℝ), ProfileConditions pr →
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp pr cLam δ →
        (∫ τ in (0 : ℝ)..M.tauEnd, |M.ksteer τ|) ≤ 1 + K * δ ∧
          (∫ τ in (0 : ℝ)..M.tauEnd, |M.W τ|) ≤ 1 / 2 + K * δ

end StageAnalysis

end AffineCore
