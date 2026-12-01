/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
public import AffineCore.Gauge.Statement.TimeRegularity.Main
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
# Standing hypotheses with Theorem A

We extend the skeleton hypotheses `StdHypS` by the Theorem A letters and constants and the
time-derivative budgets of Theorem A (`StdHypA`), and then by the nesting of the cores and the
growth of the order sequence (`StdHyp`). These are the hypotheses under which the cascade induction
runs.
-/

public section

noncomputable section

namespace AffineCore

/-- The skeleton hypotheses together with valid Theorem A letters ordered against the windows and
the design, a constant sequence `C` with `C 0 = 1` that is at least `1` and monotone, and the
Theorem A budgets for `S` with these constants. -/
structure StdHypA (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop where

  /-- The standing hypotheses on the skeleton. -/
  skel : StdHypS W P B ε N1 k S

  /-- The Theorem A letters are in their range. -/
  lettersA : A.Valid

  /-- The Theorem A letters are ordered against the windows, the design and `ε`. -/
  orderA : A.Order W P ε

  /-- The constants of Theorem A are at least `1`, start at `C 0 = 1` and increase. -/
  constants : Ladders.IsConstSeq C ∧ C 0 = 1 ∧ Monotone C

  /-- The time-derivative bounds of Theorem A hold for the readout with the constants `C`. -/
  budgets : TimeRegularity.SkeletonControl W A P B N1 k S C

/-- `StdHypA` together with the nesting of the cores and the growth of `k` to infinity. -/
structure StdHyp (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
    (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop where

  /-- The hypotheses with Theorem A. -/
  budg : StdHypA W A C P B ε N1 k S

  /-- `N1` is large enough for the cores of consecutive stages to nest. -/
  nesting : TwoScale.NestingLarge W P N1

  /-- The number of controlled derivatives tends to infinity along the stages. -/
  kTendsto : Filter.Tendsto k Filter.atTop Filter.atTop

end AffineCore
