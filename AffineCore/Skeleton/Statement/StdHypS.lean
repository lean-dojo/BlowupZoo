/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.StageAnalysis
public import AffineCore.Design.Statement.Profiles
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
# Standing hypotheses on a skeleton

We define `StdHypS`, the hypotheses that the proof of Theorem A and the cascade assume about one
skeleton readout: the windows, the design and the profile bounds are in range, `ε` is small and the
readout satisfies the facts of Lemma S.
-/

public section

noncomputable section

namespace AffineCore

/-- Standing hypotheses on the skeleton readout `S`: valid windows, an admissible design compatible
with them, profile bounds `B` for the design, `0 < ε ≤ min(1/4, s*, Ctl)`, an admissible order
sequence `k`, and the facts of Lemma S for `S`. -/
structure StdHypS (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) : Prop where

  /-- The windows are in their range. -/
  valid : W.Valid

  /-- The design is admissible. -/
  admissible : P.Admissible

  /-- The design and the windows are compatible. -/
  compatible : P.Compatible W

  /-- `B` bounds every derivative of the design profiles. -/
  holds : B.Holds P

  /-- The error size is positive. -/
  eps_pos : 0 < ε

  /-- The error size is at most `1/4`, the first-stage tilt `s*` and the tail letter `Ctl`. -/
  eps_le : ε ≤ min (min (1 / 4) P.sStar) W.Ctl

  /-- The number of controlled derivatives of each stage is admissible. -/
  kAdmissible : KAdmissible P k

  /-- The readout satisfies the facts of Lemma S. -/
  facts : StageAnalysis.ReadoutFacts W P ε N1 k S

end AffineCore
