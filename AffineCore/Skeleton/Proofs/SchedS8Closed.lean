/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS2
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS3
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS2c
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
# The gauge facts beyond a threshold

We prove `SchedS8Closed`. For valid windows, an admissible design and `0 < εs ≤ 1/2`, beyond a
threshold on `N1` the gauge `Π_j` of Theorem A dominates the sizes of every stage: the gradient
scales, the clock law windows, the base quantities and the steered rates `X_j = Λ_j Γ_j`. The proof
takes the thresholds of `SchedS1`, `SchedS2`, `SchedS3`, `SchedS5` and of
`ScheduleItemsS2c.sched_S8_of`, and works beyond their maximum.
-/

public section

noncomputable section

namespace AffineCore

/-- Beyond a threshold on `N1`, the gauge facts `SchedS8` hold at every stage for every admissible
`k` and every sequence of gradient scales obeying the clock law. The threshold is the largest of
those of the separation, square root, tilt and log gain facts and of the gauge facts proper. -/
theorem SchedS8Closed.proof : SchedS8Closed := by
  intro W hW P hP εs hε hε2
  obtain ⟨T1, h1⟩ := Skeleton.StageAux.ScheduleItemsS1.sched_S1_of W P hP εs hε hε2
  obtain ⟨T2, h2⟩ := Skeleton.StageAux.ScheduleItemsS2.sched_S2_of W hW P hP εs hε hε2
  obtain ⟨T3, h3⟩ := Skeleton.StageAux.ScheduleItemsS3.sched_S3_of W hW P hP εs hε hε2
  obtain ⟨T5, h5⟩ := Skeleton.StageAux.ScheduleItemsS2.sched_S5_of W P hP εs hε hε2
  obtain ⟨T8, h8⟩ := Skeleton.StageAux.ScheduleItemsS2c.sched_S8_of W hW P hP εs hε hε2
  refine ⟨max (max (max T1 T2) (max T3 T5)) T8, fun N1 hN1 k hk sig m hclk ↦ ?_⟩
  have hN1a : T1 ≤ N1 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN1
  have hN1b : T2 ≤ N1 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN1
  have hN1c : T3 ≤ N1 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN1
  have hN1d : T5 ≤ N1 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN1
  have hN1e : T8 ≤ N1 := (le_max_right _ _).trans hN1
  exact h8 N1 hN1e k hk sig m hclk (h1 N1 hN1a k hk sig m hclk) (h2 N1 hN1b k hk sig m hclk)
    (h3 N1 hN1c k hk sig m hclk) (h5 N1 hN1d k hk sig m hclk)

end AffineCore
