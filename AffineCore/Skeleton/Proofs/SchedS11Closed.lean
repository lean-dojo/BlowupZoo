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
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS2b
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
# Geometric decay of the tilt amplitudes beyond a threshold

We prove `SchedS11Closed`. For valid windows, an admissible design and `0 < εs ≤ 1/2`, beyond a
threshold on `N1` the tilt amplitudes satisfy `ϖ_{j+1} ≤ εs ϖ_j` and `0 < ϖ_j ≤ εs` from stage `2`
on, their sum is at most `ϖ₁/(1 - εs)`, and the products `ϖ_l X_l` shrink by the factor `εs` per
stage and are at most `εs ^ (l - 1)`. The proof feeds `SchedS1`, `SchedS3` and `SchedS5` to
`ScheduleItemsS2b.sched_S11_of`.
-/

public section

noncomputable section

namespace AffineCore

/-- Beyond a threshold on `N1`, the tilt amplitudes and their products with the steered rates
decrease geometrically as in `sched_S11`. -/
theorem SchedS11Closed.proof : SchedS11Closed := by
  intro W hW P hP εs hε hε2
  obtain ⟨T1, h1⟩ := Skeleton.StageAux.ScheduleItemsS1.sched_S1_of W P hP εs hε hε2
  obtain ⟨T3, h3⟩ := Skeleton.StageAux.ScheduleItemsS3.sched_S3_of W hW P hP εs hε hε2
  obtain ⟨T5, h5⟩ := Skeleton.StageAux.ScheduleItemsS2.sched_S5_of W P hP εs hε hε2
  obtain ⟨T11, h11⟩ := Skeleton.StageAux.ScheduleItemsS2b.sched_S11_of W hW P hP εs hε hε2
  refine ⟨max (max T1 T3) (max T5 T11), fun N1 hN1 k hk sig m hclk ↦ ?_⟩
  have hN1a : T1 ≤ N1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hN1
  have hN1b : T3 ≤ N1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hN1
  have hN1c : T5 ≤ N1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN1
  have hN1d : T11 ≤ N1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hN1
  exact h11 N1 hN1d k hk sig m hclk (h1 N1 hN1a k hk sig m hclk) (h3 N1 hN1b k hk sig m hclk)
    (h5 N1 hN1c k hk sig m hclk)

end AffineCore
