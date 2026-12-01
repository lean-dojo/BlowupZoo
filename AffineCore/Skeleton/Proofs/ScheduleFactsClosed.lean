/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS3b
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS3
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS1
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS2
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS2b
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
# The schedule facts beyond a threshold

We prove `ScheduleFactsClosed`. For valid windows, an admissible design and `0 < εs ≤ 1/2` there is
a threshold `Nstar` such that for every `N1 ≥ Nstar`, every admissible `k` and every sequence `σ` of
gradient scales, all fifteen families `SchedS1` to `sched_S15` hold at every stage where `σ` obeys
the clock law. The proof takes the threshold of each family from the `ScheduleItemsS*` modules,
works beyond their maximum, and passes the earlier families to the later ones that use them.
-/

public section

noncomputable section

namespace AffineCore

open Skeleton.StageAux.ScheduleItemsS3b Skeleton.StageAux.ScheduleItemsS3
    Skeleton.StageAux.ScheduleItemsS1
  Skeleton.StageAux.ScheduleItemsS2 Skeleton.StageAux.ScheduleItemsS2b
    Skeleton.StageAux.ScheduleItemsS2c

/-- The schedule facts `ScheduleFacts` hold beyond a threshold on `N1`, for every admissible `k` and
every sequence of gradient scales. The steps of Lemma S use them as a hypothesis. -/
theorem ScheduleFactsClosed.proof : ScheduleFactsClosed := by
  intro W hW P hP εs hε hε2
  obtain ⟨n1, w1⟩ := sched_S1_of W P hP εs hε hε2
  obtain ⟨n2, w2⟩ := sched_S2_of W hW P hP εs hε hε2
  obtain ⟨n3, w3⟩ := sched_S3_of W hW P hP εs hε hε2
  obtain ⟨n4, w4⟩ := sched_S4_of W hW P hP εs hε hε2
  obtain ⟨n5, w5⟩ := sched_S5_of W P hP εs hε hε2
  obtain ⟨n6, w6⟩ := sched_S6_of W hW P hP εs hε hε2
  obtain ⟨n7, w7⟩ := sched_S7_of W hW P hP εs hε hε2
  obtain ⟨n8, w8⟩ := sched_S8_of W hW P hP εs hε hε2
  obtain ⟨n9, w9⟩ := sched_S9_of W hW P hP εs hε hε2
  obtain ⟨n10, w10⟩ := sched_S10_of W P hP εs hε hε2
  obtain ⟨n11, w11⟩ := sched_S11_of W hW P hP εs hε hε2
  obtain ⟨n13, w13⟩ := sched_S13_of W P εs hε hε2
  obtain ⟨n14, w14⟩ := sched_S14_of W hW P hP εs hε hε2
  obtain ⟨n12, w12⟩ := sched_S12_exists W P hP εs hε hε2
  obtain ⟨n15, w15⟩ := sched_S15_exists W P hP εs hε
  refine ⟨max (max (max (max n1 n2) (max n3 n4)) (max (max n5 n6) (max n7 n8)))
    (max (max (max n9 n10) (max n11 n12)) (max (max n13 n14) n15)), ?_⟩
  intro N1 hN k hk sig m hclk
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, ⟨⟨h9, h10⟩, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hN
  have s1 := w1 N1 h1 k hk sig m hclk
  have s2 := w2 N1 h2 k hk sig m hclk
  have s3 := w3 N1 h3 k hk sig m hclk
  have s5 := w5 N1 h5 k hk sig m hclk
  have s9 := w9 N1 h9 k hk sig m hclk s3
  have s11 := w11 N1 h11 k hk sig m hclk s1 s3 s5
  exact ⟨s1, s2, s3,
    w4 N1 h4 k hk sig m hclk s3 s5, s5, w6 N1 h6 k hk sig m hclk,
    w7 N1 h7 k hk sig m hclk s3 s5, w8 N1 h8 k hk sig m hclk s1 s2 s3 s5, s9,
    w10 N1 h10 k hk sig m hclk s1 s3 s5, s11,
    w12 N1 h12 k hk sig m hclk s3 s9 s11, w13 N1 h13 k hk sig m hclk s1,
    w14 N1 h14 k hk sig m hclk s3, w15 N1 h15 k hk sig m hclk⟩

end AffineCore
