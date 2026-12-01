/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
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
# The gain of Step B along the kick family

We prove `BlendGainStatement` from `BlendStepStatement`: at the end `t₁` of the blend, the log gain
`log (P_m(t₁)/P_m(t_a))` of the amplitude over the blend is within `kBlendGain εs` of one. It is the
last clause of the tracking part of Step B.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology

namespace AffineCore

namespace StageAnalysis

/-- The gain of the blend along the kick family is read off the tracking part of Step B. -/
theorem BlendGainStatement.proof (hB : BlendStepStatement) : BlendGainStatement := by
  unfold BlendGainStatement
  intro W L P ε εs N1 k hW hL hDom hAdm hCompat hε hεle hεs hSmall hML hK hSched m hm hND
    hHprev hNDprev hHm lam hlam t'
  have hB' := hB
  unfold BlendStepStatement at hB'
  have hStage := hB' W L P ε εs N1 k hW hL hDom hAdm hCompat hε hεle hεs hSmall hML hK hSched m
    hm hND hHprev hNDprev hHm lam hlam t'
  unfold BlendStep at hStage
  obtain ⟨_, _, hTrack, _⟩ := hStage
  unfold BlendTrack at hTrack
  unfold BlendGain
  intro h2 hJ hH hBoot hTA hTone hEnv
  exact (hTrack h2 hJ hH hBoot hTA hTone hEnv).2

end StageAnalysis

end AffineCore
