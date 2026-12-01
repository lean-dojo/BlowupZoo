/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Letters
public import AffineCore.Skeleton.Framework.StageAux.BlendAcoefRate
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
# The tracking letters of a stage

`TrackLetters` collects the inequalities between the design, the growth and blend box constants and
the stage letters that the tracking of the blend uses at stage `j`.
-/

public section

noncomputable section

namespace AffineCore.Leaves

open AffineCore.Protocol AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.BoxesGeneric

/-- The tracking inequalities at stage `j`: the old amplitude tolerance is below 1, the tilt band of
the blend lies in `(0, π/2)`, the lower blend coefficient is positive, the seed is below the lower
top amplitude times the target, the slope ratios `usLo / ustar` and `usHi / ustar` of the blend lie
in `[rLoR, rHiR]` with the margin `kLogCoef εs`, and the rate of the amplitude coefficient is
bounded. -/
@[expose]
def TrackLetters (P : DesignParams) (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (L : StageAnalysis.StageLetters) (εs : ℝ) (pd : ProtocolData) (j : ℕ) : Prop :=
  cB.carried.aOldTolA < 1 ∧
  0 < BlendReadings.phiTopLoBlend cG cB pd j ∧
  BlendReadings.phiTopHiBlend cG cB pd j < Real.pi / 2 ∧
  0 < BlendReadings.bLoBlend cG cB pd j ∧
  seedAmpAt pd j ≤ cB.pTopLoA * (setupAt pd j).inp.target ∧
  cB.rLoR ≤ (1 - L.kLogCoef * εs) *
    BlendReadings.usLoBlend cG cB pd j (RecoverBPampBoxes.acoefHiBlend cG cB pd j) / ustarAt pd j ∧
  (1 + L.kLogCoef * εs) * BlendReadings.usHiBlend cG cB pd j / ustarAt pd j ≤ cB.rHiR ∧
  BlendAcoefRate.raBlendSharp P cG cB pd j (cB.omPrevR * sigAt pd (j - 1)) +
      BlendReadings.feedbackDiffCap cG cB pd j / Real.sin (BlendReadings.phiTopLoBlend cG cB pd j) ≤
    2 * (L.kLogCoef * εs) * (RecoverBPampBoxes.acoefLoBlend cG cB pd j *
      BlendReadings.usLoBlend cG cB pd j (RecoverBPampBoxes.acoefHiBlend cG cB pd j))

end AffineCore.Leaves

end
