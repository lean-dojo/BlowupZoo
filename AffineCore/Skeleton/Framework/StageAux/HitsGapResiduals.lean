/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.ConstsOfLetters
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Monotonicity.Lemmas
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
# Small letter inequalities for the hit gap

Consequences of `SmallEnough` and `Dominates` used by the hit gap facts: `2 kGrowthDrift εs ≤ 1/4`,
`(kLogCoef + kEigen) εs ≤ 1/4`, `(π/2) εs (3 + 2 kAmpHold εs) ≤ 1/4`, and
`kClock εs ≤ growthAPrevTol`.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace HitsGapResiduals

open StageAnalysis

/-- `2 kGrowthDrift εs ≤ 1/4`. -/
theorem twoGrowthDrift_quarter {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hD : L.Dominates W P) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hεs : 0 < εs) (hSE : SmallEnough W L P ε εs) : 2 * L.kGrowthDrift * εs ≤ 1 / 4 := by
  have hε4 : ε ≤ 1 / 4 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdom := hD.kBlendDrift_dom
  have hq : 0 < 4 * W.Cvth + 8 * W.Cvth ^ 2 + 1 := by nlinarith [sq_nonneg (W.Cvth + 1 / 4)]
  have hGB : L.kGrowthDrift ≤ L.kBlendDrift := by
    have h1 : 0 ≤ (L.kE23 + L.kE1) := by linarith [hL.kE23_pos, hL.kE1_pos]
    have h2 : 0 ≤ (4 * W.Cvth + 8 * W.Cvth ^ 2 + 1) * L.kBlendPrev :=
      mul_nonneg hq.le hL.kBlendPrev_pos.le
    linarith
  have hv := hSE.vth_real
  have h3 : 0 ≤ (L.kVarthetaFloor + L.kVarthetaHi) * εs :=
    mul_nonneg (by linarith [hL.kVarthetaFloor_pos, hL.kVarthetaHi_pos]) hεs.le
  have h4 : L.kGrowthDrift * εs ≤ L.kBlendDrift * εs := mul_le_mul_of_nonneg_right hGB hεs.le
  nlinarith

/-- `(kLogCoef + kEigen) εs ≤ 1/4`. -/
theorem logCoef_eigen_quarter {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hD : L.Dominates W P) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hεs : 0 < εs) (hSE : SmallEnough W L P ε εs) : (L.kLogCoef + L.kEigen) * εs ≤ 1 / 4 := by
  have hε4 : ε ≤ 1 / 4 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr := hSE.ramp_eps
  have hlt := hD.kLogCoef_le_kTrack
  have h1 : 0 ≤ L.kGrowthRate * εs := mul_nonneg hL.kGrowthRate_pos.le hεs.le
  have h2 : L.kLogCoef * εs ≤ L.kTrack * εs := mul_le_mul_of_nonneg_right hlt hεs.le
  nlinarith

/-- For `εs ≤ 1/28`, `(π/2) εs (3 + 2 kAmpHold εs) ≤ 1/4`. -/
theorem eta_quarter {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs : ℝ}
    (hL : L.Valid) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hSE : SmallEnough W L P ε εs)
    (hεs28 : εs ≤ 1 / 28) :
    Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ 1 / 4 := by
  have hε4 : ε ≤ 1 / 4 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha : L.kAmpHold * εs ≤ 1 / 4 := hSE.ampHold_eps.trans hε4
  have hpi := Real.pi_le_four
  have h1 : εs * (3 + 2 * (L.kAmpHold * εs)) ≤ εs * (7 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hεs.le
  have h2 : 0 ≤ εs * (3 + 2 * (L.kAmpHold * εs)) := by
    have : 0 ≤ 3 + 2 * (L.kAmpHold * εs) := by
      have := mul_nonneg hL.kAmpHold_pos.le hεs.le; linarith
    exact mul_nonneg hεs.le this
  nlinarith

/-- `kClock εs ≤ growthAPrevTol`. -/
theorem hTol_ofLetters {L : StageLetters} {εs : ℝ} (hL : L.Valid) (hεs : 0 ≤ εs) :
    L.kClock * εs ≤ BoxesGeneric.growthAPrevTol L εs := by
  unfold BoxesGeneric.growthAPrevTol
  have : 0 ≤ 4 * L.kRhoIncr * εs := by
    have := hL.kRhoIncr_pos; positivity
  nlinarith

end HitsGapResiduals
end StageAux
end Skeleton
end AffineCore
