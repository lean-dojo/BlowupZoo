/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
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
# Rate constants of the growth phase

Upper bounds, written from the growth box constants and the stage scales, for the rates at which
quantities can move during the growth phase of stage `j`: the `ρ` of the previous layer
(`rhoPrevRate`) and of any layer (`rhoRateAt`), the covector length of the new layer (`chiRate`),
the angle `ψ` (`psiRateFine`), the flow map norms (`normRateAt`) and the amplitudes of the old
layers (`thetaOldRateFine`). Each is a sum over the older layers of a vorticity cap times an angle
bound.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.GrowthRates

open BoxesGrowth Protocol

/-- Bound on the angle between layer `k` and the previous layer: the sum of the caps `vthOldHiA s_l`
over the layers `k < l ≤ prev`. -/
@[expose] def oldTiltSum (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (k : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if k < l ∧ l ≤ prevIdx j then c.box.vthOldHiA * Readout.tiltS pd l.val else 0

/-- `oldTiltSum` is nonnegative for a nonnegative cap and positive tilts. -/
theorem oldTiltSum_nonneg (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (k : Fin (j + 1))
    (hv : 0 ≤ c.box.vthOldHiA)
    (hs : ∀ l : Fin (j + 1), l.val + 1 ≤ j → 0 < Readout.tiltS pd l.val) :
    0 ≤ oldTiltSum c pd j k := by
  unfold oldTiltSum
  refine Finset.sum_nonneg fun l _ ↦ ?_
  split_ifs with h
  · have : l.val + 1 ≤ j := by
      have := h.2; simp [Fin.le_def, prevIdx] at this; omega
    exact mul_nonneg hv (hs l this).le
  · exact le_rfl

/-- The largest absolute old vorticity coefficient allowed by the assumed growth bands. -/
@[expose] def omOldAbs (c : GrowthBoxConsts) : ℝ := max |c.box.OmOldLoA| |c.box.OmOldHiA|

/-- Rate bound for `ρ` of the previous layer: `Σ omOldAbs σ_k oldTiltSum k` over the layers below
it. -/
@[expose] def rhoPrevRate (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ∑ k : Fin (j + 1), if k < prevIdx j then
    1 * (omOldAbs c * Readout.sigma pd k.val) * oldTiltSum c pd j k else 0

/-- The largest absolute relative tilt coefficient of the new layer allowed by the assumed growth
bands. -/
@[expose] def vthTopAbs (c : GrowthBoxConsts) : ℝ := max |c.box.vthTopLoA| |c.box.vthTopHiA|

/-- Rate bound for `log |ζ|` of the new layer: the old vorticities times the angle bounds up to the
new layer. -/
@[expose] def chiRate (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ∑ k : Fin (j + 1), if k < Fin.last j then
    1 * (if k < prevIdx j then omOldAbs c * Readout.sigma pd k.val else 0) *
      (oldTiltSum c pd j k + vthTopAbs c * Readout.tiltS pd j) else 0

/-- The sum of the caps `vthOldHiA s_l` over the layers `k < l ≤ i`, a bound on the angle between
`k` and `i`. -/
@[expose]
def tiltSumBetween (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (k i : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if k < l ∧ l ≤ i then c.box.vthOldHiA * Readout.tiltS pd l.val else 0

/-- Rate bound for `ρ` of layer `i`: `Σ omOldAbs σ_k tiltSumBetween k i` over the layers below
it. -/
@[expose] def rhoRateAt (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  ∑ k : Fin (j + 1), if k < i then
    1 * (omOldAbs c * Readout.sigma pd k.val) * tiltSumBetween c pd j k i else 0

/-- Rate bound for the angle `ψ` during growth, through the feedback rate of the previous layer. -/
@[expose] def psiRateFine (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  (∑ k : Fin (j + 1), if k < prevIdx j then
      1 * (omOldAbs c * Readout.sigma pd k.val) *
        (c.box.phiPrevA * (Frozen.ofStage c.cap pd j).varpi + oldTiltSum c pd j k) *
        oldTiltSum c pd j k else 0) *
    c.box.lenHiC / pd.th.z2Lo

/-- Rate bound for the norm of the flow map of layer `i`: `psiRateFine` plus the old vorticity caps
below. -/
@[expose] def normRateAt (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  psiRateFine c pd j +
    ∑ k : Fin (j + 1), if k < i ∧
    k < prevIdx j then 1 * (omOldAbs c * Readout.sigma pd k.val) else 0

/-- Rate bound for `log Pamp` of an old layer `i`: its normal gradient over its gradient floor times
its vorticity cap. -/
@[expose]
def thetaOldRateFine (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  (|(Readout.stageSetup pd j).P.A0| *
      (c.box.vthOldHiA * Readout.tiltS pd 0 + tiltSumBetween c pd j ⟨0, by omega⟩ i) +
    ∑ k : Fin (j + 1), if k < i then
      1 * ((1 + c.box.aOldA) * Readout.sigma pd k.val ^ 2) * tiltSumBetween c pd j k i else 0) *
    (omOldAbs c * Readout.sigma pd i.val) / ((1 - c.box.aOldA) * Readout.sigma pd i.val ^ 2)

end AffineCore.Skeleton.StageAux.GrowthRates
