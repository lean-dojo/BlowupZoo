/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Rate constants of the blend phase

Upper bounds for the rates at which the carried quantities of the older layers can move during the
blend phase of stage `j`, written from the blend box constants and the clock sizes `σ_k`. They bound
the drift of `ρ` of the previous layer (`rhoPrevRateB`, sharpened with the angles between layers in
`rhoOldRateSharpB`), the gradient of the old layers and the base (`gOldCeilB`), and the rate of
`log Pamp` of the previous layer (`logPPrevRateB`).
-/

public section

noncomputable section

namespace AffineCore.Skeleton.StageAux.BlendRates

open BoxesGeneric Protocol

/-- The largest absolute value allowed for the vorticity coefficient of an older layer by the
assumed blend bands, `max |omOldLoA| |omOldHiA|`. -/
@[expose] def omOldAbsB (c : BlendBoxConsts) : ℝ := max |c.carried.omOldLoA| |c.carried.omOldHiA|

/-- `omOldAbsB` is nonnegative. -/
theorem omOldAbsB_nonneg (c : BlendBoxConsts) : 0 ≤ omOldAbsB c :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Rate bound for `ρ` of the previous layer during the blend: the sum of `omOldAbsB σ_k` over the
layers `k` below it, the size of the strain they exert. -/
@[expose] def rhoPrevRateB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ∑ k : Fin (j + 1), if k < prevIdx j then omOldAbsB c * sigAt pd k.val else 0

/-- `rhoPrevRateB` is nonnegative when the clock sizes of the earlier stages are. -/
theorem rhoPrevRateB_nonneg (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt pd i) : 0 ≤ rhoPrevRateB c pd j := by
  unfold rhoPrevRateB
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · have hk' : k.val + 2 ≤ j := by
      have := hk; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
    exact mul_nonneg (omOldAbsB_nonneg c) (hσ k.val hk')
  · exact le_rfl

/-- Ceiling for the temperature gradient of the base and the layers below the previous one:
`|A0| + Σ (1 + aOldTolA) σ_k²`. -/
@[expose] def gOldCeilB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  |(setupAt pd j).P.A0| +
    ∑ k : Fin (j + 1), if k < prevIdx j then (1 + c.carried.aOldTolA) * sigAt pd k.val ^ 2 else 0

/-- Rate bound for `log Pamp` of the previous layer during the blend:
`omPrevA gOldCeilB / ((1 - aPrevTolA) σ_{j-1})`. -/
@[expose] def logPPrevRateB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  c.omPrevA * gOldCeilB c pd j / ((1 - c.carried.aPrevTolA) * sigAt pd (j - 1))

/-- Bound on the angle between layer `k` and the previous layer: the sum of the relative tilt caps
`vthOldHiA s_l` of the layers `l` between them. -/
@[expose] def oldTiltSumB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (k : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if k < l ∧ l ≤ prevIdx j then c.carried.vthOldHiA * tiltScaleAt pd l else 0

/-- `oldTiltSumB` is nonnegative for a nonnegative tilt cap and nonnegative tilt scales. -/
theorem oldTiltSumB_nonneg (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hv : 0 ≤ c.carried.vthOldHiA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l) (k : Fin (j + 1)) :
    0 ≤ oldTiltSumB c pd j k := by
  unfold oldTiltSumB
  refine Finset.sum_nonneg fun l _ ↦ ?_
  split_ifs
  · exact mul_nonneg hv (hsc l.val (by omega))
  · exact le_rfl

/-- Sharp rate bound for `ρ` of the previous layer: each older layer contributes `omOldAbsB σ_k`
times the angle bound `oldTiltSumB + V` between it and the previous layer. -/
@[expose] def rhoOldRateSharpB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (V : ℝ) : ℝ :=
  ∑ k : Fin (j + 1), if k <
    prevIdx j then omOldAbsB c * sigAt pd k.val * (oldTiltSumB c pd j k + V) else 0

/-- `rhoOldRateSharpB` is nonnegative under the sign conditions of its ingredients. -/
theorem rhoOldRateSharpB_nonneg (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt pd i) (hv : 0 ≤ c.carried.vthOldHiA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l) {V : ℝ} (hV : 0 ≤ V) :
      0 ≤ rhoOldRateSharpB c pd j V := by
  unfold rhoOldRateSharpB
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · have hk' : k.val + 2 ≤ j := by
      have := hk; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
    exact mul_nonneg (mul_nonneg (omOldAbsB_nonneg c) (hσ k.val hk'))
      (add_nonneg (oldTiltSumB_nonneg c pd j hv hsc k) hV)
  · exact le_rfl

end AffineCore.Skeleton.StageAux.BlendRates

end
