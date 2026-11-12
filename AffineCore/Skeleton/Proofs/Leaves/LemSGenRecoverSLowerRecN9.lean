/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSUpperRecN9
import AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverSLowerRecN7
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
# Lower recovery of steer box 9: the ratio `‖ζ‖ / χ₁` in its sharp box

We prove `SteerTopLengthRatioSharpLowerStatement`, the stage-schema leaf for the lower edge of steer
box 9 at every generic stage. The box is the ratio `‖ζ‖ / χ₁` in its sharp box, recovered in
`[chiSharpLoR, chiSharpHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

namespace AffineCore
namespace Leaves

namespace SteerTopLengthRatioSharpLowerStatement


open Protocol in
/-- In standing the sharp ratio box and the plain ratio box have the same recovered lower edge. -/
private theorem sharp_floor_eq_S9 (d : LeafData) (hd : GenStanding d) :
    (Skeleton.StageAux.BoxesGeneric.specChiRatioSharp d.cS d.pd d.j).lo'
      = (Skeleton.StageAux.BoxesGeneric.specChiRatio d.cS d.pd d.j).lo' := by
  have hcS : d.cS = Skeleton.StageAux.BoxesGeneric.SteerBoxConsts.ofLetters d.W d.L d.P d.eps
      d.epsS := hd.hcSeq
  (rw [hcS];
    (simp only [Skeleton.StageAux.BoxesGeneric.specChiRatioSharp,
      Skeleton.StageAux.BoxesGeneric.specChiRatio,
      Skeleton.StageAux.BoxesGeneric.SteerBoxConsts.ofLetters]))
end SteerTopLengthRatioSharpLowerStatement

/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the ratio `‖ζ‖ / χ₁` in its sharp box stays at or above the lower edge of its
recovered band `[chiSharpLoR, chiSharpHiR]`. It is derived from the plain ratio box,
`SteerTopLengthRatioLowerStatement.proof`. -/
theorem SteerTopLengthRatioSharpLowerStatement.proof : SteerTopLengthRatioSharpLowerStatement := by
  intro d hd hn hG hGs hAmp hEq hPre hB l hl c hc x hx hx1 hA t ht
  have hn7 : 7 < ((recordOf d).steer d.pd d.j).length := by omega
  have h7d : LemSGenRecoverSLower recordOf 7 := SteerTopLengthRatioLowerStatement.proof
  unfold LemSGenRecoverSLower at h7d
  have h7e := h7d d hd
  have h7c := h7e hn7 hG hGs hAmp hEq hPre hB l hl c hc x hx hx1 hA t ht
  rw [Leaves.SteerTopLengthRatioSharpUpperStatement.get7_S9 d hd hn7] at h7c
  rw [Leaves.SteerTopLengthRatioSharpUpperStatement.get9_S9 d hd hn]
  have hf := congrFun (Leaves.SteerTopLengthRatioSharpUpperStatement.f_sharp_eq_S9 d) (x t)
  have hlo := SteerTopLengthRatioSharpLowerStatement.sharp_floor_eq_S9 d hd
  exact hlo.trans_le (h7c.trans_eq hf.symm)

end Leaves
end AffineCore
