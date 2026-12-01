/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Proofs.Leaves.SteerPrevNormVorticitySharpUpper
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
# Upper recovery of steer box 9: the ratio `‖ζ‖ / χ₁` in its sharp box

We prove `SteerTopLengthRatioSharpUpperStatement`, the stage-schema leaf for the upper edge of steer
box 9 at every generic stage. The box is the ratio `‖ζ‖ / χ₁` in its sharp box, recovered in
`[chiSharpLoR, chiSharpHiR]`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

namespace AffineCore
namespace Leaves

/-- Entry 9 of the generic steer list is the sharp ratio box `specChiRatioSharp`. -/
private theorem SteerTopLengthRatioSharpUpperStatement.get9_steerList_S9 (d : LeafData)
    (hn : 9 < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length) :
    (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).get ⟨9, hn⟩
      = Skeleton.StageAux.BoxesGeneric.specChiRatioSharp d.cS d.pd d.j := by rfl

/-- At a stage in standing entry 9 of the steer list of `recordOf` is `specChiRatioSharp`. -/
theorem SteerTopLengthRatioSharpUpperStatement.get9_S9 (d : LeafData) (hd : GenStanding d)
    (hn : 9 < ((recordOf d).steer d.pd d.j).length) :
    ((recordOf d).steer d.pd d.j).get ⟨9, hn⟩
      = Skeleton.StageAux.BoxesGeneric.specChiRatioSharp d.cS d.pd d.j := by
  have hl := Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_list_at_j d hd
  have hn' : 9 < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length := by grind
  rw [Leaves.SteerPrevNormVorticitySharpUpperStatement.get_of_eq_s10 hl 9 hn hn']
  exact Leaves.SteerTopLengthRatioSharpUpperStatement.get9_steerList_S9 d hn'

/-- Entry 7 of the generic steer list is the ratio box `specChiRatio`. -/
private theorem SteerTopLengthRatioSharpUpperStatement.get7_steerList_S9 (d : LeafData)
    (hn : 7 < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length) :
    (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).get ⟨7, hn⟩
      = Skeleton.StageAux.BoxesGeneric.specChiRatio d.cS d.pd d.j := by rfl

/-- At a stage in standing entry 7 of the steer list of `recordOf` is `specChiRatio`. -/
theorem SteerTopLengthRatioSharpUpperStatement.get7_S9 (d : LeafData) (hd : GenStanding d)
    (hn : 7 < ((recordOf d).steer d.pd d.j).length) :
    ((recordOf d).steer d.pd d.j).get ⟨7, hn⟩
      = Skeleton.StageAux.BoxesGeneric.specChiRatio d.cS d.pd d.j := by
  have hl := Leaves.SteerPrevNormVorticitySharpUpperStatement.steer_list_at_j d hd
  have hn' : 7 < (Skeleton.StageAux.BoxesGeneric.steerList d.cS d.pd d.j).length := by grind
  rw [Leaves.SteerPrevNormVorticitySharpUpperStatement.get_of_eq_s10 hl 7 hn hn']
  exact Leaves.SteerTopLengthRatioSharpUpperStatement.get7_steerList_S9 d hn'

/-- In standing the sharp and plain ratio boxes have the same recovered upper edge `chiSharpHiR =
chiRatHiR`. -/
private theorem SteerTopLengthRatioSharpUpperStatement.ceil_eq_S9 (d : LeafData)
    (hd : GenStanding d) :
    d.cS.chiSharpHiR = d.cS.chiRatHiR := by
  rw [hd.hcSeq]
  rfl

/-- The sharp and plain ratio boxes measure the same observable. -/
theorem SteerTopLengthRatioSharpUpperStatement.f_sharp_eq_S9 (d : LeafData) :
    (Skeleton.StageAux.BoxesGeneric.specChiRatioSharp d.cS d.pd d.j).f
      = (Skeleton.StageAux.BoxesGeneric.specChiRatio d.cS d.pd d.j).f := by rfl

/-- In standing the sharp and plain ratio boxes have the same recovered upper edge. -/
private theorem SteerTopLengthRatioSharpUpperStatement.hi_sharp_eq_S9 (d : LeafData)
    (hd : GenStanding d) :
    (Skeleton.StageAux.BoxesGeneric.specChiRatioSharp d.cS d.pd d.j).hi'
      = (Skeleton.StageAux.BoxesGeneric.specChiRatio d.cS d.pd d.j).hi' :=
  Leaves.SteerTopLengthRatioSharpUpperStatement.ceil_eq_S9 d hd

/-- At every generic stage, given recovered growth and blend runs, for every kick `λ ∈ [0, λ_max]`
and along any steer-phase solution from the state at `t₁` that stays in the assumed steer bands up
to `c ≤ t_b`, the ratio `‖ζ‖ / χ₁` in its sharp box stays at or below the upper edge of its
recovered band `[chiSharpLoR, chiSharpHiR]`. It is derived from `SteerTopLengthRatioUpperStatement`.
-/
theorem SteerTopLengthRatioSharpUpperStatement.proof (h7 : SteerTopLengthRatioUpperStatement) :
    SteerTopLengthRatioSharpUpperStatement := by
  intro d hd
  have h7d := h7 d hd
  simp only [AtStage.RecoverSUpper, StageBoxLists.sBoxes, StageBoxLists.gBoxes,
    StageBoxLists.bBoxes] at h7d
  simp only [AtStage.RecoverSUpper, StageBoxLists.sBoxes, StageBoxLists.gBoxes,
    StageBoxLists.bBoxes]
  intro hn hG hGsol hamp heq hpre hB l hl c hc x hx hx1 hAss t ht
  have hn7 : 7 < ((recordOf d).steer d.pd d.j).length := by omega
  have key := h7d hn7 hG hGsol hamp heq hpre hB l hl c hc x hx hx1 hAss t ht
  rw [Leaves.SteerTopLengthRatioSharpUpperStatement.get7_S9 d hd hn7] at key
  rw [Leaves.SteerTopLengthRatioSharpUpperStatement.get9_S9 d hd]
  (rw [Leaves.SteerTopLengthRatioSharpUpperStatement.f_sharp_eq_S9 d,
    Leaves.SteerTopLengthRatioSharpUpperStatement.hi_sharp_eq_S9 d hd]
   exact key)

end Leaves
end AffineCore
