/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Identities for the coefficients of the new layer during growth

Along a growth run the previous layer has zero tilt, so the tilt of the new layer is its relative
tilt (`tiltChart_top_eq_relTilt`), `bcoef = N |ζ| sin (relTilt)` (`bcoef_top_eq`) and
`acoef = calGState / (N |ζ|)` (`acoef_top_eq`). `charts_of` collects the positivity of the vertical
components and lengths used on the way.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.GexpIdent

open Leaves Protocol BoxesGrowth RecoverGTop RecoverGParent

/-- Along a growth run of leaf data in standing: the covectors below the top point upwards, the top
one is nonzero and its frequency is positive. -/
theorem charts_of (d : LeafData) (hst : GenStanding d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) 1 ∧
      (∀ k : Fin (d.j + 1), k < Fin.last d.j →
        0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) k 1) ∧
      0 < ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ∧
      0 < NTopG d := by
  have hj := hst.one_le
  obtain ⟨hT2, -, hall⟩ := run_charts_of d hst (chartBudgetG_of_standing d hst) hrun t ht
  have hζ : Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≠ 0 := fun h ↦ by
    rw [h] at hT2; simp at hT2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hS15⟩ :=
    hst.hschedF (d.j + 1) (clockLaw_of d hst hst.hCdef)
  have hN : 0 < NTopG d := lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1
  exact ⟨hT2, hall, norm_pos_iff.2 hζ, hN⟩

/-- On the growth window the previous layer has zero tilt. -/
private theorem tiltChart_prev_eq_zero (d : LeafData) (hst : GenStanding d)
    {x : ℝ → StageState (d.j + 1)} {t : ℝ}
    (hF : GrowthRecAt d (x t)) :
    tiltChart (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1,
      by have := hst.one_le; omega⟩ = 0 := by
  have hj := hst.one_le
  have hpR : d.cG.box.phiPrevR = 0 := by rw [box_eq_ofLetters d hst]; rfl
  have h := hF.phiPrev
  have h' : -(d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi) ≤
      tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ∧
      tiltChart (Readout.stageSetup d.pd d.j).P (x t) (prevIdx d.j) ≤
      d.cG.box.phiPrevR * (Frozen.ofStage d.cG.cap d.pd d.j).varpi := h
  rw [hpR, zero_mul, neg_zero] at h'
  have hprev : (prevIdx d.j : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ := Fin.ext (by simp [prevIdx])
  rw [hprev] at h'
  exact le_antisymm h'.2 h'.1

/-- On the growth window the tilt of the new layer equals its relative tilt. -/
private theorem tiltChart_top_eq_relTilt (d : LeafData) (hst : GenStanding d)
    {x : ℝ → StageState (d.j + 1)} {t : ℝ}
    (hF : GrowthRecAt d (x t)) :
    tiltChart (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) := by
  have hj := hst.one_le
  unfold relTilt
  rw [dite_eq_right (by simp; omega)]
  have h0 := tiltChart_prev_eq_zero d hst hF
  have hidx : (⟨(Fin.last d.j).val - 1, by simp⟩ : Fin (d.j + 1)) = ⟨d.j - 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [hidx, h0, sub_zero]

/-- On the growth window `bcoef = N |ζ| sin (relTilt)` for the new layer. -/
theorem bcoef_top_eq (d : LeafData) (hst : GenStanding d) {x : ℝ → StageState (d.j + 1)} {t : ℝ}
    (hF : GrowthRecAt d (x t)) :
    Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) =
      NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ *
        Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) := by
  rw [GrowthReadings.bcoef_eq_chart, NTopG_eq, ← tiltChart_top_eq_relTilt d hst hF]
  rfl

/-- On the growth window `acoef = calGState / (N |ζ|)` for the new layer. -/
theorem acoef_top_eq (d : LeafData) (hst : GenStanding d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) =
      GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) /
        (NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖) := by
  obtain ⟨hT2, hall, -, -⟩ := charts_of d hst hrun ht
  rw [GrowthReadings.acoef_eq_calGState_div _ _ _ _ _ hT2 hall, NTopG_eq]

end AffineCore.Skeleton.StageAux.GexpIdent

end
