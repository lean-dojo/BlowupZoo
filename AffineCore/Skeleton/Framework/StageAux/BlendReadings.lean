/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.StageAux.OldStrainBlend
public import AffineCore.Skeleton.Framework.StageAux.BlendCaps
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Coefficient windows of the new layer during the blend

We bound the coefficients `a = acoef` and `b = bcoef` of the new layer and its growing-mode slope
`u* = sqrt (b / a)` along the blend phase `[ta, t1]` of stage `j`, using the assumed blend bands and
the growth boxes recovered at `ta`. The tilt of the new layer stays in
`[phiTopLoBlend, phiTopHiBlend]` and its covector length near its value at `ta`, which bounds `b`
(`bcoef_top_ge_blend`, `bcoef_top_le_blend`). `blendWindows_of_assumed` collects the windows in
`StepBWindows`, and `blendReadings_of_windows` turns them, with the rate bounds on `b` and on the
feedback difference between the top two layers (`bcoef_rate_blend`, `abs_feedbackDiff_le_cap`), into
the readings `HitsGrowth.StepGReadings` that drive the slope comparison in the blend.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BlendReadings

open Protocol Protocol.StageSetup BoxesGeneric RecoverBPampBoxes

/-- Lower edge for the tilt of the new layer in the blend: the recovered growth edge `vthTopLoR`
minus the blend drift and the previous tilt, times the tilt `s`. -/
@[expose]
def phiTopLoBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData)
    (j : ℕ) : ℝ :=
  (cG.box.vthTopLoR - cB.vthTopDriftA - cB.phiPrevR) * tiltScaleAt pd j

/-- Upper edge for the tilt of the new layer in the blend: `vthTopHiR` plus the blend drift and the
previous tilt, times the tilt `s`. -/
@[expose]
def phiTopHiBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData)
    (j : ℕ) : ℝ :=
  (cG.box.vthTopHiR + cB.vthTopDriftA + cB.phiPrevR) * tiltScaleAt pd j

/-- Lower bound for `bcoef` of the new layer in the blend: `N` times the smallest covector length
times `sin phiTopLoBlend`. -/
@[expose] def bLoBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  (setupAt pd j).inp.Nlay * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA)) *
    Real.sin (phiTopLoBlend cG cB pd j)

/-- Upper bound for `bcoef` of the new layer in the blend: `N` times the largest covector length
times `sin phiTopHiBlend`. -/
@[expose] def bHiBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  (setupAt pd j).inp.Nlay * (cG.box.chiHiR * Real.exp cB.rhoTopDriftA) *
    Real.sin (phiTopHiBlend cG cB pd j)

/-- Lower bound `sqrt (bLoBlend / aHi)` for the growing-mode slope of the new layer in the blend,
given an upper bound `aHi` for `acoef`. -/
@[expose]
def usLoBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (aHi : ℝ) : ℝ :=
  Real.sqrt (bLoBlend cG cB pd j / aHi)

/-- Upper bound `sqrt (bHiBlend / acoefLoBlend)` for the growing-mode slope of the new layer in the
blend. -/
@[expose] def usHiBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  Real.sqrt (bHiBlend cG cB pd j / acoefLoBlend cG cB pd j)

/-- Sign and range conditions on the growth and blend constants at stage `j` that the blend windows
use: positive covector edges, relative tilt band in `[0, π/2]`, a positive numerator and
`acoefLoBlend > 0`, the tilt band of the new layer in `[0, π/2]`, and `N > 0`. -/
structure TrackLetters (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData)
    (j : ℕ) : Prop where
  /-- The assumed previous-layer gradient-ratio tolerance is at most one. -/
  aPrev_le_one : cB.carried.aPrevTolA ≤ 1
  /-- The recovered upper growth length ratio is positive. -/
  chiHi_pos : 0 < cG.box.chiHiR
  /-- The recovered lower growth length ratio is positive. -/
  chiLo_pos : 0 < cG.box.chiLoR
  /-- The lower top relative-tilt edge, after the allowed blend drift, is nonnegative. -/
  ang_lo : 0 ≤ (cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j
  /-- The upper top relative-tilt edge, including blend drift, is at most `π/2`. -/
  ang_hi : (cG.box.vthTopHiR + cB.vthTopDriftA) * tiltScaleAt pd j ≤ Real.pi / 2
  /-- The previous-layer contribution minus the base and older-layer masses leaves a nonnegative
  lower numerator for `acoef`. -/
  num_nonneg : 0 ≤ (1 - cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j) -
    |(setupAt pd j).P.A0| - oldMassB cB pd j
  /-- The derived lower blend bound on `acoef` is positive. -/
  aLo_pos : 0 < acoefLoBlend cG cB pd j
  /-- The derived lower top polar-angle bound in the blend is nonnegative. -/
  phiLo_nonneg : 0 ≤ phiTopLoBlend cG cB pd j
  /-- The derived upper top polar-angle bound in the blend is at most `π/2`. -/
  phiHi_le : phiTopHiBlend cG cB pd j ≤ Real.pi / 2
  /-- The new layer's input frequency scale is positive. -/
  Nlay_pos : 0 < (setupAt pd j).inp.Nlay
  /-- The planted frequency of the newest layer equals the stage input frequency. -/
  Nlay_eq : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay
  /-- The current tilt scale is nonnegative. -/
  scale_nonneg : 0 ≤ tiltScaleAt pd j

/-- In the assumed blend bands, with the growth boxes recovered at `ta` and the previous tilt at
most `phiPrevR s`, the tilt of the new layer lies in `[phiTopLoBlend, phiTopHiBlend]`. -/
theorem tiltTop_window_blend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j) (x : StageState (j + 1))
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x)
    (hΦP : |tiltIdx (setupAt pd j).P x (prevIdx j)| ≤ cB.phiPrevR * tiltScaleAt pd j) :
    phiTopLoBlend cG cB pd j ≤ tiltIdx (setupAt pd j).P x (Fin.last j) ∧
      tiltIdx (setupAt pd j).P x (Fin.last j) ≤ phiTopHiBlend cG cB pd j := by
  have hprev := abs_le.1 hΦP
  have hvth := bound_of_inAssumed_blend hA (spec_varthetaTopB_mem cB pd j)
  have hvta := vartheta_blendStart_window cG pd j hG
  simp only [specVarthetaTopB] at hvth
  have hdiff := RecoverBLeaves.varthetaIdx_last hj (setupAt pd j).P x
  unfold phiTopLoBlend phiTopHiBlend
  constructor <;> nlinarith [hprev.1, hprev.2, hvth.1, hvth.2, hvta.1, hvta.2, hdiff]

/-- In the assumed blend bands, with the growth boxes recovered at `ta`, the covector length of the
new layer lies between `chiLoR e^{-rhoTopDriftA}` and `chiHiR e^{rhoTopDriftA}`. -/
theorem norm_zeta_top_window_blend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) (x : StageState (j + 1)) (hlenth : 0 ≤ pd.th.lenLo)
    (hchiLo : 0 < cG.box.chiLoR)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hUta : blendStart pd j ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x) :
    cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA) ≤ ‖Readings.zeta (setupAt pd j).P x (Fin.last j)‖ ∧
      ‖Readings.zeta (setupAt pd j).P x (Fin.last j)‖ ≤
        cG.box.chiHiR * Real.exp cB.rhoTopDriftA := by
  set Q := (setupAt pd j).P
  have hrho := bound_of_inAssumed_blend hA (spec_rhoDriftTopB_mem cB pd j)
  simp only [specRhoDriftTopB] at hrho
  have hchi := ((BoxesGrowth.inRecovered_iff cG.box _ _ _).1 hG).2.2.2.2.2.1
  have hζta_pos : 0 < ‖Readings.zeta Q (blendStart pd j) (Fin.last j)‖ :=
    hlenth.trans_lt (hUta (Fin.last j)).2.1
  have hζ_pos : 0 < ‖Readings.zeta Q x (Fin.last j)‖ := hlenth.trans_lt (hU (Fin.last j)).2.1
  unfold Readings.rho at hrho
  constructor
  · have h1 : Real.log cG.box.chiLoR + -cB.rhoTopDriftA ≤
        Real.log ‖Readings.zeta Q x (Fin.last j)‖ := by
      have := Real.log_le_log hchiLo hchi.1
      linarith [hrho.1]
    calc cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA)
        = Real.exp (Real.log cG.box.chiLoR + -cB.rhoTopDriftA) := by
          rw [Real.exp_add, Real.exp_log hchiLo]
      _ ≤ Real.exp (Real.log ‖Readings.zeta Q x (Fin.last j)‖) := Real.exp_le_exp.2 h1
      _ = ‖Readings.zeta Q x (Fin.last j)‖ := Real.exp_log hζ_pos
  · have hchiHi : 0 < cG.box.chiHiR := hζta_pos.trans_le hchi.2
    have h1 : Real.log ‖Readings.zeta Q x (Fin.last j)‖ ≤ Real.log cG.box.chiHiR +
        cB.rhoTopDriftA := by
      have := Real.log_le_log hζta_pos hchi.2
      linarith [hrho.2]
    calc ‖Readings.zeta Q x (Fin.last j)‖ = Real.exp (Real.log ‖Readings.zeta Q x (Fin.last j)‖) :=
          (Real.exp_log hζ_pos).symm
      _ ≤ Real.exp (Real.log cG.box.chiHiR + cB.rhoTopDriftA) := Real.exp_le_exp.2 h1
      _ = cG.box.chiHiR * Real.exp cB.rhoTopDriftA := by rw [Real.exp_add, Real.exp_log hchiHi]

/-- Lower bound `bLoBlend ≤ bcoef` for the new layer in the assumed blend bands. -/
private theorem bcoef_top_ge_blend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (x : StageState (j + 1)) (hL : TrackLetters cG cB pd j)
    (hlenth : 0 ≤ pd.th.lenLo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hUta : blendStart pd j ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x)
    (hΦP : |tiltIdx (setupAt pd j).P x (prevIdx j)| ≤ cB.phiPrevR * tiltScaleAt pd j) :
    bLoBlend cG cB pd j ≤ Readings.bcoef (setupAt pd j).P x (Fin.last j) := by
  set Q := (setupAt pd j).P
  rw [GrowthReadings.bcoef_eq_chart Q x (Fin.last j)]
  have hφ := tiltTop_window_blend cG cB pd j hj x hG hA hΦP
  have hlen := (norm_zeta_top_window_blend cG cB pd j x hlenth hL.chiLo_pos hU hUta hG hA).1
  have htilt : tiltIdx Q x (Fin.last j) = Real.arcsin (Readings.ehat Q x (Fin.last j) 0) := rfl
  rw [← htilt]
  have hsin : Real.sin (phiTopLoBlend cG cB pd j) ≤ Real.sin (tiltIdx Q x (Fin.last j)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hL.phiLo_nonneg, Real.pi_pos])
      (hφ.2.trans hL.phiHi_le) hφ.1
  have hsin0 : 0 ≤ Real.sin (phiTopLoBlend cG cB pd j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hL.phiLo_nonneg
      (by linarith [hL.phiLo_nonneg, hL.phiHi_le, hφ.1, hφ.2, Real.pi_pos])
  have hN : 0 ≤ Q.Nlay (Fin.last j) := by rw [hL.Nlay_eq]; exact hL.Nlay_pos.le
  unfold bLoBlend
  rw [← hL.Nlay_eq]
  calc Q.Nlay (Fin.last j) * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA)) *
        Real.sin (phiTopLoBlend cG cB pd j)
      ≤ Q.Nlay (Fin.last j) * ‖Readings.zeta Q x (Fin.last j)‖ *
        Real.sin (phiTopLoBlend cG cB pd j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hN) hsin0
    _ ≤ Q.Nlay (Fin.last j) * ‖Readings.zeta Q x (Fin.last j)‖ *
        Real.sin (tiltIdx Q x (Fin.last j)) :=
        mul_le_mul_of_nonneg_left hsin (mul_nonneg hN (norm_nonneg _))

/-- `bLoBlend` is nonnegative under the letter conditions and the blend bands. -/
private theorem bLoBlend_nonneg_of (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (x : StageState (j + 1)) (hL : TrackLetters cG cB pd j)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x)
    (hΦP : |tiltIdx (setupAt pd j).P x (prevIdx j)| ≤ cB.phiPrevR * tiltScaleAt pd j) :
      0 ≤ bLoBlend cG cB pd j := by
  have hφ := tiltTop_window_blend cG cB pd j hj x hG hA hΦP
  have hle : phiTopLoBlend cG cB pd j ≤ Real.pi / 2 := (hφ.1.trans hφ.2).trans hL.phiHi_le
  unfold bLoBlend
  refine mul_nonneg (mul_nonneg hL.Nlay_pos.le (mul_pos hL.chiLo_pos (Real.exp_pos _)).le) ?_
  exact Real.sin_nonneg_of_nonneg_of_le_pi hL.phiLo_nonneg (by linarith [Real.pi_pos])

/-- Upper bound `bcoef ≤ bHiBlend` for the new layer in the assumed blend bands. -/
private theorem bcoef_top_le_blend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (x : StageState (j + 1)) (hL : TrackLetters cG cB pd j)
    (hlenth : 0 ≤ pd.th.lenLo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hUta : blendStart pd j ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x)
    (hΦP : |tiltIdx (setupAt pd j).P x (prevIdx j)| ≤ cB.phiPrevR * tiltScaleAt pd j) :
    Readings.bcoef (setupAt pd j).P x (Fin.last j) ≤ bHiBlend cG cB pd j := by
  set Q := (setupAt pd j).P
  rw [GrowthReadings.bcoef_eq_chart Q x (Fin.last j)]
  have hlen := (norm_zeta_top_window_blend cG cB pd j x hlenth hL.chiLo_pos hU hUta hG hA).2
  have hφ := tiltTop_window_blend cG cB pd j hj x hG hA hΦP
  have htilt : tiltIdx Q x (Fin.last j) = Real.arcsin (Readings.ehat Q x (Fin.last j) 0) := rfl
  rw [← htilt]
  have hN : 0 ≤ Q.Nlay (Fin.last j) := by rw [hL.Nlay_eq]; exact hL.Nlay_pos.le
  have hsin : Real.sin (tiltIdx Q x (Fin.last j)) ≤ Real.sin (phiTopHiBlend cG cB pd j) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hL.phiLo_nonneg, hφ.1, Real.pi_pos])
      hL.phiHi_le hφ.2
  have hsin0 : 0 ≤ Real.sin (tiltIdx Q x (Fin.last j)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (hL.phiLo_nonneg.trans hφ.1)
      ((hφ.2.trans hL.phiHi_le).trans (by linarith [Real.pi_pos]))
  have hceil0 : 0 ≤ cG.box.chiHiR * Real.exp cB.rhoTopDriftA :=
    (mul_pos hL.chiHi_pos (Real.exp_pos _)).le
  unfold bHiBlend
  rw [← hL.Nlay_eq]
  calc Q.Nlay (Fin.last j) * ‖Readings.zeta Q x (Fin.last j)‖ * Real.sin (tiltIdx Q x (Fin.last j))
      ≤ Q.Nlay (Fin.last j) * (cG.box.chiHiR * Real.exp cB.rhoTopDriftA) *
        Real.sin (tiltIdx Q x (Fin.last j)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hN) hsin0
    _ ≤ Q.Nlay (Fin.last j) * (cG.box.chiHiR * Real.exp cB.rhoTopDriftA) *
        Real.sin (phiTopHiBlend cG cB pd j) :=
        mul_le_mul_of_nonneg_left hsin (mul_nonneg hN hceil0)

/-- Windows along a blend trajectory `x` on `[ta, c]`: `acoef` between `acoefLoBlend` and `aHi`,
`bcoef` between `bLoBlend` and `bHiBlend`, and `u*` continuous and between `usLoBlend` and
`usHiBlend`. -/
structure StepBWindows (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData)
    (j : ℕ) (aHi : ℝ) (c : ℝ) (x : ℝ → StageState (j + 1)) : Prop where
  /-- On the closed blend interval `[ta,c]`, the newest `acoef` exceeds the derived lower blend
  bound. -/
  acoef_lo : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
    acoefLoBlend cG cB pd j ≤ Readings.acoef pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j)
  /-- On `[ta,c]`, the newest `acoef` is at most the supplied upper bound `aHi`. -/
  acoef_hi : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
    Readings.acoef pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j) ≤ aHi
  /-- On `[ta,c]`, the newest `bcoef` exceeds the derived lower blend bound. -/
  bcoef_lo : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
    bLoBlend cG cB pd j ≤ Readings.bcoef (setupAt pd j).P (x t) (Fin.last j)
  /-- On `[ta,c]`, the newest `bcoef` is below the derived upper blend bound. -/
  bcoef_hi : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
    Readings.bcoef (setupAt pd j).P (x t) (Fin.last j) ≤ bHiBlend cG cB pd j
  /-- The newest growing-mode slope `sqrt(b/a)` is continuous on `[ta,c]`. -/
  ustar_cont : ContinuousOn (fun t ↦ Readings.ustar pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j))
    (Icc ((setupAt pd j).ta pd.pr pd.th) c)
  /-- On `[ta,c]`, the newest growing-mode slope exceeds the blend lower bound computed using
  `aHi`. -/
  ustar_lo : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
    usLoBlend cG cB pd j aHi ≤ Readings.ustar pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j)
  /-- On `[ta,c]`, the newest growing-mode slope is below the derived blend upper bound. -/
  ustar_hi : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
    Readings.ustar pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j) ≤ usHiBlend cG cB pd j

/-- Along a solution of the pre-steer field from `ta` that stays in the assumed blend bands, with
the growth boxes recovered at `ta` and `acoef ≤ aHi`, the windows `StepBWindows` hold. -/
theorem blendWindows_of_assumed {P : DesignParams} (hP : P.Admissible) (W : LemmaSWindows) (N1 : ℝ)
    (k : ℕ → ℕ) (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hL : TrackLetters cG cB (Protocol.protocolData W.CS P N1 k) j) {c : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).preField
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).U (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c x)
    (hxa : x ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
      (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) = blendStart (Protocol.protocolData W.CS P N1 k) j)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt (Protocol.protocolData W.CS P N1 k) j).P
        (BoxesGrowth.Frozen.ofStage cG.cap (Protocol.protocolData W.CS P N1 k) j)).InRecovered
      (blendStart (Protocol.protocolData W.CS P N1 k) j))
    (hA : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
      (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c,
      (blendBoxes cB (Protocol.protocolData W.CS P N1 k) j).InAssumed (x t))
    (hw : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
      (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c,
      Readings.ramp (Protocol.protocolData W.CS P N1 k).pr.eta
        (setupAt (Protocol.protocolData W.CS P N1 k) j).P t
        (prevIdx j) = 1)
    (hsig : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (Protocol.protocolData W.CS P N1 k) kk)
    (hΦP : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
      (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c,
      |tiltIdx (setupAt (Protocol.protocolData W.CS P N1 k) j).P (x t) (prevIdx j)| ≤
        cB.phiPrevR * tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) {aHi : ℝ}
    (hacHi : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c,
      Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
          (setupAt (Protocol.protocolData W.CS P N1 k) j).P t (x t)
        (Fin.last j) ≤ aHi) :
    StepBWindows cG cB (Protocol.protocolData W.CS P N1 k) j aHi c x := by
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set S := setupAt pd j
  have hth : 0 ≤ pd.th.z2Lo := by
    change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.z2Lo; norm_num [Protocol.thresholdsOfRecord]
  have hthl : 0 ≤ pd.th.lenLo := by
    change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.lenLo; norm_num [Protocol.thresholdsOfRecord]
  have hthd : 0 ≤ pd.th.detLo := by
    change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.detLo; norm_num [Protocol.thresholdsOfRecord]
  have hpr : pd.pr.eta = P.eta := by rw [hpd]; rfl
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 := fun τ ↦ by
    rw [hpr]
    constructor
    · rcases le_or_gt τ 0 with hτ | hτ
      · rw [hP.eta_zero τ hτ]
      · have := hP.eta_mono hτ.le; rwa [hP.eta_zero 0 le_rfl] at this
    · rcases le_or_gt 1 τ with hτ | hτ
      · rw [hP.eta_one τ hτ]
      · have := hP.eta_mono hτ.le; rwa [hP.eta_one 1 le_rfl] at this
  have hU : ∀ t ∈ Icc (S.ta pd.pr pd.th) c, x t ∈ StageField.Uopen pd.th S.P :=
    fun t ht ↦ hx.mem t ht
  have hUta : ∀ t ∈ Icc (S.ta pd.pr pd.th) c, blendStart pd j ∈ StageField.Uopen pd.th S.P := by
    grind
  have hacLo : ∀ t ∈ Icc (S.ta pd.pr pd.th) c,
      acoefLoBlend cG cB pd j ≤ Readings.acoef pd.pr.eta S.P t (x t) (Fin.last j) := fun t ht ↦
    acoef_top_ge_blend cG cB pd j hj t (x t) hth hthl (hU t ht) (hUta t ht) hη (hw t ht)
      hL.Nlay_pos hL.Nlay_eq
      hL.aPrev_le_one hL.chiHi_pos hL.ang_lo hL.ang_hi hsig hL.num_nonneg hG (hA t ht)
  have hbLo : ∀ t ∈ Icc (S.ta pd.pr pd.th) c, bLoBlend cG cB pd j ≤
      Readings.bcoef S.P (x t) (Fin.last j) :=
    fun t ht ↦ bcoef_top_ge_blend cG cB pd j hj (x t) hL hthl (hU t ht) (hUta t ht) hG
      (hA t ht) (hΦP t ht)
  have hbHi : ∀ t ∈ Icc (S.ta pd.pr pd.th) c, Readings.bcoef S.P (x t) (Fin.last j) ≤
      bHiBlend cG cB pd j :=
    fun t ht ↦ bcoef_top_le_blend cG cB pd j hj (x t) hL hthl (hU t ht) (hUta t ht) hG
      (hA t ht) (hΦP t ht)
  have hbLo_nonneg : ∀ t ∈ Icc (S.ta pd.pr pd.th) c, 0 ≤ bLoBlend cG cB pd j :=
    fun t ht ↦ bLoBlend_nonneg_of cG cB pd j hj (x t) hL hG (hA t ht) (hΦP t ht)
  have hxF : ODE.SolvesOn (StageField.fieldWith pd.pr.eta S.P
      (StageField.control pd.pr S.P S.clock (S.frozenWith pd.pr pd.th 0 0 0))) (S.U pd.th) (S.ta
        pd.pr pd.th) c x := by
    have := hx; rwa [RecoverBLeaves.preField_eq_fieldWith] at this
  have hdet : ∀ kk : Fin (j + 1), kk ≤ Fin.last j → ∀ s ∈ Icc (S.ta pd.pr pd.th) c,
      Mat2.det ((x s).M kk) ≠ 0 :=
    fun kk _ s hs ↦ (hthd.trans_lt (hU s hs kk).1).ne'
  have hζ : ∀ s ∈ Icc (S.ta pd.pr pd.th) c, Readings.zeta S.P (x s) (Fin.last j) ≠ 0 :=
    fun s hs ↦ norm_pos_iff.1 (hthl.trans_lt (hU s hs (Fin.last j)).2.1)
  have hN0 : S.P.Nlay (Fin.last j) ≠ 0 := by rw [hL.Nlay_eq]; exact hL.Nlay_pos.ne'
  have ha0 : ∀ s ∈ Icc (S.ta pd.pr pd.th) c,
      Readings.acoef pd.pr.eta S.P s (x s) (Fin.last j) ≠ 0 :=
    fun s hs ↦ (hL.aLo_pos.trans_le (hacLo s hs)).ne'
  have heta : Continuous pd.pr.eta := by rw [hpr]; exact hP.eta_smooth.continuous
  refine ⟨hacLo, hacHi, hbLo, hbHi,
      Along.continuousOn_ustar hxF heta (Fin.last j) hdet hζ hN0 ha0, ?_, ?_⟩
  · intro t ht
    unfold usLoBlend
    exact GrowthReadings.le_ustar_of_windows pd.pr.eta S.P t (x t) (Fin.last j) _ _
        (hbLo_nonneg t ht)
      (hL.aLo_pos.trans_le (hacLo t ht)) (hacHi t ht) (hbLo t ht)
  · intro t ht
    unfold usHiBlend
    exact GrowthReadings.ustar_le_of_windows pd.pr.eta S.P t (x t) (Fin.last j) _ _
        hL.aLo_pos (hacLo t ht)
      ((hbLo_nonneg t ht).trans (hbLo t ht)) (hbHi t ht)

/-- The logarithmic rate `u*' / u*` of the growing-mode slope of the new layer along a
trajectory. -/
def ellB (pd : ProtocolData) (j : ℕ) (x : ℝ → StageState (j + 1)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ Readings.ustar pd.pr.eta (setupAt pd j).P s (x s) (Fin.last j)) t /
    Readings.ustar pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j)

/-- Along a solution of the pre-steer field in the blend, with `a` and `b` positive, `u*` is
differentiable with derivative `u* ellB`. -/
private theorem differentiableAt_ustar_blend {P : DesignParams} (hP : P.Admissible)
    (W : LemmaSWindows) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) {c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).preField
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).U (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c x)
    (hNpos : 0 < (setupAt (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j))
    {t : ℝ}
    (ht : t ∈
      Ioo ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c)
    (ha : 0 < Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
      (setupAt (Protocol.protocolData W.CS P N1 k) j).P t (x t) (Fin.last j))
    (hb : 0 < Readings.bcoef (setupAt (Protocol.protocolData W.CS P N1 k) j).P (x t) (Fin.last j)) :
    HasDerivAt (fun s ↦ Readings.ustar (Protocol.protocolData W.CS P N1 k).pr.eta
        (setupAt (Protocol.protocolData W.CS P N1 k) j).P s (x s) (Fin.last j))
      (Readings.ustar (Protocol.protocolData W.CS P N1 k).pr.eta
        (setupAt (Protocol.protocolData W.CS P N1 k) j).P
          t (x t) (Fin.last j) * ellB (Protocol.protocolData W.CS P N1 k) j x t) t := by
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set S := setupAt pd j
  have hthl : 0 ≤ pd.th.lenLo := by
    rw [hpd]; change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.lenLo;
        norm_num [Protocol.thresholdsOfRecord]
  have hthd : 0 ≤ pd.th.detLo := by
    rw [hpd]; change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.detLo;
        norm_num [Protocol.thresholdsOfRecord]
  have hth : 0 ≤ pd.th.z2Lo := by
    rw [hpd]; change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.z2Lo;
        norm_num [Protocol.thresholdsOfRecord]
  have hpr : pd.pr.eta = P.eta := by rw [hpd]; rfl
  have hxF : ODE.SolvesOn (StageField.fieldWith pd.pr.eta S.P
      (StageField.control pd.pr S.P S.clock (S.frozenWith pd.pr pd.th 0 0 0))) (S.U pd.th) (S.ta
        pd.pr pd.th) c x := by
    have := hx; rwa [RecoverBLeaves.preField_eq_fieldWith] at this
  have hU := hx.mem t (Ioo_subset_Icc_self ht)
  have hζ : Readings.zeta S.P (x t) (Fin.last j) ≠ 0 := Along.zeta_ne_zero_of_mem_Uopen hthl hU _
  have hζ2 : 0 < Readings.zeta S.P (x t) (Fin.last j) 1 :=
    Along.zeta2_pos_of_mem_Uopen hth hU _ (by simp)
  have heta : ∀ y, HasDerivAt pd.pr.eta (deriv pd.pr.eta y) y := fun y ↦ by
    rw [hpr]; exact ((hP.eta_smooth.differentiable (by simp)).differentiableAt).hasDerivAt
  have hdet : ∀ i : Fin (j + 1), i.val + 1 < (Fin.last j).val + 1 → Mat2.det ((x t).M i) ≠ 0 :=
    fun i _ ↦ Along.det_ne_zero_of_mem_Uopen hthd hU i
  have hG := Along.hasDerivAt_Gbelow hxF heta ht ((Fin.last j).val + 1) hdet
  have haD := Along.hasDerivAt_acoef hxF ht (Fin.last j) hζ hNpos.ne' hG
  have hbD := Along.hasDerivAt_bcoef hxF ht (Fin.last j) hζ2.ne'
  have hu := Along.hasDerivAt_ustar_of (Fin.last j) haD hbD ha hb
  have hus : 0 < Readings.ustar pd.pr.eta S.P t (x t) (Fin.last j) :=
    GrowthReadings.ustar_pos _ _ _ _ _ ha hb
  convert hu using 1
  unfold ellB
  rw [hu.deriv, mul_div_cancel_left₀ _ hus.ne']

/-- Formula for the difference of the feedback rates of the top two layers: a sum over the older
layers of `ramp Ω sin(tilt)` times the difference of `sin θ / cos(tilt)` seen from each, plus the
term of the previous layer. -/
private theorem feedbackIdx_top_sub_prev_blend {j : ℕ} (hj : 1 ≤ j) (eta : ℝ → ℝ)
    (P : Planting (j + 1)) (t : ℝ) (y : StageState (j + 1))
    (hchart : ∀ k : Fin (j + 1), 0 < Readings.zeta P y k 1) :
    Readings.feedbackIdx eta P t y (Fin.last j) - Readings.feedbackIdx eta P t y (prevIdx j) =
      (∑ k : Fin (j + 1), if k < prevIdx j then
          Readings.ramp eta P t k * y.Omega k * Real.sin (BoxesGrowth.tiltChart P y k) *
            (Real.sin (OldStrainState.thetaIdx P y k (Fin.last j)) /
              Real.cos (BoxesGrowth.tiltChart P y (Fin.last j)) -
              Real.sin (OldStrainState.thetaIdx P y k (prevIdx j)) /
                Real.cos (BoxesGrowth.tiltChart P y (prevIdx j)))
        else 0) +
      Readings.ramp eta P t (prevIdx j) * y.Omega (prevIdx j) *
              Real.sin (BoxesGrowth.tiltChart P y (prevIdx j)) *
        Real.sin (OldStrainState.thetaIdx P y (prevIdx j) (Fin.last j)) /
          Real.cos (BoxesGrowth.tiltChart P y (Fin.last j)) := by
  have hlt : prevIdx j < Fin.last j := by rw [Fin.lt_def]; simp only [prevIdx, Fin.val_last]; omega
  rw [GrowthReadings.feedbackIdx_eq_chart eta P t y (Fin.last j) (hchart _) (fun k _ ↦ hchart k),
    GrowthReadings.feedbackIdx_eq_chart eta P t y (prevIdx j) (hchart _) (fun k _ ↦ hchart k)]
  have hsplit : (∑ k : Fin (j + 1), if k < Fin.last j then
        Readings.ramp eta P t k * y.Omega k * Real.sin (BoxesGrowth.tiltChart P y k) *
          Real.sin (OldStrainState.thetaIdx P y k (Fin.last j)) else 0) =
      (∑ k : Fin (j + 1), if k < prevIdx j then
        Readings.ramp eta P t k * y.Omega k * Real.sin (BoxesGrowth.tiltChart P y k) *
          Real.sin (OldStrainState.thetaIdx P y k (Fin.last j)) else 0) +
      Readings.ramp eta P t (prevIdx j) * y.Omega (prevIdx j) *
            Real.sin (BoxesGrowth.tiltChart P y (prevIdx j)) *
        Real.sin (OldStrainState.thetaIdx P y (prevIdx j) (Fin.last j)) := by
    have hdecomp : ∀ k : Fin (j + 1), (if k < Fin.last j then
        Readings.ramp eta P t k * y.Omega k * Real.sin (BoxesGrowth.tiltChart P y k) *
          Real.sin (OldStrainState.thetaIdx P y k (Fin.last j)) else 0) =
        (if k < prevIdx j then
          Readings.ramp eta P t k * y.Omega k * Real.sin (BoxesGrowth.tiltChart P y k) *
            Real.sin (OldStrainState.thetaIdx P y k (Fin.last j)) else 0) +
        (if k = prevIdx j then
          Readings.ramp eta P t k * y.Omega k * Real.sin (BoxesGrowth.tiltChart P y k) *
            Real.sin (OldStrainState.thetaIdx P y k (Fin.last j)) else 0) := by
      intro k
      by_cases h1 : k < prevIdx j
      · rw [ite_eq_left (h1.trans hlt), ite_eq_left h1, ite_eq_right (ne_of_lt h1), add_zero]
      · by_cases h2 : k = prevIdx j
        · rw [h2, ite_eq_left hlt, ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
        · have h3 : ¬ (k < Fin.last j) := by
            intro h; rw [Fin.lt_def] at h h1; simp only [prevIdx, Fin.val_last, not_lt] at h h1
            exact h2 (Fin.ext (by simp only [prevIdx]; omega))
          rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, add_zero]
    rw [Finset.sum_congr rfl (fun k _ ↦ hdecomp k), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hsplit, add_div, Finset.sum_div, Finset.sum_div,
    show ∀ a b c : ℝ, a + b - c = (a - c) + b from fun a b c ↦ by ring, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  split_ifs <;> ring

/-- Bound on the difference of the feedback rates of the top two layers from bounds on the old
vorticities, tilts and angles, the angle `V` between the top two layers and lower bounds `cT`, `cP`
for the cosines of their tilts. -/
private theorem abs_feedbackIdx_top_sub_prev_blend_le {j : ℕ} (hj : 1 ≤ j) (eta : ℝ → ℝ)
    (P : Planting (j + 1))
    (t : ℝ) (y : StageState (j + 1)) {Ωhi Φ Θ : Fin (j + 1) → ℝ} {V cT cP Wp ΦP : ℝ}
    (hchart : ∀ k : Fin (j + 1), 0 < Readings.zeta P y k 1)
    (hw : ∀ k : Fin (j + 1), 0 ≤ Readings.ramp eta P t k ∧ Readings.ramp eta P t k ≤ 1)
    (hΩ : ∀ k : Fin (j + 1), k < prevIdx j → |y.Omega k| ≤ Ωhi k)
    (hΦ : ∀ k : Fin (j + 1), k < prevIdx j → |Real.sin (BoxesGrowth.tiltChart P y k)| ≤ Φ k)
    (hΘ : ∀ k : Fin (j + 1), k < prevIdx j → |OldStrainState.thetaIdx P y k (prevIdx j)| ≤ Θ k)
    (hV : |OldStrainState.thetaIdx P y (prevIdx j) (Fin.last j)| ≤ V)
    (hcT : 0 < cT) (hcT' : cT ≤ Real.cos (BoxesGrowth.tiltChart P y (Fin.last j)))
    (hcP : 0 < cP) (hcP' : cP ≤ Real.cos (BoxesGrowth.tiltChart P y (prevIdx j)))
    (hWp : |y.Omega (prevIdx j)| ≤ Wp)
    (hΦP : |Real.sin (BoxesGrowth.tiltChart P y (prevIdx j))| ≤ ΦP) :
    |Readings.feedbackIdx eta P t y (Fin.last j) - Readings.feedbackIdx eta P t y (prevIdx j)| ≤
      (∑ k : Fin (j + 1), if k <
        prevIdx j then Ωhi k * Φ k * (V / cT + Θ k * V / (cT * cP)) else 0) +
        Wp * ΦP * V / cT := by
  rw [feedbackIdx_top_sub_prev_blend hj eta P t y hchart]
  have habs_sin_le : ∀ u : ℝ, |Real.sin u| ≤ |u| := fun u ↦ Real.abs_sin_le_abs
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    by_cases hk : k < prevIdx j
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hw0 := (hw k).1; have hw1 := (hw k).2
      have hΩk := hΩ k hk; have hΦk := hΦ k hk; have hΘk := hΘ k hk
      have hΩ0 : 0 ≤ Ωhi k := (abs_nonneg _).trans hΩk
      have hΦ0 : 0 ≤ Φ k := (abs_nonneg _).trans hΦk
      have hΘ0 : 0 ≤ Θ k := (abs_nonneg _).trans hΘk
      have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
      set a := OldStrainState.thetaIdx P y k (Fin.last j) with ha
      set c := OldStrainState.thetaIdx P y k (prevIdx j) with hc
      set b := BoxesGrowth.tiltChart P y (Fin.last j) with hb
      set d := BoxesGrowth.tiltChart P y (prevIdx j) with hd
      have hac : a - c = OldStrainState.thetaIdx P y (prevIdx j) (Fin.last j) := by
        rw [ha, hc, ← OldStrainState.thetaIdx_add P y k (prevIdx j) (Fin.last j)]; ring
      have hbd : b - d = OldStrainState.thetaIdx P y (prevIdx j) (Fin.last j) := by rfl
      have hcb : 0 < Real.cos b := hcT.trans_le hcT'
      have hcd : 0 < Real.cos d := hcP.trans_le hcP'
      have hsin_ac : |Real.sin a - Real.sin c| ≤ V := by
        have h := Real.lipschitzWith_sin.dist_le_mul a c
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
        rw [hac] at h; exact h.trans hV
      have hcos_db : |Real.cos d - Real.cos b| ≤ V := by
        have h := Real.lipschitzWith_cos.dist_le_mul d b
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
        rw [abs_sub_comm d b, hbd] at h; exact h.trans hV
      have hsin_c : |Real.sin c| ≤ Θ k := (habs_sin_le _).trans hΘk
      have hid : Real.sin a / Real.cos b - Real.sin c / Real.cos d =
          (Real.sin a - Real.sin c) / Real.cos b +
            Real.sin c * ((Real.cos d - Real.cos b) / (Real.cos b * Real.cos d)) := by
        field_simp
        ring
      have hq1 : |(Real.sin a - Real.sin c) / Real.cos b| ≤ V / cT := by
        rw [abs_div, abs_of_pos hcb]
        exact div_le_div₀ hV0 hsin_ac hcT hcT'
      have hq2 : |Real.sin c * ((Real.cos d - Real.cos b) / (Real.cos b * Real.cos d))| ≤
          Θ k * V / (cT * cP) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hcb, abs_of_pos hcd, mul_div_assoc]
        refine mul_le_mul hsin_c (div_le_div₀ hV0 hcos_db (mul_pos hcT hcP)
          (mul_le_mul hcT' hcP' hcP.le hcb.le)) (div_nonneg (abs_nonneg _) (mul_pos hcb hcd).le) hΘ0
      have hdiff : |Real.sin a / Real.cos b - Real.sin c / Real.cos d| ≤
          V / cT + Θ k * V / (cT * cP) := by
        rw [hid]; exact (abs_add_le _ _).trans (add_le_add hq1 hq2)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0]
      have h3 : |y.Omega k| * |Real.sin (BoxesGrowth.tiltChart P y k)| ≤ Ωhi k * Φ k :=
        mul_le_mul hΩk hΦk (abs_nonneg _) hΩ0
      calc Readings.ramp eta P t k * |y.Omega k| * |Real.sin (BoxesGrowth.tiltChart P y k)| *
            |Real.sin a / Real.cos b - Real.sin c / Real.cos d|
          ≤ 1 * (Ωhi k * Φ k) * (V / cT + Θ k * V / (cT * cP)) := by
            rw [mul_assoc (Readings.ramp eta P t k)]
            exact mul_le_mul (mul_le_mul hw1 h3
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one) hdiff
              (abs_nonneg _) (by rw [one_mul]; exact mul_nonneg hΩ0 hΦ0)
        _ = Ωhi k * Φ k * (V / cT + Θ k * V / (cT * cP)) := by ring
    · rw [ite_eq_right hk, ite_eq_right hk, abs_zero]
  · have hw0 := (hw (prevIdx j)).1; have hw1 := (hw (prevIdx j)).2
    have hW0 : 0 ≤ Wp := (abs_nonneg _).trans hWp
    have hΦP0 : 0 ≤ ΦP := (abs_nonneg _).trans hΦP
    have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
    have hsV : |Real.sin (OldStrainState.thetaIdx P y (prevIdx j) (Fin.last j))| ≤ V :=
      (habs_sin_le _).trans hV
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_pos (hcT.trans_le hcT')]
    refine div_le_div₀ (by positivity) ?_ hcT hcT'
    calc Readings.ramp eta P t (prevIdx j) * |y.Omega (prevIdx j)| *
          |Real.sin (BoxesGrowth.tiltChart P y (prevIdx j))| *
          |Real.sin (OldStrainState.thetaIdx P y (prevIdx j) (Fin.last j))|
        ≤ 1 * Wp * ΦP * V :=
          mul_le_mul (mul_le_mul (mul_le_mul hw1 hWp (abs_nonneg _) zero_le_one) hΦP (abs_nonneg _)
            (by rw [one_mul]; exact hW0)) hsV (abs_nonneg _)
              (by rw [one_mul]; exact mul_nonneg hW0 hΦP0)
      _ = Wp * ΦP * V := by ring

/-- Before the steer, the gap between the feedback rate of the new layer and the control is `omega1`
times the difference of the feedback rates of the top two layers. -/
private theorem feedbackIdx_sub_control_blend {j : ℕ} (hj : 1 ≤ j) (pd : ProtocolData) (t : ℝ)
    (y : StageState (j + 1)) :
    Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (Fin.last j) -
        StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
          ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t y =
      StageField.omega1 pd.pr (setupAt pd j).clock ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t *
        (Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (Fin.last j) -
          Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (prevIdx j)) := by
  rw [OldStrainBlend.control_frozen_zero pd.pr (setupAt pd j).P (setupAt pd j).clock _ rfl rfl t y]
  have h1 : Readings.feedback pd.pr.eta (setupAt pd j).P t y (j + 1) =
      Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (Fin.last j) := by
    have := OldStrainBlend.feedback_eq_feedbackIdx pd.pr.eta (setupAt pd j).P t y (Fin.last j)
    simpa only [Fin.val_last] using this
  have h2 : Readings.feedback pd.pr.eta (setupAt pd j).P t y (j + 1 - 1) =
      Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (prevIdx j) := by
    have := OldStrainBlend.feedback_eq_feedbackIdx pd.pr.eta (setupAt pd j).P t y (prevIdx j)
    have hv : (prevIdx j).val + 1 = j + 1 - 1 := by simp only [prevIdx]; omega
    rw [← hv]; exact this
  rw [h1, h2]
  ring

/-- For an admissible design the blend weight `omega1` lies in `[0, 1]`. -/
theorem omega1_mem_unit {P : DesignParams} (hP : P.Admissible) (c : StageClock)
    (F : StageFrozen) (t : ℝ) :
    0 ≤ StageField.omega1 ⟨P.eta, P.eta2⟩ c F t ∧ StageField.omega1 ⟨P.eta, P.eta2⟩ c F t ≤ 1 := by
  unfold StageField.omega1
  set y := c.Gam * (t - F.ta)
  have h0 : 0 ≤ P.eta y := by
    rcases le_or_gt y 0 with hy | hy
    · rw [hP.eta_zero y hy]
    · have := hP.eta_mono hy.le; rwa [hP.eta_zero 0 le_rfl] at this
  have h1 : P.eta y ≤ 1 := by
    rcases le_or_gt 1 y with hy | hy
    · rw [hP.eta_one y hy]
    · have := hP.eta_mono hy.le; rwa [hP.eta_one 1 le_rfl] at this
  constructor <;> linarith

/-- Along the blend, if the feedback difference is at most `Δhi` and the cosine of the new tilt at
least `s0`, then `bcoef` of the new layer has a derivative `b'` with `|b'| ≤ Δhi / s0 · bcoef`. -/
theorem bcoef_rate_blend {P : DesignParams} (hP : P.Admissible) (W : LemmaSWindows) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) (hj : 1 ≤ j) {c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).preField
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).U (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c x)
    (hN : 0 ≤ (setupAt (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j))
    {t : ℝ}
    (ht : t ∈
      Ioo ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c)
    {Δhi s0 : ℝ} (hs0 : 0 < s0)
    (hsin : s0 ≤
      Real.sin (BoxesGrowth.tiltChart
        (setupAt (Protocol.protocolData W.CS P N1 k) j).P (x t) (Fin.last j)))
    (hΔ : |Readings.feedbackIdx (Protocol.protocolData W.CS P N1 k).pr.eta
        (setupAt (Protocol.protocolData W.CS P N1 k) j).P t (x t) (Fin.last j) -
      Readings.feedbackIdx (Protocol.protocolData W.CS P N1 k).pr.eta
        (setupAt (Protocol.protocolData W.CS P N1 k) j).P t (x t) (prevIdx j)| ≤ Δhi) :
    ∃ b' : ℝ, HasDerivAt (fun s ↦
      Readings.bcoef (setupAt (Protocol.protocolData W.CS P N1 k) j).P (x s) (Fin.last j)) b' t ∧
      |b'| ≤ Δhi / s0 * Readings.bcoef (setupAt (Protocol.protocolData W.CS P N1 k) j).P (x t)
          (Fin.last j) := by
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set S := setupAt pd j
  have hth : 0 ≤ pd.th.z2Lo := by
    rw [hpd]; change (0 : ℝ) ≤ Protocol.thresholdsOfRecord.z2Lo;
        norm_num [Protocol.thresholdsOfRecord]
  have hpr : pd.pr = ⟨P.eta, P.eta2⟩ := by rw [hpd]; rfl
  have hxF : ODE.SolvesOn (StageField.fieldWith pd.pr.eta S.P
      (StageField.control pd.pr S.P S.clock (S.frozenWith pd.pr pd.th 0 0 0))) (S.U pd.th) (S.ta
        pd.pr pd.th) c x := by
    have := hx; rwa [RecoverBLeaves.preField_eq_fieldWith] at this
  have hU := hx.mem t (Ioo_subset_Icc_self ht)
  have hζ2 : 0 < Readings.zeta S.P (x t) (Fin.last j) 1 :=
    Along.zeta2_pos_of_mem_Uopen hth hU _ (by simp)
  have hb := Along.hasDerivAt_bcoef hxF ht (Fin.last j) hζ2.ne'
  refine ⟨_, hb, ?_⟩
  rw [feedbackIdx_sub_control_blend hj pd t (x t)]
  have hω : |StageField.omega1 pd.pr S.clock (S.frozenWith pd.pr pd.th 0 0 0) t| ≤ 1 := by
    have h := omega1_mem_unit hP S.clock (S.frozenWith pd.pr pd.th 0 0 0) t
    rw [← hpr] at h
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  have hΔ' : |StageField.omega1 pd.pr S.clock (S.frozenWith pd.pr pd.th 0 0 0) t *
      (Readings.feedbackIdx pd.pr.eta S.P t (x t) (Fin.last j) -
        Readings.feedbackIdx pd.pr.eta S.P t (x t) (prevIdx j))| ≤ Δhi := by
    rw [abs_mul]
    calc _ ≤ 1 * Δhi := mul_le_mul hω hΔ (abs_nonneg _) zero_le_one
      _ = Δhi := one_mul _
  exact GrowthReadings.abs_bcoef_rate_le S.P (x t) hN hζ2 hs0 hsin hΔ'

/-- Cap on the feedback difference of the top two layers in the blend, for given bounds `Wp` on the
previous vorticity and `Φp` on the previous tilt. -/
@[expose] def feedbackDiffCapWith (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ)
    (Wp Φp : ℝ) : ℝ :=
  (∑ k : Fin (j + 1), if k < prevIdx j then
      BlendRates.omOldAbsB cB * sigAt pd k * (Φp + BlendRates.oldTiltSumB cB pd j k) *
        (BlendCaps.vthTopCap cG cB pd j / Real.cos (phiTopHiBlend cG cB pd j) +
          BlendRates.oldTiltSumB cB pd j k * BlendCaps.vthTopCap cG cB pd j /
            (Real.cos (phiTopHiBlend cG cB pd j) * Real.cos (Φp)))
    else 0) +
    Wp * (Φp) * BlendCaps.vthTopCap cG cB pd j /
      Real.cos (phiTopHiBlend cG cB pd j)

/-- In the assumed blend bands, the feedback difference of the top two layers is at most
`feedbackDiffCapWith Wp Φp`. -/
theorem abs_feedbackDiff_le_capWith (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (y : StageState (j + 1)) {Wp Φp : ℝ}
    (hchart : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P y k 1)
    (hw : ∀ k : Fin (j + 1), 0 ≤ Readings.ramp pd.pr.eta (setupAt pd j).P t k ∧
      Readings.ramp pd.pr.eta (setupAt pd j).P t k ≤ 1)
    (hA : (blendBoxes cB pd j).InAssumed y)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hlo : 0 ≤ cB.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hWp : |y.Omega (prevIdx j)| ≤ Wp)
    (hΦP : |tiltIdx (setupAt pd j).P y (prevIdx j)| ≤ Φp)
    (hΦR : |tiltIdx (setupAt pd j).P y (prevIdx j)| ≤ cB.phiPrevR * tiltScaleAt pd j)
    (hcT : 0 < Real.cos (phiTopHiBlend cG cB pd j)) (hphiLo : 0 ≤ phiTopLoBlend cG cB pd j)
    (hphiHi : phiTopHiBlend cG cB pd j ≤ Real.pi / 2)
    (hcP : 0 < Real.cos (Φp)) (hphiP : Φp ≤ Real.pi) :
    |Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (Fin.last j) -
        Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (prevIdx j)| ≤
          feedbackDiffCapWith cG cB pd j Wp Φp := by
  set Q := (setupAt pd j).P
  have hΩold : ∀ k : Fin (j + 1), k < prevIdx j →
      |y.Omega k| ≤ BlendRates.omOldAbsB cB * sigAt pd k := by
    intro k hk
    have hk' : k.val + 2 ≤ j := by rw [Fin.lt_def] at hk; simp only [prevIdx] at hk; omega
    have hb := bound_of_inAssumed_blend hA (spec_OmegaOld_mem_blend cB pd j ⟨k.val, by omega⟩)
    simp only [spec_OmegaOld] at hb
    have hkk : (⟨k.val, by omega⟩ : Fin (j + 1)) = k := Fin.ext rfl
    rw [hkk] at hb
    have hσ := (hsig k (by omega)).le
    rw [abs_le]; constructor
    · have : -(BlendRates.omOldAbsB cB) ≤ cB.carried.omOldLoA := by
        unfold BlendRates.omOldAbsB
        have := neg_abs_le cB.carried.omOldLoA; have :=
          le_max_left |cB.carried.omOldLoA| |cB.carried.omOldHiA|; linarith
      nlinarith [hb.1]
    · have : cB.carried.omOldHiA ≤
          BlendRates.omOldAbsB cB := (le_abs_self _).trans (le_max_right _ _)
      nlinarith [hb.2]
  have hΘ : ∀ k : Fin (j + 1), k < prevIdx j →
      0 ≤ OldStrainState.thetaIdx Q y k (prevIdx j) ∧ |OldStrainState.thetaIdx Q y k (prevIdx j)| ≤
        BlendRates.oldTiltSumB cB pd j k := by
    intro k hk
    have hwin : ∀ l : Fin (j + 1), k < l → l ≤ prevIdx j →
        0 ≤ BoxesGrowth.relTilt Q y l ∧ BoxesGrowth.relTilt Q y l ≤
          cB.carried.vthOldHiA * tiltScaleAt pd l := by
      intro l _ hlp
      have hlj : l.val < j := by have := hlp; simp only [Fin.le_def, prevIdx] at this; omega
      have hb2 := bound_of_inAssumed_blend hA (spec_varthetaAll_mem_blend cB pd j ⟨l.val, hlj⟩)
      have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
      simp only [specVarthetaAll, hcast] at hb2
      rw [← varthetaIdx_eq_relTilt Q y l]
      exact ⟨le_trans (mul_nonneg hlo (hsc l.val (by omega))) hb2.1, hb2.2⟩
    exact OldStrainState.abs_thetaIdx_le Q y k (prevIdx j) hk.le hwin
  have hφprev : |BoxesGrowth.tiltChart Q y (prevIdx j)| ≤ Φp := hΦP
  have hΦ : ∀ k : Fin (j + 1), k < prevIdx j →
      |Real.sin (BoxesGrowth.tiltChart Q y k)| ≤ Φp + BlendRates.oldTiltSumB cB pd j k := by
    intro k hk
    refine Real.abs_sin_le_abs.trans ?_
    have : BoxesGrowth.tiltChart Q y k = BoxesGrowth.tiltChart Q y (prevIdx j) -
        OldStrainState.thetaIdx Q y k (prevIdx j) := by
      unfold OldStrainState.thetaIdx; ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add hφprev (hΘ k hk).2)
  have hstart := vartheta_blendStart_window cG pd j hG
  have hs0 : 0 ≤ tiltScaleAt pd j := hsc j le_rfl
  have hV : |OldStrainState.thetaIdx Q y (prevIdx j) (Fin.last j)| ≤
      BlendCaps.vthTopCap cG cB pd j := by
    have hθ : OldStrainState.thetaIdx Q y (prevIdx j) (Fin.last j) =
        varthetaIdx Q y (Fin.last j) := by
      rw [RecoverBLeaves.varthetaIdx_last hj]; rfl
    rw [hθ]
    exact BlendCaps.abs_vthTop_le_vthTopCap hA hs0 hstart
  have hφtop := tiltTop_window_blend cG cB pd j hj y hG hA hΦR
  have hcT' : Real.cos (phiTopHiBlend cG cB pd j) ≤
      Real.cos (BoxesGrowth.tiltChart Q y (Fin.last j)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (hphiLo.trans hφtop.1)
      (hphiHi.trans (by linarith [Real.pi_pos])) hφtop.2
  have hcP' : Real.cos (Φp) ≤ Real.cos (BoxesGrowth.tiltChart Q y (prevIdx j)) := by
    rw [← Real.cos_abs (BoxesGrowth.tiltChart Q y (prevIdx j))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hphiP hφprev
  have hΦP' : |Real.sin (BoxesGrowth.tiltChart Q y (prevIdx j))| ≤ Φp :=
    Real.abs_sin_le_abs.trans hΦP
  have h := abs_feedbackIdx_top_sub_prev_blend_le hj pd.pr.eta Q t y
    (Ωhi := fun k ↦ BlendRates.omOldAbsB cB * sigAt pd k)
    (Φ := fun k ↦ Φp + BlendRates.oldTiltSumB cB pd j k)
    (Θ := fun k ↦ BlendRates.oldTiltSumB cB pd j k)
    hchart hw hΩold hΦ (fun k hk ↦ (hΘ k hk).2) hV hcT hcT' hcP hcP' hWp hΦP'
  unfold feedbackDiffCapWith
  exact h

/-- `feedbackDiffCapWith` with the recovered blend bounds `omPrevR σ` and `phiPrevR s` for the
previous layer. -/
@[expose] def feedbackDiffCap (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  (∑ k : Fin (j + 1), if k < prevIdx j then
      BlendRates.omOldAbsB cB * sigAt pd k *
          (cB.phiPrevR * tiltScaleAt pd j + BlendRates.oldTiltSumB cB pd j k) *
        (BlendCaps.vthTopCap cG cB pd j / Real.cos (phiTopHiBlend cG cB pd j) +
          BlendRates.oldTiltSumB cB pd j k * BlendCaps.vthTopCap cG cB pd j /
            (Real.cos (phiTopHiBlend cG cB pd j) * Real.cos (cB.phiPrevR * tiltScaleAt pd j)))
    else 0) +
    cB.omPrevR * sigAt pd (j - 1) * (cB.phiPrevR * tiltScaleAt pd j) *
          BlendCaps.vthTopCap cG cB pd j /
      Real.cos (phiTopHiBlend cG cB pd j)

/-- `feedbackDiffCap` is `feedbackDiffCapWith` at the recovered previous-layer bounds. -/
private theorem feedbackDiffCap_eq_capWith (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) :
    feedbackDiffCap cG cB pd j =
      feedbackDiffCapWith cG cB pd j (cB.omPrevR * sigAt pd (j - 1))
        (cB.phiPrevR * tiltScaleAt pd j) := rfl

/-- In the assumed blend bands, the feedback difference of the top two layers is at most
`feedbackDiffCap`. -/
theorem abs_feedbackDiff_le_cap (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (y : StageState (j + 1))
    (hchart : ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P y k 1)
    (hw : ∀ k : Fin (j + 1), 0 ≤ Readings.ramp pd.pr.eta (setupAt pd j).P t k ∧
      Readings.ramp pd.pr.eta (setupAt pd j).P t k ≤ 1)
    (hA : (blendBoxes cB pd j).InAssumed y)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hlo : 0 ≤ cB.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hWp : |y.Omega (prevIdx j)| ≤ cB.omPrevR * sigAt pd (j - 1))
    (hΦP : |tiltIdx (setupAt pd j).P y (prevIdx j)| ≤ cB.phiPrevR * tiltScaleAt pd j)
    (hcT : 0 < Real.cos (phiTopHiBlend cG cB pd j)) (hphiLo : 0 ≤ phiTopLoBlend cG cB pd j)
    (hphiHi : phiTopHiBlend cG cB pd j ≤ Real.pi / 2)
    (hcP : 0 < Real.cos (cB.phiPrevR * tiltScaleAt pd j))
    (hphiP : cB.phiPrevR * tiltScaleAt pd j ≤ Real.pi) :
    |Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (Fin.last j) -
        Readings.feedbackIdx pd.pr.eta (setupAt pd j).P t y (prevIdx j)| ≤
          feedbackDiffCap cG cB pd j := by
  rw [feedbackDiffCap_eq_capWith]
  exact abs_feedbackDiff_le_capWith cG cB pd j hj t y hchart hw hA hG hlo hsc hsig hWp hΦP hΦP hcT
      hphiLo hphiHi hcP hphiP

/-- From the blend windows `StepBWindows` and the rate bounds along a blend trajectory, the readings
`HitsGrowth.StepGReadings` on `[ta, c]` with coefficient bounds `acoefLoBlend`, `aHi`, slope bounds
`usLoBlend`, `usHiBlend` and slope rate `ellB`. -/
theorem blendReadings_of_windows {P : DesignParams} (hP : P.Admissible) (W : LemmaSWindows) (N1 : ℝ)
    (k : ℕ → ℕ) (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    {aHi c μ ra Δhi s0 : ℝ} {x : ℝ → StageState (j + 1)}
    (hW : StepBWindows cG cB (Protocol.protocolData W.CS P N1 k) j aHi c x)
    (hx : ODE.SolvesOn ((setupAt (Protocol.protocolData W.CS P N1 k) j).preField
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).U (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c x)
    (haLo : 0 < acoefLoBlend cG cB (Protocol.protocolData W.CS P N1 k) j)
    (hbLo : 0 < bLoBlend cG cB (Protocol.protocolData W.CS P N1 k) j)
    (hNpos : 0 < (setupAt (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j))
    (hra : ∀ t ∈ Ioo ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
      (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c,
      ∃ a' : ℝ, HasDerivAt (fun s ↦ Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
          (setupAt (Protocol.protocolData W.CS P N1 k) j).P s (x s) (Fin.last j)) a' t ∧
        |a'| ≤ ra * Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
          (setupAt (Protocol.protocolData W.CS P N1 k) j).P t (x t) (Fin.last j))
    (hs0 : 0 < s0)
    (hsin : ∀ t ∈ Ioo ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
            (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c,
      s0 ≤
            Real.sin (BoxesGrowth.tiltChart
              (setupAt (Protocol.protocolData W.CS P N1 k) j).P (x t) (Fin.last j)))
    (hΔ : ∀ t ∈ Ioo ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
            (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c,
      |Readings.feedbackIdx (Protocol.protocolData W.CS P N1 k).pr.eta
          (setupAt (Protocol.protocolData W.CS P N1 k) j).P t (x t) (Fin.last j) -
        Readings.feedbackIdx (Protocol.protocolData W.CS P N1 k).pr.eta
          (setupAt (Protocol.protocolData W.CS P N1 k) j).P t (x t) (prevIdx j)| ≤ Δhi)
    (hμ0 : 0 ≤ μ)
    (hbudget : ra + Δhi / s0 ≤ 2 * μ * (acoefLoBlend cG cB (Protocol.protocolData W.CS P N1 k) j *
      usLoBlend cG cB (Protocol.protocolData W.CS P N1 k) j aHi)) :
    HitsGrowth.StepGReadings (Protocol.protocolData W.CS P N1 k).pr.eta
          (setupAt (Protocol.protocolData W.CS P N1 k) j).P x
      (Fin.last j) ((setupAt (Protocol.protocolData W.CS P N1 k) j).ta
          (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th) c μ
      (acoefLoBlend cG cB (Protocol.protocolData W.CS P N1 k) j) aHi
      (usLoBlend cG cB (Protocol.protocolData W.CS P N1 k) j aHi)
          (usHiBlend cG cB (Protocol.protocolData W.CS P N1 k) j)
      (ellB (Protocol.protocolData W.CS P N1 k) j x) := by
  set pd := Protocol.protocolData W.CS P N1 k
  set S := setupAt pd j
  have ha_pos : ∀ t ∈ Icc (S.ta pd.pr pd.th) c, 0 <
      Readings.acoef pd.pr.eta S.P t (x t) (Fin.last j) :=
    fun t ht ↦ haLo.trans_le (hW.acoef_lo t ht)
  have hb_pos : ∀ t ∈ Icc (S.ta pd.pr pd.th) c, 0 < Readings.bcoef S.P (x t) (Fin.last j) :=
    fun t ht ↦ hbLo.trans_le (hW.bcoef_lo t ht)
  refine ⟨fun t ht ↦ hW.acoef_lo t (Ioo_subset_Icc_self ht), fun t ht ↦
      hW.acoef_hi t (Ioo_subset_Icc_self ht),
    hW.ustar_cont, hW.ustar_lo, hW.ustar_hi, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact differentiableAt_ustar_blend hP W N1 k j hx hNpos ht (ha_pos t (Ioo_subset_Icc_self ht))
      (hb_pos t (Ioo_subset_Icc_self ht))
  · have ht' := Ioo_subset_Icc_self ht
    obtain ⟨a', ha', hra'⟩ := hra t ht
    obtain ⟨b', hb', hrb'⟩ :=
      bcoef_rate_blend hP W N1 k j hj hx hNpos.le ht hs0 (hsin t ht) (hΔ t ht)
    have hu := Along.hasDerivAt_ustar_of (Fin.last j) ha' hb' (ha_pos t ht') (hb_pos t ht')
    have hus : 0 < Readings.ustar pd.pr.eta S.P t (x t) (Fin.last j) :=
      GrowthReadings.ustar_pos _ _ _ _ _ (ha_pos t ht') (hb_pos t ht')
    have hell : ellB pd j x t = (b' / Readings.bcoef S.P (x t) (Fin.last j) -
        a' / Readings.acoef pd.pr.eta S.P t (x t) (Fin.last j)) / 2 := by
      unfold ellB
      rw [hu.deriv, mul_div_cancel_left₀ _ hus.ne']
    rw [hell]
    have hL : acoefLoBlend cG cB pd j * usLoBlend cG cB pd j aHi ≤
        Readings.acoef pd.pr.eta S.P t (x t) (Fin.last j) * Readings.ustar pd.pr.eta S.P t (x t)
          (Fin.last j) :=
      mul_le_mul (hW.acoef_lo t ht') (hW.ustar_lo t ht')
        (by unfold usLoBlend; exact Real.sqrt_nonneg _) (ha_pos t ht').le
    exact GrowthReadings.abs_ell_le (ha_pos t ht') (hb_pos t ht') hra' hrb' hbudget hL hμ0

end BlendReadings
end StageAux
end Skeleton
end AffineCore

end
