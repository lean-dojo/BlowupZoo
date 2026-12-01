/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.TopPairSign

import AffineCore.Skeleton.Framework.StageAux.RecoverBPamp
public import AffineCore.Skeleton.Framework.StageAux.SlopeSurrogate
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
public import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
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
# The amplitude box of the blend from the boxes

We derive the hypotheses of `RecoverBPamp` from the boxes. In the assumed blend boxes, after a
recovered growth run, the coefficient `acoef` of the newest layer lies between `acoefLoBlend` and
`acoefHiBlend`, built from the gradient of the layer below, the tilt bands, the base amplitude and
the older mass `oldMassB`, and `bcoef` is nonnegative. The slope is positive at the start of the
blend. This gives the lower and upper recovery of the amplitude box (`PampTopB_lower_of_boxes`,
`PampTopB_upper_of_boxes`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverBPampBoxes

open Protocol BoxesGeneric TopPairSign HitsGrowth SlopeRatio

/-- The older mass: the bound `(1 + aOldTolA) sigma k ^ 2` summed over the layers `k ≤ j - 2`. -/
@[expose] def oldMassB (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  ∑ k : Fin (j + 1), if k.val + 2 ≤ j then (1 + cB.carried.aOldTolA) * sigAt pd k ^ 2 else 0

/-- The floor on `acoef` of the newest layer during the blend. -/
@[expose] def acoefLoBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  ((1 - cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j) -
    |(setupAt pd j).P.A0| - oldMassB cB pd j) /
    ((setupAt pd j).inp.Nlay * (cG.box.chiHiR * Real.exp cB.rhoTopDriftA))

/-- The relative tilt in the angle chart is `relTilt`. -/
theorem varthetaIdx_eq_relTilt {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1))
    (i : Fin (m + 1)) :
    varthetaIdx P x i = BoxesGrowth.relTilt P x i := by
  unfold varthetaIdx BoxesGrowth.relTilt
  by_cases h : i.val = 0
  · rw [dite_eq_left h, dite_eq_left h, sub_neg_eq_add]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

/-- A blend start in the recovered growth boxes has the relative tilt of the newest layer in
`[vthTopLoR, vthTopHiR]` times the tilt scale. -/
theorem vartheta_blendStart_window (cG : BoxesGrowth.GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j)) :
    cG.box.vthTopLoR * tiltScaleAt pd j ≤
      varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) ∧
      varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) ≤
        cG.box.vthTopHiR * tiltScaleAt pd j := by
  rw [varthetaIdx_eq_relTilt]
  exact ((BoxesGrowth.inRecovered_iff cG.box _ _ _).1 hG).2.2.2.1

/-- In the assumed blend boxes after recovered growth, `bcoef` of the newest layer is
nonnegative. -/
theorem bcoef_top_nonneg_blend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (x : StageState (j + 1)) (hN : 0 ≤ (setupAt pd j).P.Nlay (Fin.last j))
    (hs : 0 ≤ tiltScaleAt pd j) (hletters : cB.phiPrevA + cB.vthTopDriftA ≤ cG.box.vthTopLoR)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x) :
    0 ≤ Readings.bcoef (setupAt pd j).P x (Fin.last j) := by
  have hprev := bound_of_inAssumed_blend hA (spec_phiPrevB_mem cB pd j)
  have hvth := bound_of_inAssumed_blend hA (spec_varthetaTopB_mem cB pd j)
  have hvta := (vartheta_blendStart_window cG pd j hG).1
  have hdiff : varthetaIdx (setupAt pd j).P x (Fin.last j) =
      tiltIdx (setupAt pd j).P x (Fin.last j) - tiltIdx (setupAt pd j).P x (prevIdx j) := by
    exact RecoverBLeaves.varthetaIdx_last hj _ _
  have htop : 0 ≤ tiltIdx (setupAt pd j).P x (Fin.last j) := by
    have h1 : varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) -
        cB.vthTopDriftA * tiltScaleAt pd j ≤
        varthetaIdx (setupAt pd j).P x (Fin.last j) := hvth.1
    have h2 : -(cB.phiPrevA * tiltScaleAt pd j) ≤ tiltIdx (setupAt pd j).P x (prevIdx j) := hprev.1
    rw [hdiff] at h1
    have h3 : (cB.phiPrevA + cB.vthTopDriftA) * tiltScaleAt pd j ≤
        cG.box.vthTopLoR * tiltScaleAt pd j :=
      mul_le_mul_of_nonneg_right hletters hs
    nlinarith
  exact bcoef_nonneg_of_tiltChart_nonneg _ x _ hN htop

/-- A blend start in the recovered growth boxes has positive slope of the newest layer. -/
theorem slope_blendStart_pos (cG : BoxesGrowth.GrowthBoxConsts) (pd : ProtocolData) (j : ℕ)
    (hrLo : 0 < cG.box.rLoR) (hus0 : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0)
    (hS0pos : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp)
    (hPta : Readings.Pamp (blendStart pd j) (Fin.last j) = (setupAt pd j).inp.target)
    (hS0 : (BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp ≤ (setupAt pd j).inp.target)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j)) :
    0 < Readings.slope (blendStart pd j) (Fin.last j) := by
  set F := BoxesGrowth.Frozen.ofStage cG.cap pd j
  have hr := (((BoxesGrowth.inRecovered_iff cG.box _ F _).1 hG).2.2.2.2.2.2.2.2.1).1
  have hΘ : (blendStart pd j).Theta (Fin.last j) ≤ -(F.seedAmp / 2) := by
    unfold Readings.Pamp at hPta
    linarith
  rw [SlopeSurrogate.slopeRatio_eq_of_le (Fin.last j) hΘ, le_div_iff₀ hus0] at hr
  exact (mul_pos hrLo hus0).trans_le hr

/-- In the assumed blend boxes after recovered growth, `acoef` of the newest layer is at least
`acoefLoBlend`. -/
theorem acoef_top_ge_blend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (x : StageState (j + 1))
    (hz2th : 0 ≤ pd.th.z2Lo) (hlenth : 0 ≤ pd.th.lenLo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hUta : blendStart pd j ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hw : Readings.ramp pd.pr.eta (setupAt pd j).P t (prevIdx j) = 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (haPrev : cB.carried.aPrevTolA ≤ 1) (hchiHi : 0 < cG.box.chiHiR)
    (hang0 : 0 ≤ (cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j)
    (hangHi : (cG.box.vthTopHiR + cB.vthTopDriftA) * tiltScaleAt pd j ≤ Real.pi / 2)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hnum : 0 ≤ (1 - cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
        Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j) - |(setupAt pd j).P.A0| -
          oldMassB cB pd j)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x) :
    acoefLoBlend cG cB pd j ≤ Readings.acoef pd.pr.eta (setupAt pd j).P t x (Fin.last j) := by
  set Q := (setupAt pd j).P
  have hvth := bound_of_inAssumed_blend hA (spec_varthetaTopB_mem cB pd j)
  have hrho := bound_of_inAssumed_blend hA (spec_rhoDriftTopB_mem cB pd j)
  obtain ⟨hvtaLo, hvtaHi⟩ := vartheta_blendStart_window cG pd j hG
  have hchita := (((BoxesGrowth.inRecovered_iff cG.box _ _ _).1 hG).2.2.2.2.2.1).2
  have hζta_pos : 0 < ‖Readings.zeta Q (blendStart pd j) (Fin.last j)‖ :=
    hlenth.trans_lt (hUta (Fin.last j)).2.1
  have hζ_pos : 0 < ‖Readings.zeta Q x (Fin.last j)‖ := hlenth.trans_lt (hU (Fin.last j)).2.1
  have hlen : ‖Readings.zeta Q x (Fin.last j)‖ ≤ cG.box.chiHiR * Real.exp cB.rhoTopDriftA := by
    have hd : Readings.rho Q x (Fin.last j) - Readings.rho Q (blendStart pd j) (Fin.last j) ≤
        cB.rhoTopDriftA := hrho.2
    unfold Readings.rho at hd
    have h1 : Real.log ‖Readings.zeta Q x (Fin.last j)‖ ≤ Real.log cG.box.chiHiR +
        cB.rhoTopDriftA := by
      have := Real.log_le_log hζta_pos hchita
      linarith
    calc ‖Readings.zeta Q x (Fin.last j)‖ =
          Real.exp (Real.log ‖Readings.zeta Q x (Fin.last j)‖) := (Real.exp_log hζ_pos).symm
      _ ≤ Real.exp (Real.log cG.box.chiHiR + cB.rhoTopDriftA) := Real.exp_le_exp.2 h1
      _ = cG.box.chiHiR * Real.exp cB.rhoTopDriftA := by rw [Real.exp_add, Real.exp_log hchiHi]
  have hv1 : varthetaIdx Q (blendStart pd j) (Fin.last j) - cB.vthTopDriftA * tiltScaleAt pd j ≤
      varthetaIdx Q x (Fin.last j) := hvth.1
  have hv2 : varthetaIdx Q x (Fin.last j) ≤
      varthetaIdx Q (blendStart pd j) (Fin.last j) + cB.vthTopDriftA * tiltScaleAt pd j := hvth.2
  exact SteerAcoefState.acoef_top_ge_of_bounds cB.carried pd j hj t x hz2th hU hη hw hN hNP
      haPrev hsig hang0
    hangHi ⟨by nlinarith, by nlinarith⟩
    (bound_of_inAssumed_blend hA (spec_AratioPrev_mem_blend cB pd j))
    (fun i ↦ bound_of_inAssumed_blend hA (spec_AratioOld_mem_blend cB pd j i)) hlen hnum

/-- Lower recovery of the amplitude box of the newest layer during the blend, from the boxes. -/
theorem PampTopB_lower_of_boxes (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) {c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th)
      ((setupAt pd j).ta pd.pr pd.th) c x)
    (hxa : x ((setupAt pd j).ta pd.pr pd.th) = blendStart pd j)
    (hPta : (setupAt pd j).growthAmp pd.pr pd.th ((setupAt pd j).ta pd.pr pd.th) =
      (setupAt pd j).inp.target)
    (hA : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c, (blendBoxes cB pd j).InAssumed (x t))
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hUta : blendStart pd j ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hz2th : 0 ≤ pd.th.z2Lo) (hlenth : 0 ≤ pd.th.lenLo)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hw : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
      Readings.ramp pd.pr.eta (setupAt pd j).P t (prevIdx j) = 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (haPrev : cB.carried.aPrevTolA ≤ 1) (hchiHi : 0 < cG.box.chiHiR) (hs : 0 ≤ tiltScaleAt pd j)
    (hang0 : 0 ≤ (cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j)
    (hangHi : (cG.box.vthTopHiR + cB.vthTopDriftA) * tiltScaleAt pd j ≤ Real.pi / 2)
    (hphi : cB.phiPrevA + cB.vthTopDriftA ≤ cG.box.vthTopLoR)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hnum : 0 < (1 - cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
        Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j) - |(setupAt pd j).P.A0| -
          oldMassB cB pd j)
    (hrLo : 0 < cG.box.rLoR) (hus0 : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0)
    (hS0pos : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp)
    (hS0 : (BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp ≤ (setupAt pd j).inp.target)
    (hlo : cB.pTopLoR ≤ 1) :
    ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
      (specPampTopB cB pd j).lo' ≤ (specPampTopB cB pd j).f (x t) := by
  have htarget : 0 < (setupAt pd j).inp.target := by linarith
  have hPa : Readings.Pamp (x ((setupAt pd j).ta pd.pr pd.th)) (Fin.last j) =
      (setupAt pd j).inp.target := by
    rw [hxa]; exact hPta
  have haLo : 0 < acoefLoBlend cG cB pd j := by
    unfold acoefLoBlend
    exact div_pos hnum (mul_pos hN (mul_pos hchiHi (Real.exp_pos _)))
  refine RecoverBPamp.PampTop_lower cB pd j hx hPa htarget ?_ ?_ ?_ hlo
  · have hxa' : x (StageSetup.ta pd.pr pd.th (Readout.stageSetup pd j)) = blendStart pd j := hxa
    rw [hxa']
    exact slope_blendStart_pos cG pd j hrLo hus0 hS0pos (by rw [← hxa]; exact hPa) hS0 hG
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    exact haLo.trans_le (acoef_top_ge_blend cG cB pd j hj t (x t) hz2th hlenth (hx.mem t ht')
        hUta hη (hw t ht')
      hN hNP haPrev hchiHi hang0 hangHi hsig hnum.le hG (hA t ht'))
  · intro t ht
    exact bcoef_top_nonneg_blend cG cB pd j hj (x t) (by rw [hNP]; exact hN.le) hs hphi hG
        (hA t (Ioo_subset_Icc_self ht))

/-- The ceiling on `acoef` of the newest layer during the blend. -/
@[expose] def acoefHiBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  ((1 + cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      Real.sin ((cG.box.vthTopHiR + cB.vthTopDriftA) * tiltScaleAt pd j) +
    |(setupAt pd j).P.A0| + oldMassB cB pd j) /
    ((setupAt pd j).inp.Nlay * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA)))

/-- In the assumed blend boxes after recovered growth, `acoef` of the newest layer is at most
`acoefHiBlend`. -/
theorem acoef_top_le_blend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (x : StageState (j + 1)) (hz2th : 0 ≤ pd.th.z2Lo)
    (hlenth : 0 ≤ pd.th.lenLo)
    (hU : x ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (hchiLo : 0 < cG.box.chiLoR)
    (hang0 : 0 ≤ (cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j)
    (hangHi : (cG.box.vthTopHiR + cB.vthTopDriftA) * tiltScaleAt pd j ≤ Real.pi / 2)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hA : (blendBoxes cB pd j).InAssumed x) :
    Readings.acoef pd.pr.eta (setupAt pd j).P t x (Fin.last j) ≤ acoefHiBlend cG cB pd j := by
  set Q := (setupAt pd j).P
  have hvth := bound_of_inAssumed_blend hA (spec_varthetaTopB_mem cB pd j)
  have hrho := bound_of_inAssumed_blend hA (spec_rhoDriftTopB_mem cB pd j)
  obtain ⟨hvtaLo, hvtaHi⟩ := vartheta_blendStart_window cG pd j hG
  have hchita := (((BoxesGrowth.inRecovered_iff cG.box _ _ _).1 hG).2.2.2.2.2.1).1
  have hζ_pos : 0 < ‖Readings.zeta Q x (Fin.last j)‖ := hlenth.trans_lt (hU (Fin.last j)).2.1
  have hlen : cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA) ≤ ‖Readings.zeta Q x (Fin.last j)‖ := by
    have hd : -cB.rhoTopDriftA ≤ Readings.rho Q x (Fin.last j) -
        Readings.rho Q (blendStart pd j) (Fin.last j) := hrho.1
    unfold Readings.rho at hd
    have h1 : Real.log cG.box.chiLoR + -cB.rhoTopDriftA ≤
        Real.log ‖Readings.zeta Q x (Fin.last j)‖ := by
      have := Real.log_le_log hchiLo hchita
      linarith
    calc cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA) =
          Real.exp (Real.log cG.box.chiLoR + -cB.rhoTopDriftA) := by
          rw [Real.exp_add, Real.exp_log hchiLo]
      _ ≤ Real.exp (Real.log ‖Readings.zeta Q x (Fin.last j)‖) := Real.exp_le_exp.2 h1
      _ = ‖Readings.zeta Q x (Fin.last j)‖ := Real.exp_log hζ_pos
  have hv1 : varthetaIdx Q (blendStart pd j) (Fin.last j) - cB.vthTopDriftA * tiltScaleAt pd j ≤
      varthetaIdx Q x (Fin.last j) := hvth.1
  have hv2 : varthetaIdx Q x (Fin.last j) ≤
      varthetaIdx Q (blendStart pd j) (Fin.last j) + cB.vthTopDriftA * tiltScaleAt pd j := hvth.2
  exact SteerAcoefState.acoef_top_le_of_bounds cB.carried pd j hj t x hz2th hU hη hN hNP
      hsig hang0 hangHi
    (mul_pos hchiLo (Real.exp_pos _)) ⟨by nlinarith, by nlinarith⟩
    (bound_of_inAssumed_blend hA (spec_AratioPrev_mem_blend cB pd j))
    (fun i ↦ bound_of_inAssumed_blend hA (spec_AratioOld_mem_blend cB pd j i)) hlen

/-- Upper recovery of the amplitude box of the newest layer during the blend, from the boxes and the
cap `e^{acoefHiBlend (1 + slopeMu) ustar0 blendLen / Gam} ≤ pTopHiR`. -/
theorem PampTopB_upper_of_boxes (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (hj : 1 ≤ j) {c : ℝ} {x : ℝ → StageState (j + 1)}
    (hc : c ∈ Icc ((setupAt pd j).ta pd.pr pd.th) ((setupAt pd j).t1 pd.pr pd.th))
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th)
      ((setupAt pd j).ta pd.pr pd.th) c x)
    (hxa : x ((setupAt pd j).ta pd.pr pd.th) = blendStart pd j)
    (hPta : (setupAt pd j).growthAmp pd.pr pd.th ((setupAt pd j).ta pd.pr pd.th) =
      (setupAt pd j).inp.target)
    (htarget : 0 < (setupAt pd j).inp.target)
    (hA : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c, (blendBoxes cB pd j).InAssumed (x t))
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt pd j).P
      (BoxesGrowth.Frozen.ofStage cG.cap pd j)).InRecovered
      (blendStart pd j))
    (hUta : blendStart pd j ∈ StageField.Uopen pd.th (setupAt pd j).P)
    (hz2th : 0 ≤ pd.th.z2Lo) (hlenth : 0 ≤ pd.th.lenLo)
    (hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1)
    (hw : ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
      Readings.ramp pd.pr.eta (setupAt pd j).P t (prevIdx j) = 1)
    (hN : 0 < (setupAt pd j).inp.Nlay)
    (hNP : (setupAt pd j).P.Nlay (Fin.last j) = (setupAt pd j).inp.Nlay)
    (haPrev : cB.carried.aPrevTolA ≤ 1) (hchiHi : 0 < cG.box.chiHiR) (hchiLo : 0 < cG.box.chiLoR)
    (hs : 0 ≤ tiltScaleAt pd j)
    (hang0 : 0 ≤ (cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j)
    (hangHi : (cG.box.vthTopHiR + cB.vthTopDriftA) * tiltScaleAt pd j ≤ Real.pi / 2)
    (hphi : cB.phiPrevA + cB.vthTopDriftA ≤ cG.box.vthTopLoR)
    (hsig : ∀ k : Fin (j + 1), k.val + 1 ≤ j → 0 < sigAt pd k)
    (hnum : 0 < (1 - cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
        Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j) - |(setupAt pd j).P.A0| -
          oldMassB cB pd j)
    (hrLo : 0 < cG.box.rLoR) (hus0 : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0)
    (hS0pos : 0 < (BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp)
    (hS0 : (BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp ≤ (setupAt pd j).inp.target)
    (hus0B : ustarAt pd j = (BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0)
    (hS0B : seedAmpAt pd j = (BoxesGrowth.Frozen.ofStage cG.cap pd j).seedAmp)
    (hmuA : 0 ≤ 1 + cB.slopeMu) (haHi0 : 0 ≤ acoefHiBlend cG cB pd j)
    (hcap : Real.exp (acoefHiBlend cG cB pd j *
      ((1 + cB.slopeMu) * (BoxesGrowth.Frozen.ofStage cG.cap pd j).ustar0) *
        ((setupAt pd j).inp.blendLen / (setupAt pd j).inp.Gam)) ≤ cB.pTopHiR) :
    ∀ t ∈ Icc ((setupAt pd j).ta pd.pr pd.th) c,
      (specPampTopB cB pd j).f (x t) ≤ (specPampTopB cB pd j).hi' := by
  set F := BoxesGrowth.Frozen.ofStage cG.cap pd j
  have hPa : Readings.Pamp (x ((setupAt pd j).ta pd.pr pd.th)) (Fin.last j) =
      (setupAt pd j).inp.target := by
    rw [hxa]; exact hPta
  have haLo : 0 < acoefLoBlend cG cB pd j := by
    unfold acoefLoBlend
    exact div_pos hnum (mul_pos hN (mul_pos hchiHi (Real.exp_pos _)))
  have hua : 0 < Readings.slope (x ((setupAt pd j).ta pd.pr pd.th)) (Fin.last j) := by
    rw [hxa]
    exact slope_blendStart_pos cG pd j hrLo hus0 hS0pos (by rw [← hxa]; exact hPa) hS0 hG
  have hac : ∀ t ∈ Ioo ((setupAt pd j).ta pd.pr pd.th) c,
      0 < Readings.acoef pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j) := fun t ht ↦
    haLo.trans_le (acoef_top_ge_blend cG cB pd j hj t (x t) hz2th hlenth
      (hx.mem t (Ioo_subset_Icc_self ht)) hUta hη
      (hw t (Ioo_subset_Icc_self ht)) hN hNP haPrev hchiHi hang0 hangHi hsig hnum.le hG
        (hA t (Ioo_subset_Icc_self ht)))
  have hbc : ∀ t ∈ Ioo ((setupAt pd j).ta pd.pr pd.th) c, 0 ≤
      Readings.bcoef (setupAt pd j).P (x t) (Fin.last j) :=
    fun t ht ↦ bcoef_top_nonneg_blend cG cB pd j hj (x t) (by rw [hNP]; exact hN.le) hs hphi hG
      (hA t (Ioo_subset_Icc_self ht))
  obtain ⟨ hΘ0, hΩ0 ⟩ := RecoverBPamp.blendStart_signs _ htarget hPa hua
  have hmono := Pamp_monotoneOn hx (Fin.last j) hac hbc hΘ0 hΩ0
  have hsg := pair_neg_of_solvesOn hx (Fin.last j) hac hbc hΘ0 hΩ0
  set hi : ℝ := acoefHiBlend cG cB pd j * ((1 + cB.slopeMu) * F.ustar0)
  have hhi0 : 0 ≤ hi := mul_nonneg haHi0 (mul_nonneg hmuA hus0.le)
  have hrate : ∀ t ∈ Ioo ((setupAt pd j).ta pd.pr pd.th) c,
      Readings.acoef pd.pr.eta (setupAt pd j).P t (x t) (Fin.last j) * Readings.slope (x t)
        (Fin.last j) ≤ hi := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have haHi := acoef_top_le_blend cG cB pd j hj t (x t) hz2th hlenth (hx.mem t ht') hη hN hNP
        hchiLo hang0 hangHi
      hsig hG (hA t ht')
    have hP : F.seedAmp ≤ Readings.Pamp (x t) (Fin.last j) :=
      (hS0.trans hPa.symm.le).trans (hmono ⟨le_rfl, ht'.1.trans ht'.2⟩ ht' ht'.1)
    have hΘ : (x t).Theta (Fin.last j) ≤ -(F.seedAmp / 2) := by
      unfold Readings.Pamp at hP; linarith
    have hr := (bound_of_inAssumed_blend (hA t ht') (spec_slopeRatioB_mem cB pd j)).2
    change SlopeRatio.slopeRatio (ustarAt pd j) (seedAmpAt pd j) (Fin.last j) (x t) ≤
        1 + cB.slopeMu at hr
    rw [hus0B, hS0B, SlopeSurrogate.slopeRatio_eq_of_le (Fin.last j) hΘ, div_le_iff₀ hus0] at hr
    exact mul_le_mul haHi hr (hsg t ht').2.2.2.le haHi0
  have hcap' : Real.exp (hi * ((setupAt pd j).inp.blendLen / (setupAt pd j).inp.Gam)) ≤
      cB.pTopHiR := hcap
  exact RecoverBPamp.PampTop_upper cB pd j hc hx hPa htarget hua hac hbc hhi0 hrate hcap'

end RecoverBPampBoxes
end StageAux
end Skeleton
end AffineCore
