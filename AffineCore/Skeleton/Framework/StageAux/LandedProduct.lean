/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts

public import AffineCore.Skeleton.Framework.StageAux.GainInputs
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The landed gradient size of a new layer

We bound the product `Pamp · ‖ζ‖` of the newest layer at the end `tb` of its stage, which is the
size of the gradient it leaves behind divided by its frequency. `raw_windows` collects the windows
of the steer and the blend from the model statement `SteerReductionModelStatement`: the log gain of
`Pamp` over the steer lies in `[I0 - a, vbar + a]`, the covector length changes by a factor in
`[1 - b, 3/2 + b]`, and at `tOne` the log gain over the target and the covector length are within
`kBlendGain εs` and `kChi1 εs` of `1`.

`product_landed_floor` and `product_landed_ceiling` combine these into
`(1 - kAmpLand εs) e^{1 + I0} target ≤ Pamp ‖ζ‖` and
`Pamp ‖ζ‖ ≤ (3/2 + kAmpLand εs) e^{1 + vbar + kAmpLand εs} target`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace LandedProduct

open Protocol Protocol.StageSetup Leaves StageAnalysis GainAtFamily

/-- In standing, with the stage conclusions and the closed Section 4 statements, the selected
readout `Rsel d` has a steer log gain of `Pamp` in `[I0 - a, vbar + a]`, a steer ratio of covector
lengths in `[1 - b, 3/2 + b]`, a blend log gain within `kBlendGain εs` of `1` and a covector length
at `tOne` within `kChi1 εs` of `1`, for some small `a, b ≥ 0`. -/
private theorem raw_windows (d : LeafData) (hst : GenStanding d) {Rb : LeafData → StageBoxLists}
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((Rb d).runData d.pd d.j))
    (hCS : CloseStatements) (hmodel : SteerReductionModelStatement) :
    ∃ a b : ℝ, 0 ≤ a ∧
      a + d.L.kBlendGain * d.epsS + d.L.kChi1 * d.epsS ≤ d.L.kAmpLand / 2 * d.epsS ∧
      0 ≤ b ∧ b + d.L.kChi1 * d.epsS ≤ d.L.kAmpLand / 2 * d.epsS ∧
      (I0 - a ≤ Real.log ((Rsel d).Pamp (d.j + 1) (d.S.tB (d.j + 1))) -
          Real.log ((Rsel d).Pamp (d.j + 1) (d.S.tOne (d.j + 1))) ∧
        Real.log ((Rsel d).Pamp (d.j + 1) (d.S.tB (d.j + 1))) -
          Real.log ((Rsel d).Pamp (d.j + 1) (d.S.tOne (d.j + 1))) ≤ d.W.vbar + a) ∧
      (1 - b ≤ ‖(Rsel d).zeta (d.j + 1) (d.S.tB (d.j + 1))‖ /
          ‖(Rsel d).zeta (d.j + 1) (d.S.tOne (d.j + 1))‖ ∧
        ‖(Rsel d).zeta (d.j + 1) (d.S.tB (d.j + 1))‖ /
          ‖(Rsel d).zeta (d.j + 1) (d.S.tOne (d.j + 1))‖ ≤ 3 / 2 + b) ∧
      (1 - d.L.kBlendGain * d.epsS ≤
          Real.log ((Rsel d).Pamp (d.j + 1) (d.S.tOne (d.j + 1))) -
            Real.log (Readout.stageSetup d.pd d.j).inp.target ∧
        Real.log ((Rsel d).Pamp (d.j + 1) (d.S.tOne (d.j + 1))) -
            Real.log (Readout.stageSetup d.pd d.j).inp.target ≤ 1 + d.L.kBlendGain * d.epsS) ∧
      (1 - d.L.kChi1 * d.epsS ≤ ‖(Rsel d).zeta (d.j + 1) (d.S.tOne (d.j + 1))‖ ∧
        ‖(Rsel d).zeta (d.j + 1) (d.S.tOne (d.j + 1))‖ ≤ 1 + d.L.kChi1 * d.epsS) ∧
      0 < (Readout.stageSetup d.pd d.j).inp.target ∧
      0 < (Rsel d).Pamp (d.j + 1) (d.S.tB (d.j + 1)) := by
  obtain ⟨hHyp, hblend, hP1, hPb⟩ := GainInputs.gain_inputs_of_standing d hst hC hCS
  have hΓin : 0 < (Readout.inputs d.pd d.j).Gam := by
    have h : 0 < (readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have hΛin : 0 < (Readout.inputs d.pd d.j).Lam := by
    have h : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hst.sched.Lam_pos
    rw [ReadoutDict.readout_Lam_succ] at h
    exact h
  have hnd : NoDefaultRuns d.pd.pr d.pd.th (Readout.stageSetup d.pd (d.j + 1 - 1)) := by
    rw [Nat.add_sub_cancel]
    exact ⟨hC.noDefault.1, hC.noDefault.2.1, hC.noDefault.2.2.1, hC.noDefault.2.2.2.1⟩
  have hMH := hmodel d.W d.L d.P d.eps d.epsS d.N1 d.k hst.hW hst.hL hst.hDom hst.hP hst.hPW hst.hε
    hst.hεle hst.hεs hst.hsmall hst.hk hst.hschedF (d.j + 1) (Readout.lam d.pd d.j)
    (d.S.tB (d.j + 1)) hnd hHyp
  have hΓ : 0 < (Rsel d).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
  have hD : 0 < 1 + d.L.kRed + d.L.kChi1 + d.L.kW0 + d.L.kV0 := by
    linarith [hst.hL.kRed_pos, hst.hL.kChi1_pos, hst.hL.kW0_pos, hst.hL.kV0_pos]
  have hδ : 0 < (1 + d.L.kRed + d.L.kChi1 + d.L.kW0 + d.L.kV0) * d.epsS := mul_pos hD hst.hεs
  have htB := tB_eq_tOne_add d
  have hΓne : d.S.Gam d.P d.N1 d.k (d.j + 1) ≠ 0 := ne_of_gt hst.sched.Gam_pos
  have hend : (Rsel d).Gam d.P d.N1 d.k (d.j + 1) * (d.S.tB (d.j + 1) - d.S.tOne (d.j + 1)) =
      1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹ := by
    change d.S.Gam d.P d.N1 d.k (d.j + 1) * _ = _
    rw [htB, add_sub_cancel_left, mul_div_cancel₀ _ hΓne]
  have ht1 : d.S.tOne (d.j + 1) ≤ d.S.tB (d.j + 1) := by
    rw [htB]
    have : 0 < (1 + (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹) /
        d.S.Gam d.P d.N1 d.k (d.j + 1) :=
      div_pos (add_pos one_pos (inv_pos.mpr hΛin)) hst.sched.Gam_pos
    linarith
  have hone :
      1 ≤ (Rsel d).Gam d.P d.N1 d.k (d.j + 1) * (d.S.tB (d.j + 1) - d.S.tOne (d.j + 1)) := by
    rw [hend]; have : 0 < (SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1))⁻¹ := inv_pos.mpr hΛin
    linarith
  obtain ⟨K₁, δ₁, hK₁, -, hitem₁, -, -, hdom₁, hδ₁⟩ := hst.hML.landingGain
  obtain ⟨K₂, δ₂, hK₂, -, hitem₂, -, -, -, -, hdom₂, hδ₂⟩ := hst.hML.C12
  have hg := SteerClosedFacts.landing_gain_window (W := d.W) (lam := Readout.lam d.pd d.j) hΓ hitem₁
    hδ hδ₁ hMH ht1 hone
  have hχ := SteerClosedFacts.chi_dip_window (lam := Readout.lam d.pd d.j) hΓ hitem₂ hδ hδ₂ hMH
    ⟨ht1, le_rfl⟩ hone
  have htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target := by
    have h1 : (Readout.stageSetup d.pd d.j).inp.seed < 0 := hst.growthFacts.seed_neg
    have h2 : -(Readout.stageSetup d.pd d.j).inp.seed < (Readout.stageSetup d.pd d.j).inp.target :=
      hst.growthFacts.seed_lt_target
    linarith
  have hl : Readout.lam d.pd d.j ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax :=
    lam_mem_Icc hC
  have htA : d.S.tA (d.j + 1) = Readout.tA d.pd d.j := by rfl
  have hwA :
      Readout.tIn d.pd d.j ≤ Readout.tA d.pd d.j ∧ Readout.tA d.pd d.j ≤ Readout.tB d.pd d.j :=
    ⟨(tin_lt_ta hC).le, ta_le_tb_inst d hΓin hΛin⟩
  have hv := hC.family_eq_growth _ hl ⟨(tin_lt_ta hC).le, le_rfl⟩
  have hhit := hC.hit
  unfold StageSetup.growthAmp Readings.Pamp at hhit
  have hPA :
      (Rsel d).Pamp (d.j + 1) (d.S.tA (d.j + 1)) = (Readout.stageSetup d.pd d.j).inp.target := by
    simp only [pd_eq] at hwA hv hhit ⊢
    have h := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k
      (Readout.lam (protocolData d.W.CS d.P d.N1 d.k) d.j) hwA (Fin.last d.j)
    rw [Fin.val_last] at h
    unfold SkeletonReadout.Pamp Rsel
    simp only [pd_eq]
    rw [htA, pd_eq, h]
    rw [← hhit]
    exact congrArg (fun y : StageState (d.j + 1) ↦ -y.Theta (Fin.last d.j)) hv
  obtain ⟨hb1, hb2⟩ := hblend
  simp only [Window.relTol] at hb1 hb2
  rw [hPA, Real.log_div hP1.ne' htarget.ne'] at hb1 hb2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hχ1, -⟩ := hHyp
  dsimp only [Window.relTol, Window.Mem, chiOne] at hχ1
  set D : ℝ := 1 + d.L.kRed + d.L.kChi1 + d.L.kW0 + d.L.kV0
  have hεs := hst.hεs
  have hsum : K₁ * (D * d.epsS) + d.L.kBlendGain * d.epsS + d.L.kChi1 * d.epsS ≤
      d.L.kAmpLand / 2 * d.epsS := by
    rw [← mul_assoc, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right hdom₁ hεs.le
  have hb1' : K₂ * (D * d.epsS) + d.L.kChi1 * d.epsS ≤ d.L.kAmpLand / 2 * d.epsS := by
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right hdom₂ hεs.le
  exact ⟨K₁ * (D * d.epsS), K₂ * (D * d.epsS), mul_nonneg hK₁ hδ.le, hsum, mul_nonneg hK₂ hδ.le,
    hb1', hg, hχ, ⟨hb1, hb2⟩, hχ1, htarget, hPb⟩

/-- Lower bound on the landed product: `Pamp · ‖ζ‖` of the newest layer at `tb` is at least
`(1 - kAmpLand εs) e^{1 + I0}` times the target amplitude. -/
theorem product_landed_floor (d : LeafData) (hst : GenStanding d) {Rb : LeafData → StageBoxLists}
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((Rb d).runData d.pd d.j))
    (hCS : CloseStatements) (hmodel : SteerReductionModelStatement) :
    (1 - d.L.kAmpLand * d.epsS) * Real.exp (1 + I0) * (Readout.stageSetup d.pd d.j).inp.target ≤
      Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j) *
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
            ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j)‖ := by
  obtain ⟨a, b, ha0, hsum, hb0, hb1, ⟨hg1, -⟩, ⟨hr1, -⟩, ⟨hbl1, -⟩, ⟨hχ1, -⟩, hT, hPb⟩ :=
    raw_windows d hst hC hCS hmodel
  have hΓin : 0 < (Readout.inputs d.pd d.j).Gam := by
    have h : 0 < (readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have hΛin : 0 < (Readout.inputs d.pd d.j).Lam := by
    have h : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hst.sched.Lam_pos
    rw [ReadoutDict.readout_Lam_succ] at h
    exact h
  obtain ⟨-, hΘ, hζ⟩ := Rsel_top_at_tB d hΓin hΛin hC
  set A : ℝ := d.L.kAmpLand * d.epsS with hA
  set c : ℝ := d.L.kChi1 * d.epsS
  set Pb : ℝ := (Rsel d).Pamp (d.j + 1) (d.S.tB (d.j + 1)) with hPbdef
  set P1 : ℝ := (Rsel d).Pamp (d.j + 1) (d.S.tOne (d.j + 1))
  set χb : ℝ := ‖(Rsel d).zeta (d.j + 1) (d.S.tB (d.j + 1))‖
  set χ1 : ℝ := ‖(Rsel d).zeta (d.j + 1) (d.S.tOne (d.j + 1))‖
  set T : ℝ := (Readout.stageSetup d.pd d.j).inp.target
  have hε1 : c ≤ 1 / 2 := hst.hsmall.halfChi1
  have hc0 : 0 ≤ c := mul_nonneg hst.hL.kChi1_pos.le hst.hεs.le
  have hkB : 0 ≤ d.L.kBlendGain * d.epsS := mul_nonneg hst.hL.kBlendGain_pos.le hst.hεs.le
  have hχ1pos : 0 < χ1 := by linarith
  have hA1 : 0 < 1 - A := by
    have h := hst.hsmall.clock_window.1
    have hσ : 0 < d.W.cSig := Real.exp_pos _
    have hE : 0 < Real.exp (1 + I0) := Real.exp_pos _
    by_contra hneg
    have : (1 - d.L.kAmpLand * d.epsS) * Real.exp (1 + I0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by rw [hA] at hneg; linarith) hE.le
    linarith
  set a' : ℝ := a + d.L.kBlendGain * d.epsS with ha'
  have hP : T * Real.exp (1 + I0) * (1 - a') ≤ Pb := by
    have hlog : Real.log T + (1 + I0) - a' ≤ Real.log Pb := by rw [ha']; linarith
    have h1 : Real.exp (Real.log T + (1 + I0) - a') ≤ Pb := by
      calc Real.exp (Real.log T + (1 + I0) - a') ≤ Real.exp (Real.log Pb) :=
            Real.exp_le_exp.2 hlog
        _ = Pb := Real.exp_log hPb
    have hexp : Real.exp (Real.log T + (1 + I0) - a') = T * Real.exp (1 + I0) * Real.exp (-a') := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hT]
    have h2 : T * Real.exp (1 + I0) * (1 - a') ≤ T * Real.exp (1 + I0) * Real.exp (-a') :=
      mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg a') (by positivity)
    rw [← hexp] at h2
    exact h2.trans h1
  have hZ : 1 - (b + c) ≤ χb := by
    have h1 : (1 - b) * χ1 ≤ χb := by
      have := (le_div_iff₀ hχ1pos).1 hr1
      linarith
    have h2 : (1 - b) * (1 - c) ≤ (1 - b) * χ1 :=
      mul_le_mul_of_nonneg_left hχ1 (by linarith)
    nlinarith
  have hprod : (1 - A) * Real.exp (1 + I0) * T ≤ Pb * χb := by
    have h3 : (1 - a') * (1 - (b + c)) ≥ 1 - A := by nlinarith
    calc (1 - A) * Real.exp (1 + I0) * T
        ≤ (1 - a') * (1 - (b + c)) * Real.exp (1 + I0) * T := by gcongr
      _ = (T * Real.exp (1 + I0) * (1 - a')) * (1 - (b + c)) := by ring
      _ ≤ Pb * χb := mul_le_mul hP hZ (by linarith) hPb.le
  have hPb' : Pb = Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j) := by
    rw [hPbdef]; unfold SkeletonReadout.Pamp Readings.Pamp; rw [hΘ]
  rw [← hPb', ← hζ]
  exact hprod

/-- Upper bound on the landed product: `Pamp · ‖ζ‖` of the newest layer at `tb` is at most
`(3/2 + kAmpLand εs) e^{1 + vbar + kAmpLand εs}` times the target amplitude. -/
theorem product_landed_ceiling (d : LeafData) (hst : GenStanding d) {Rb : LeafData → StageBoxLists}
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((Rb d).runData d.pd d.j))
    (hCS : CloseStatements) (hmodel : SteerReductionModelStatement) :
    Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j) *
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
            ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j)‖ ≤
      (3 / 2 + d.L.kAmpLand * d.epsS) * Real.exp (1 + d.W.vbar + d.L.kAmpLand * d.epsS) *
        (Readout.stageSetup d.pd d.j).inp.target := by
  obtain ⟨a, b, _, hsum, hb0, hb1, ⟨-, hg2⟩, ⟨hr1, hr2⟩, ⟨-, hbl2⟩, ⟨hχ1, hχ2⟩, hT, hPb⟩ :=
    raw_windows d hst hC hCS hmodel
  have hΓin : 0 < (Readout.inputs d.pd d.j).Gam := by
    have h : 0 < (readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  have hΛin : 0 < (Readout.inputs d.pd d.j).Lam := by
    have h : 0 < SkeletonReadout.Lam d.P d.N1 d.k (d.j + 1) := hst.sched.Lam_pos
    rw [ReadoutDict.readout_Lam_succ] at h
    exact h
  obtain ⟨-, hΘ, hζ⟩ := Rsel_top_at_tB d hΓin hΛin hC
  set A : ℝ := d.L.kAmpLand * d.epsS
  set c : ℝ := d.L.kChi1 * d.epsS
  set Pb : ℝ := (Rsel d).Pamp (d.j + 1) (d.S.tB (d.j + 1)) with hPbdef
  set χb : ℝ := ‖(Rsel d).zeta (d.j + 1) (d.S.tB (d.j + 1))‖
  set χ1 : ℝ := ‖(Rsel d).zeta (d.j + 1) (d.S.tOne (d.j + 1))‖
  set T : ℝ := (Readout.stageSetup d.pd d.j).inp.target
  have hε1 : c ≤ 1 / 2 := hst.hsmall.halfChi1
  have hχ1pos : 0 < χ1 := by linarith
  have hP : Pb ≤ T * Real.exp (1 + d.W.vbar + A) := by
    have hlog : Real.log Pb ≤ Real.log T + (1 + d.W.vbar + A) := by linarith
    calc Pb = Real.exp (Real.log Pb) := (Real.exp_log hPb).symm
      _ ≤ Real.exp (Real.log T + (1 + d.W.vbar + A)) := Real.exp_le_exp.2 hlog
      _ = T * Real.exp (1 + d.W.vbar + A) := by rw [Real.exp_add, Real.exp_log hT]
  have hZ : χb ≤ 3 / 2 + A := by
    have h1 : χb ≤ (3 / 2 + b) * χ1 := by
      have := (div_le_iff₀ hχ1pos).1 hr2
      linarith
    have h2 : (3 / 2 + b) * χ1 ≤ (3 / 2 + b) * (1 + c) :=
      mul_le_mul_of_nonneg_left hχ2 (by linarith)
    nlinarith
  have hχb0 : 0 ≤ χb := norm_nonneg _
  have hprod : Pb * χb ≤ (3 / 2 + A) * Real.exp (1 + d.W.vbar + A) * T := by
    calc Pb * χb ≤ (T * Real.exp (1 + d.W.vbar + A)) * (3 / 2 + A) :=
          mul_le_mul hP hZ hχb0 (by positivity)
      _ = (3 / 2 + A) * Real.exp (1 + d.W.vbar + A) * T := by ring
  have hPb' : Pb = Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j) := by
    rw [hPbdef]; unfold SkeletonReadout.Pamp Readings.Pamp; rw [hΘ]
  rw [← hPb', ← hζ]
  exact hprod

end LandedProduct
end StageAux
end Skeleton
end AffineCore
