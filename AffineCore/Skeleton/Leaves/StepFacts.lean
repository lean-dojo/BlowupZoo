/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.WedgePlanting

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.ExactLanding
public import AffineCore.Skeleton.Framework.StageAux.SteerDictionary
import AffineCore.Skeleton.Framework.StageAux.SteerWedgeGlue
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.RigidBase
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Framework.StageAux.SteerClosureReadback
import CAS.CEGA

/-!
# Facts of a steering family for Lemma 4.14

For a generic stage in standing and a kick `lam`, the steering family of the stage, read back as a
skeleton readout (`familyReadout`), satisfies the hypotheses `SteerReductionHyp` of Lemma 4.14 when
its boxes are recovered (`steerReductionHyp_of_recovered`). We prove the parts one by one from the
recovered growth, blend and steer boxes: the steering prescription matches the stage field, the
covector length `kappa` stays positive and in its window, the bootstrap bound `bootBS`, the signs of
`Θ` and `Ω` at `t1`, the bounds on `W0`, `χ1`, `e4` and `v0`, and the monotonicity of `rho` for the
previous layer. Small arithmetic lemmas turn drifts into windows.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Leaves
namespace StepFacts

open Protocol Protocol.StageSetup StageAnalysis Skeleton.StageAux


/-- The steering prescription of the family readout at stage `n + 1` is the stage field's `Zsteer`
with the frozen data at `t1`, when the family starts from the pre-steer state and `tOne ≤ tB`. -/
private theorem familyReadout_ZsteerAt_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (l t : ℝ) (hΓ : (Readout.inputs (protocolData W.CS P N1 k) n).Gam ≠ 0)
    (hfam1 : (Readout.stageSetup (protocolData W.CS P N1 k) n).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) =
      (Readout.stageSetup (protocolData W.CS P N1 k) n).preSteer (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th))
    (hwin : Readout.tIn (protocolData W.CS P N1 k) n ≤ Readout.tOne (protocolData W.CS P N1 k) n ∧
      Readout.tOne (protocolData W.CS P N1 k) n ≤ Readout.tB (protocolData W.CS P N1 k) n) :
    (familyReadout W P N1 k (n + 1) l).ZsteerAt P N1 k (n + 1) l t =
      StageField.Zsteer (protocolData W.CS P N1 k).pr
        (Readout.stageSetup (protocolData W.CS P N1 k) n).clock
        ((Readout.stageSetup (protocolData W.CS P N1 k) n).frozenAt (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th l) t := by
  set pd := protocolData W.CS P N1 k
  have htOne : (familyReadout W P N1 k (n + 1) l).tOne (n + 1) = Readout.tOne pd n := by rfl
  have hz := Skeleton.StageAux.Bridge.familyReadout_zeta_eq W P N1 k l hwin (Fin.last n)
  simp only [Fin.val_last] at hz
  unfold SkeletonReadout.ZsteerAt StageField.Zsteer
  rw [htOne, hz, show (Readout.stageOut pd n).P = (Readout.stageSetup pd n).P from rfl,
    (Skeleton.StageAux.Bridge.stage_times_eq pd n).2.2.1, hfam1,
    show (familyReadout W P N1 k (n + 1) l).Gam P N1 k (n + 1) =
      (Protocol.readout W P N1 k).Gam P N1 k (n + 1) from rfl,
    Skeleton.ReadoutDict.readout_Gam_succ W P N1 k n,
    Skeleton.ReadoutDict.readout_Lam_succ W P N1 k n,
    Skeleton.ReadoutDict.steer_dip_arg hΓ]
  rfl

/-- Along a solution of the steering field with kick `lam`, the covector of the previous layer keeps
its length times `sin sAngle`, and `kappa` of the family readout is positive. -/
theorem kappa_family (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam))
    {t : ℝ} (ht : t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j)) :
    kappa (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t *
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t) (BoxesGeneric.prevIdx d.j)‖ =
      Real.sin (Readout.stageSetup d.pd d.j).inp.sAngle *
        ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
          (BoxesGeneric.prevIdx d.j)‖ ∧
    0 < kappa (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [LeafData.pd] at hsol ht hst ⊢
  set pd := protocolData dW.CS dP dN1 dk with hpd
  set Sset := Readout.stageSetup pd (j' + 1) with hS
  have ht' : t ∈ Icc Sset.tin (Sset.tb pd.pr pd.th) := by
    rw [(Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)).1,
      (Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)).2.2.2.1] at ht
    exact ht
  have pf : Skeleton.StageAux.InitGeneric.PlantingFacts dC dW dP dN1 dk j' :=
    Skeleton.StageAux.InitGeneric.planting_facts_of_hypH hst.hH
      (hst.idx (j' + 1) (Nat.lt_succ_self _)).2
  have hij : (Fin.last (j' + 1)).val = (BoxesGeneric.prevIdx (j' + 1)).val + 1 := by rfl
  have hU : ∀ s ∈ Icc Sset.tin (Sset.tb pd.pr pd.th), ∀ i : Fin (j' + 1 + 1),
      Mat2.det ((Sset.family pd.pr pd.th lam s).M i) ≠ 0 ∧
        (j' + 1 + 1 ≤ i.val + 2 → 0 < Readings.zeta Sset.P (Sset.family pd.pr pd.th lam s) i 1) :=
    fun s hs i ↦ Skeleton.StageAux.SteerWedgeGlue.det_ne_and_chart_of_mem_U (hsol.mem s hs)
      hst.thNonneg.det hst.thNonneg.z2 i
  have h0 : Sset.family pd.pr pd.th lam Sset.tin = Sset.x0 := ODE.flow_self
  have hw := Skeleton.StageAux.WedgePlanting.wedge_eq_planting_of_solvesOn hsol
    (BoxesGeneric.prevIdx (j' + 1)) (Fin.last (j' + 1)) hij (fun s hs ↦ (hU s hs _).1)
    (fun s hs ↦ (hU s hs _).1) (fun s hs ↦ (hU s hs _).2 (by simp [BoxesGeneric.prevIdx]))
    (fun s hs ↦ (hU s hs _).2 (by simp [Fin.val_last]))
    (by rw [h0]; exact pf.land_zeta1) (by rw [h0]; exact pf.top_zeta) t ht'
  rw [h0] at hw
  have hζ : (familyReadout dW dP dN1 dk (j' + 1 + 1) lam).zeta (j' + 1 + 1) t ≠ 0 := by
    have hz := Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam ht (Fin.last (j' +
        1))
    simp only [Fin.val_last] at hz
    rw [hz]
    exact norm_pos_iff.1 (hst.thNonneg.len.trans_lt (hsol.mem t ht' (Fin.last (j' + 1))).2.1)
  have hκ := Skeleton.StageAux.SteerDictionary.familyReadout_kappa_eq_kapSt dW dP dN1 dk lam ht hζ
  have hκ0 : 0 < Real.sin Sset.inp.sAngle := by
    have hs : Sset.inp.sAngle = (Protocol.readout dW dP dN1 dk).sTilt dP dN1 dk (j' + 1 + 1) :=
      (Skeleton.ReadoutDict.readout_sTilt_succ dW dP dN1 dk (j' + 1)).symm
    rw [hs]
    have h1 : 0 < (Protocol.readout dW dP dN1 dk).sTilt dP dN1 dk (j' + 1 + 1) :=
        hst.sched.sTilt_pos
    have h2 : (Protocol.readout dW dP dN1 dk).sTilt dP dN1 dk (j' + 1 + 1) < Real.pi / 2 :=
      hst.sched.sTilt_lt
    exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hC : 0 < dC.lenLo := hst.cpos.lenLo_pos
  have hζ0 : 0 < ‖Readings.zeta Sset.P Sset.x0 (BoxesGeneric.prevIdx (j' + 1))‖ :=
    hC.trans_le (pf.zeta_len ⟨j', by omega⟩ (by simp)).1
  have hth : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hζt : 0 < ‖Readings.zeta Sset.P (Sset.family pd.pr pd.th lam t)
      (BoxesGeneric.prevIdx (j' + 1))‖ := hth.trans_lt (hsol.mem t ht' _).2.1
  refine ⟨?_, ?_⟩
  · rw [hκ]; exact hw
  · rw [hκ]
    have : SteerBoxesState.kapSt (Nat.succ_pos j') Sset.P (Sset.family pd.pr pd.th lam t) =
        Real.sin Sset.inp.sAngle * ‖Readings.zeta Sset.P Sset.x0 (BoxesGeneric.prevIdx (j' + 1))‖ /
          ‖Readings.zeta Sset.P (Sset.family pd.pr pd.th lam t) (BoxesGeneric.prevIdx (j' + 1))‖ :=
              by
      rw [eq_div_iff hζt.ne']; exact hw
    rw [this]; positivity

/-- The bootstrap bound `bootBS` of the family readout at time `t'`, when the steer boxes are
recovered from `tOne` to `t'`. -/
private theorem bootBS_of_recovered (d : LeafData) (hst : GenStanding d) {lam t' : ℝ}
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (ht' : t' ≤ Readout.tB d.pd d.j)
    (hsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam))
    (hwin1 : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j)
    (hrec : ∀ t ∈ Icc (Readout.tOne d.pd d.j) t',
      (BoxesGeneric.steerBoxes d.cS d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t)) :
    bootBS d.P (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t' := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [LeafData.pd] at hfam1 ht' hrec hsol hwin1 ⊢
  set pd := protocolData dW.CS dP dN1 dk with hpd
  set Sset := Readout.stageSetup pd (j' + 1) with hS
  set R := familyReadout dW dP dN1 dk (j' + 1 + 1) lam with hR
  have sd := hst.steerData
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have htOne : R.tOne (j' + 1 + 1) = Readout.tOne pd (j' + 1) := by rfl
  have hstU := hsol.mem (Readout.tOne pd (j' + 1))
    (by grind)
    (Fin.last (j' + 1))
  intro t ht
  rw [htOne] at ht
  have htw : Readout.tIn pd (j' + 1) ≤ t ∧ t ≤ Readout.tB pd (j' + 1) :=
    ⟨hwin1.1.trans ht.1, ht.2.trans ht'⟩
  have hr := hrec t ht
  obtain ⟨c1, c2⟩ := SteerClosureReadback.recovered_bounds_of_mem hr
      (BoxesGeneric.spec_chiRatio_mem dcS pd (j' + 1))
  obtain ⟨w1, w2⟩ := SteerClosureReadback.recovered_bounds_of_mem hr
      (BoxesGeneric.spec_Wnorm_mem dcS pd (j' + 1))
  have hz := Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam htw (Fin.last (j' + 1))
  have hz1 := Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam hwin1 (Fin.last (j' +
      1))
  have hO := Skeleton.StageAux.Bridge.familyReadout_Omega_eq dW dP dN1 dk lam htw ⟨j', by omega⟩
  simp only [Fin.val_last] at hz hz1
  have hchi : chi R (j' + 1 + 1) t / chiOne R (j' + 1 + 1) =
      ‖Readings.zeta Sset.P (Sset.family pd.pr pd.th lam t) (Fin.last (j' + 1))‖ /
        BoxesGeneric.steerChi1 pd (j' + 1) := by
    unfold chi chiOne BoxesGeneric.steerChi1 Protocol.StageSetup.chi1
    rw [htOne, hz, hz1, htimes.2.2.1, hfam1]; rfl
  have hW : Wsh R (j' + 1 + 1) t =
      (Sset.family pd.pr pd.th lam t).Omega (BoxesGeneric.prevIdx (j' + 1)) /
        BoxesGeneric.sigAt pd (j' + 1 - 1) := by
    unfold Wsh BoxesGeneric.sigAt
    rw [show j' + 1 + 1 - 1 = j' + 1 from rfl, hO, Nat.add_sub_cancel,
      ← Skeleton.StageAux.Bridge.readout_sigma_succ dW dP dN1 dk j']
    rfl
  have hχ1pos : 0 < chiOne R (j' + 1 + 1) := by
    unfold chiOne
    rw [htOne, hz1, htimes.2.2.1]
    exact norm_pos_iff.2 (norm_pos_iff.1 (hst.thNonneg.len.trans_lt
      ((hstU).2.1)))
  have hlo : 1 / 2 ≤ chi R (j' + 1 + 1) t / chiOne R (j' + 1 + 1) := by
    rw [hchi]; exact sd.env_chiLo.trans c1
  have hhi : chi R (j' + 1 + 1) t / chiOne R (j' + 1 + 1) ≤ 2 := by
    rw [hchi]; exact c2.trans sd.env_chiHi
  rw [le_div_iff₀ hχ1pos] at hlo
  rw [div_le_iff₀ hχ1pos] at hhi
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [hW]; exact sd.env_wLo.trans w1
  · rw [hW]; exact w2.trans sd.env_wHi

/-- At the blend end `tOne`, the newest layer of the family readout has `Θ < 0` and `Ω < 0`, given
the recovered blend boxes. -/
private theorem top_signs_t1_of_recovered (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (hwin1 : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j)
    (htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target)
    (hrecB : (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1)
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tOne (d.j + 1)) < 0 ∧
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (d.j + 1)
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tOne (d.j + 1)) < 0 := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [LeafData.pd] at hfam1 hwin1 hrecB htarget ⊢
  set pd := protocolData dW.CS dP dN1 dk
  set Sset := Readout.stageSetup pd (j' + 1)
  set R := familyReadout dW dP dN1 dk (j' + 1 + 1) lam
  set y := Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)
  have sd := hst.steerData
  have sc := hst.boxFacts.scales
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have htOne : R.tOne (j' + 1 + 1) = Readout.tOne pd (j' + 1) := by rfl
  have hΘ := Skeleton.StageAux.Bridge.familyReadout_Theta_eq dW dP dN1 dk lam hwin1 (Fin.last (j' +
      1))
  have hΩ := Skeleton.StageAux.Bridge.familyReadout_Omega_eq dW dP dN1 dk lam hwin1 (Fin.last (j' +
      1))
  simp only [Fin.val_last] at hΘ hΩ
  rw [htOne, hΘ, hΩ, htimes.2.2.1, hfam1]
  obtain ⟨p1, -⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_PampTopB_mem dcB pd (j' + 1))
  have hP : 0 < Readings.Pamp y (Fin.last (j' + 1)) := by
    have h : dcB.pTopLoR ≤ Readings.Pamp y (Fin.last (j' + 1)) / Sset.inp.target := p1
    have h2 : 0 < Readings.Pamp y (Fin.last (j' + 1)) / Sset.inp.target := sd.pTop_pos.trans_le h
    have := mul_pos h2 htarget
    rwa [div_mul_cancel₀ _ htarget.ne'] at this
  have hΘneg : y.Theta (Fin.last (j' + 1)) < 0 := by
    unfold Readings.Pamp at hP; linarith
  refine ⟨hΘneg, ?_⟩
  obtain ⟨r1, -⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_slopeRatioB_mem dcB pd (j' + 1))
  have hr : dcB.rLoR ≤ SlopeRatio.slopeRatio (BoxesGeneric.ustarAt pd (j' + 1))
      (BoxesGeneric.seedAmpAt pd (j' + 1)) (Fin.last (j' + 1)) y := r1
  have hus := sc.ustar_pos
  have hS0 := sc.seedAmp_pos
  have hden : BoxesGeneric.ustarAt pd (j' + 1) *
      min (y.Theta (Fin.last (j' + 1))) (-(BoxesGeneric.seedAmpAt pd (j' + 1) / 2)) < 0 := by
    apply mul_neg_of_pos_of_neg hus
    exact (min_le_right _ _).trans_lt (by linarith)
  have hpos : 0 < SlopeRatio.slopeRatio (BoxesGeneric.ustarAt pd (j' + 1))
      (BoxesGeneric.seedAmpAt pd (j' + 1)) (Fin.last (j' + 1)) y := sd.slope_pos.trans_le hr
  unfold SlopeRatio.slopeRatio at hpos
  exact (div_pos_iff.1 hpos).elim (fun h ↦ absurd h.2 (not_lt.2 hden.le)) (fun h ↦ h.1)

/-- At `tOne` the quantity `Wsh` of the newest layer is at most `kW0 εs` in absolute value, given
the recovered blend boxes. -/
theorem W0_of_recovered (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (hwin1 : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j)
    (hrecB : (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))) :
    |Wsh (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)
      ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tOne (d.j + 1))| ≤ d.L.kW0 * d.epsS := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hcB : dcB = BoxesGeneric.BlendBoxConsts.ofLetters dW dL deps depsS := hst.hcBeq
  have hdom : dL.kBlendPrev ≤ dL.kW0 := hst.hDom.kW0_dom
  have hεs : 0 < depsS := hst.hεs
  simp only [LeafData.pd] at hfam1 hwin1 hrecB ⊢
  set pd := protocolData dW.CS dP dN1 dk
  set Sset := Readout.stageSetup pd (j' + 1)
  set R := familyReadout dW dP dN1 dk (j' + 1 + 1) lam
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have htOne : R.tOne (j' + 1 + 1) = Readout.tOne pd (j' + 1) := by rfl
  have hO := Skeleton.StageAux.Bridge.familyReadout_Omega_eq dW dP dN1 dk lam hwin1 ⟨j', by omega⟩
  have hσ : 0 < BoxesGeneric.sigAt pd (j' + 1 - 1) :=
    hst.boxFacts.scales.sig j' (show j' + 1 ≤ j' + 1 from le_rfl)
  obtain ⟨o1, o2⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_OmegaPrevB_mem dcB pd (j' + 1))
  have hW : Wsh R (j' + 1 + 1) (R.tOne (j' + 1 + 1)) =
      (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)).Omega (BoxesGeneric.prevIdx (j' + 1)) /
        BoxesGeneric.sigAt pd (j' + 1 - 1) := by
    unfold Wsh BoxesGeneric.sigAt
    rw [show j' + 1 + 1 - 1 = j' + 1 from rfl, htOne, hO, htimes.2.2.1, hfam1, Nat.add_sub_cancel,
      ← Skeleton.StageAux.Bridge.readout_sigma_succ dW dP dN1 dk j']
    rfl
  rw [hW, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
  have o1' : -(dcB.omPrevR * BoxesGeneric.sigAt pd (j' + 1 - 1)) ≤
      (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)).Omega (BoxesGeneric.prevIdx (j' + 1)) := o1
  have o2' : (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)).Omega (BoxesGeneric.prevIdx (j' +
      1)) ≤
      dcB.omPrevR * BoxesGeneric.sigAt pd (j' + 1 - 1) := o2
  have hb : |(Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)).Omega (BoxesGeneric.prevIdx (j' +
      1))| ≤
      dcB.omPrevR * BoxesGeneric.sigAt pd (j' + 1 - 1) := abs_le.2 ⟨o1', o2'⟩
  have hR' : dcB.omPrevR = dL.kBlendPrev * depsS := by rw [hcB]; rfl
  rw [hR'] at hb
  have hm : dL.kBlendPrev * depsS * BoxesGeneric.sigAt pd (j' + 1 - 1) ≤
      dL.kW0 * depsS * BoxesGeneric.sigAt pd (j' + 1 - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hεs.le) hσ.le
  exact hb.trans hm

/-- If `1 - a ≤ e^(ρ₀) ≤ 1 + 2a` and `|ρ - ρ₀| ≤ b` with `b ≤ 1/2`, then
`1 - (a + b) ≤ e^ρ ≤ 1 + (4a + 2b)`. -/
private theorem exp_window_of_drift {ρ ρ₀ a b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2)
    (hlo : 1 - a ≤ Real.exp ρ₀) (hhi : Real.exp ρ₀ ≤ 1 + 2 * a) (hd : |ρ - ρ₀| ≤ b) :
    1 - (a + b) ≤ Real.exp ρ ∧ Real.exp ρ ≤ 1 + (4 * a + 2 * b) := by
  have ha : 0 ≤ a := by linarith
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  have hsplit : Real.exp ρ = Real.exp ρ₀ * Real.exp (ρ - ρ₀) := by cas
  have he0 : 0 < Real.exp ρ₀ := Real.exp_pos _
  constructor
  · have h1 : 1 - b ≤ Real.exp (ρ - ρ₀) := by
      have := Real.add_one_le_exp (ρ - ρ₀); linarith
    rw [hsplit]
    have h1b : 0 ≤ 1 - b := by linarith
    rcases le_or_gt 0 (1 - a) with _ | h1a
    · calc 1 - (a + b) ≤ (1 - a) * (1 - b) := by nlinarith
        _ ≤ Real.exp ρ₀ * Real.exp (ρ - ρ₀) := mul_le_mul hlo h1 h1b he0.le
    · have : 0 ≤ Real.exp ρ₀ * Real.exp (ρ - ρ₀) := by positivity
      linarith
  · have h2 : Real.exp (ρ - ρ₀) ≤ 1 + 2 * b := by
      have hb1 : 0 < 1 - b := by linarith
      have hneg : 1 - b ≤ Real.exp (-b) := by have := Real.add_one_le_exp (-b); linarith
      have hexpb : Real.exp b ≤ 1 / (1 - b) := by
        rw [le_div_iff₀ hb1]
        have := mul_le_mul_of_nonneg_left hneg (Real.exp_pos b).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
      have h3 : 1 / (1 - b) ≤ 1 + 2 * b := by
        rw [div_le_iff₀ hb1]; nlinarith
      exact ((Real.exp_le_exp.2 hd2).trans hexpb).trans h3
    rw [hsplit]
    calc Real.exp ρ₀ * Real.exp (ρ - ρ₀) ≤ (1 + 2 * a) * (1 + 2 * b) :=
          mul_le_mul hhi h2 (Real.exp_pos _).le (by linarith)
      _ ≤ 1 + (4 * a + 2 * b) := by nlinarith

/-- The quantity `χ1` of the family readout lies within the relative tolerance `kChi1 εs`, given the
recovered growth and blend boxes. -/
theorem chiOne_window_of_recovered (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (hwin1 : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j)
    (hU1 : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ∈
      (Readout.stageSetup d.pd d.j).U d.pd.th)
    (hUa : BoxesGeneric.blendStart d.pd d.j ∈ (Readout.stageSetup d.pd d.j).U d.pd.th)
    (hrecG : (StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
        (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered (BoxesGeneric.blendStart d.pd d.j))
    (hrecB : (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))) :
    (Window.relTol (d.L.kChi1 * d.epsS)).Mem
      (chiOne (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)) := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hcB : dcB = BoxesGeneric.BlendBoxConsts.ofLetters dW dL deps depsS := hst.hcBeq
  have hcG : dcG = BoxesGrowth.GrowthBoxConsts.ofLetters dW dL dP deps depsS := hst.hcGeq
  have hεs : 0 < depsS := hst.hεs
  have hL : dL.Valid := hst.hL
  have hW : dW.Valid := hst.hW
  have hD : dL.Dominates dW dP := hst.hDom
  have hsm : SmallEnough dW dL dP deps depsS := hst.hsmall
  simp only [LeafData.pd] at hfam1 hwin1 hrecB hrecG hU1 hUa ⊢
  set pd := protocolData dW.CS dP dN1 dk
  set Sset := Readout.stageSetup pd (j' + 1)
  set R := familyReadout dW dP dN1 dk (j' + 1 + 1) lam
  set y := Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have htOne : R.tOne (j' + 1 + 1) = Readout.tOne pd (j' + 1) := by rfl
  have hz1 :=
    Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam hwin1 (Fin.last (j' + 1))
  simp only [Fin.val_last] at hz1
  have hζy : 0 < ‖Readings.zeta Sset.P y (Fin.last (j' + 1))‖ :=
    hst.thNonneg.len.trans_lt (hU1 (Fin.last (j' + 1))).2.1
  have hζa : 0 < ‖Readings.zeta Sset.P (BoxesGeneric.blendStart pd (j' + 1)) (Fin.last (j' + 1))‖ :=
    hst.thNonneg.len.trans_lt (hUa (Fin.last (j' + 1))).2.1
  have hχ : chiOne R (j' + 1 + 1) = Real.exp (Readings.rho Sset.P y (Fin.last (j' + 1))) := by
    unfold chiOne Readings.rho
    rw [htOne, hz1, htimes.2.2.1, hfam1, Real.exp_log hζy]; rfl
  have hg := ((BoxesGrowth.inRecovered_iff dcG.box Sset.P
    (BoxesGrowth.Frozen.ofStage dcG.cap pd (j' + 1))
    (BoxesGeneric.blendStart pd (j' + 1))).1 hrecG).2
  obtain ⟨-, -, -, -, hchi, -⟩ := hg
  obtain ⟨b1, b2⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_rhoDriftTopB_mem dcB pd (j' + 1))
  have hd : |Readings.rho Sset.P y (Fin.last (j' + 1)) -
      Readings.rho Sset.P (BoxesGeneric.blendStart pd (j' + 1)) (Fin.last (j' + 1))| ≤
      dcB.rhoTopDriftR := abs_le.2 ⟨b1, b2⟩
  have hρ0 :
      Real.exp (Readings.rho Sset.P (BoxesGeneric.blendStart pd (j' + 1)) (Fin.last (j' + 1))) =
      ‖Readings.zeta Sset.P (BoxesGeneric.blendStart pd (j' + 1)) (Fin.last (j' + 1))‖ := by
    unfold Readings.rho; exact Real.exp_log hζa
  have ha0 : 0 ≤ dL.kGrowthDrift * depsS := mul_nonneg hL.kGrowthDrift_pos.le hεs.le
  have hC : 0 < dW.Cvth := zero_lt_one.trans hW.Cvth_gt
  have hID : 0 ≤ dL.blendInnerDrift dW := StageLetters.blendInnerDrift_nonneg hW hL
  have hIDle : dL.blendInnerDrift dW + dL.kGrowthDrift ≤ dL.kBlendDrift := by
    have h := hD.kBlendDrift_dom
    unfold StageLetters.blendInnerDrift
    nlinarith [hL.kBlendPrev_pos]
  have hb0 : 0 ≤ dL.blendInnerDrift dW * depsS := mul_nonneg hID hεs.le
  have hbh : dL.blendInnerDrift dW * depsS ≤ 1 / 2 := by
    have h := hsm.blend_chi1
    nlinarith [hL.kGrowthDrift_pos]
  have hchiLo : dcG.box.chiLoR = 1 - dL.kGrowthDrift * depsS := by rw [hcG]; rfl
  have hchiHi : dcG.box.chiHiR = 1 + 2 * (dL.kGrowthDrift * depsS) := by rw [hcG]; rfl
  have hrR : dcB.rhoTopDriftR = dL.blendInnerDrift dW * depsS := by rw [hcB]; rfl
  rw [hchiLo, hchiHi, ← hρ0] at hchi
  rw [hrR] at hd
  obtain ⟨lo, hi⟩ := exp_window_of_drift hb0 hbh hchi.1 hchi.2 hd
  have hdomχ := hD.kChi1_dom
  refine ⟨?_, ?_⟩ <;> simp only [Window.relTol] <;> rw [hχ]
  · nlinarith
  · nlinarith

/-- If `ϑ = φ - p` with `φ` within the factor `1 ± a` of `s`, `|p| ≤ K s`, `a ≤ 1/2`, `K ≤ 1/48` and
`0 < s ≤ 1/2`, then `|sin φ / sin ϑ - 1| ≤ 3K`. -/
private theorem e4_core {φ p ϑ s K a : ℝ} (hϑ : ϑ = φ - p) (hφlo : (1 - a) * s ≤ φ)
    (hφhi : φ ≤ (1 + a) * s)
    (hp : |p| ≤ K * s) (ha : a ≤ 1 / 2) (hK0 : 0 ≤ K) (hK : K ≤ 1 / 48) (hs0 : 0 < s)
    (hs1 : s ≤ 1 / 2) : |Real.sin φ / Real.sin ϑ - 1| ≤ 3 * K := by
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  have hϑlo : 23 / 48 * s ≤ ϑ := by rw [hϑ]; nlinarith
  have hϑhi : ϑ ≤ 2 * s := by rw [hϑ]; nlinarith
  have hϑ0 : 0 < ϑ := by nlinarith
  have hsin : 2 / 5 * s ≤ Real.sin ϑ := by
    have h := Real.sin_gt_sub_cube hϑ0
    have : ϑ ^ 3 ≤ ϑ * ϑ := by nlinarith
    nlinarith
  have hsin0 : 0 < Real.sin ϑ := by nlinarith
  have hdiff : |Real.sin φ - Real.sin ϑ| ≤ K * s := by
    refine (Real.abs_sin_sub_sin_le φ ϑ).trans ?_
    rw [hϑ, show φ - (φ - p) = p by ring]; exact hp
  rw [div_sub_one hsin0.ne', abs_div, abs_of_pos hsin0, div_le_iff₀ hsin0]
  nlinarith

/-- The error `e4` of the family readout is at most `kE4 εs` in absolute value, given the recovered
boxes and `tiltScale ≤ 1/2`. -/
theorem e4_bound_of_recovered (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (hwin1 : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j)
    (hU1 : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ∈
      (Readout.stageSetup d.pd d.j).U d.pd.th)
    (hrecB : (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)))
    (hs1 : BoxesGeneric.tiltScaleAt d.pd d.j ≤ 1 / 2) :
    |e4 (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)| ≤ d.L.kE4 * d.epsS := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hcB : dcB = BoxesGeneric.BlendBoxConsts.ofLetters dW dL deps depsS := hst.hcBeq
  have hεs : 0 < depsS := hst.hεs
  have hL : dL.Valid := hst.hL
  have hW : dW.Valid := hst.hW
  have hD : dL.Dominates dW dP := hst.hDom
  have hsm : SmallEnough dW dL dP deps depsS := hst.hsmall
  simp only [LeafData.pd] at hfam1 hwin1 hrecB hU1 hs1 ⊢
  set pd := protocolData dW.CS dP dN1 dk
  set Sset := Readout.stageSetup pd (j' + 1)
  set R := familyReadout dW dP dN1 dk (j' + 1 + 1) lam
  set y := Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have htOne : R.tOne (j' + 1 + 1) = Readout.tOne pd (j' + 1) := by rfl
  have hz1 :=
    Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam hwin1 (Fin.last (j' + 1))
  simp only [Fin.val_last] at hz1
  have hζy : 0 < ‖Readings.zeta Sset.P y (Fin.last (j' + 1))‖ :=
    hst.thNonneg.len.trans_lt (hU1 (Fin.last (j' + 1))).2.1
  have hζR :
      R.zeta (j' + 1 + 1) (R.tOne (j' + 1 + 1)) = Readings.zeta Sset.P y (Fin.last (j' + 1)) := by
    grind
  have hζne : R.zeta (j' + 1 + 1) (Readout.tOne pd (j' + 1)) ≠ 0 := by
    rw [← htOne, hζR]; exact norm_pos_iff.1 hζy
  have hκ :=
    Skeleton.StageAux.SteerDictionary.familyReadout_kappa_eq_kapSt dW dP dN1 dk lam hwin1 hζne
  set φ := BoxesGeneric.tiltIdx Sset.P y (Fin.last (j' + 1)) with hφ
  set p := BoxesGeneric.tiltIdx Sset.P y (BoxesGeneric.prevIdx (j' + 1))
  have hkap : kappa R (j' + 1 + 1) (R.tOne (j' + 1 + 1)) =
      ‖Readings.zeta Sset.P y (Fin.last (j' + 1))‖ * Real.sin (φ - p) := by
    rw [htOne, hκ, htimes.2.2.1, hfam1]; rfl
  have hnum : (R.zeta (j' + 1 + 1) (R.tOne (j' + 1 + 1))) 0 =
      ‖Readings.zeta Sset.P y (Fin.last (j' + 1))‖ * Real.sin φ := by
    rw [hζR, hφ]
    unfold BoxesGeneric.tiltIdx
    rw [show Mat2.unitVec (Readings.zeta Sset.P y (Fin.last (j' + 1))) =
      Readings.ehat Sset.P y (Fin.last (j' + 1)) from rfl,
      Skeleton.StageAux.WedgePlanting.sin_tilt_eq, mul_div_cancel₀ _ hζy.ne']
  obtain ⟨t1, t2⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_phiTopB_mem dcB pd (j' + 1))
  obtain ⟨q1, q2⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_phiPrevB_mem dcB pd (j' + 1))
  have hφlo : dcB.phiTopLoR * BoxesGeneric.tiltScaleAt pd (j' + 1) ≤ φ := t1
  have hφhi : φ ≤ dcB.phiTopHiR * BoxesGeneric.tiltScaleAt pd (j' + 1) := t2
  have hpabs : |p| ≤ dcB.phiPrevR * BoxesGeneric.tiltScaleAt pd (j' + 1) := abs_le.2 ⟨q1, q2⟩
  have hLoR : dcB.phiTopLoR = 1 - dL.kBlendDrift * depsS := by rw [hcB]; rfl
  have hHiR : dcB.phiTopHiR = 1 + dL.kBlendDrift * depsS := by rw [hcB]; rfl
  have hPrevR : dcB.phiPrevR = Real.exp 1 * dL.kF * depsS := by rw [hcB]; rfl
  rw [hLoR] at hφlo; rw [hHiR] at hφhi; rw [hPrevR] at hpabs
  have ha : dL.kBlendDrift * depsS ≤ 1 / 2 := by
    have := hsm.blend_chi1; nlinarith [hL.kGrowthDrift_pos]
  have hK0 : 0 ≤ Real.exp 1 * dL.kF * depsS := by have := hL.kF_pos; positivity
  have hK : Real.exp 1 * dL.kF * depsS ≤ 1 / 48 := by
    have h1 := hD.kBlendPrev_dom
    have h2 := hsm.blend_strict
    have hC : 1 < dW.Cvth := hW.Cvth_gt
    unfold blendScale at h2
    have h3 : 1 / (16 * dW.Cvth) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have hs : BoxesGeneric.tiltScaleAt pd (j' + 1) =
      (Protocol.readout dW dP dN1 dk).sTilt dP dN1 dk (j' + 1 + 1) :=
    (Skeleton.ReadoutDict.readout_sTilt_succ dW dP dN1 dk (j' + 1)).symm
  have hs0 : 0 < BoxesGeneric.tiltScaleAt pd (j' + 1) := by rw [hs]; exact hst.sched.sTilt_pos
  have hcore := e4_core (ϑ := φ - p) rfl hφlo hφhi hpabs ha hK0 hK hs0 hs1
  unfold e4
  rw [hnum, hkap, mul_div_mul_left _ _ hζy.ne']
  refine hcore.trans ?_
  have := hD.kE4_dom; have := hD.kBlendPrev_dom
  nlinarith

/-- `1 - K ≤ e^(-D) ≤ 1` for `0 ≤ D ≤ K`. -/
private theorem exp_neg_window {D K : ℝ} (h0 : 0 ≤ D) (hK : D ≤ K) :
    1 - K ≤ Real.exp (-D) ∧ Real.exp (-D) ≤ 1 := by
  constructor
  · have := Real.add_one_le_exp (-D)
    linarith
  · rw [Real.exp_le_one_iff]
    linarith

/-- Along the steering family, `kappa` lies between its lower bound and `sinTilt`, and the error
`epsA` is at most `kEpsA εs`, given the recovered boxes. -/
private theorem kappaA_of_recovered (d : LeafData) (hst : GenStanding d) {lam t' : ℝ}
    (hsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam))
    (ht' : t' ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tOne (d.j + 1))
      ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1)))
    (hfamG : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tA d.pd d.j),
      (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t =
        (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
    (hrecGall : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tA d.pd d.j),
      (StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
        (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t))
    (hfamB : ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
      (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t =
        (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t)
    (hrecBall : ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
      (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hrecS : ∀ t ∈ Icc (Readout.tOne d.pd d.j) (Readout.tB d.pd d.j),
      (BoxesGeneric.steerBoxes d.cS d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t))
    (hlo : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j),
      0 ≤ Readings.rho (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t) (BoxesGeneric.prevIdx d.j) -
        Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
          (BoxesGeneric.prevIdx d.j))
    (hdomκ : d.cS.carried.rhoDriftPrevR ≤ d.L.kKappa * d.epsS)
    (hdomA : d.cS.carried.aPrevTolR ≤ d.L.kEpsA * d.epsS) :
    ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (1 - d.L.kKappa * d.epsS) * sinTilt d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1)
          lam)
          (d.j + 1) ≤ kappa (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t ∧
        kappa (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t ≤
          sinTilt d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
        |epsA d.P d.N1 (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t| ≤
          d.L.kEpsA * d.epsS := by
  have hκf := fun t (ht : t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j)) ↦
    kappa_family d hst hsol ht
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hBS := hst.initBS
  simp only [LeafData.pd] at hsol ht' hfamG hrecGall hfamB hrecBall hrecS hlo hκf hBS hdomκ hdomA ⊢
  set pd := protocolData dW.CS dP dN1 dk
  set Sset := Readout.stageSetup pd (j' + 1) with hS
  set R := familyReadout dW dP dN1 dk (j' + 1 + 1) lam with hR
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have htIn : R.tIn (j' + 1 + 1) = Readout.tIn pd (j' + 1) :=
    Skeleton.StageAux.ReadoutAlong.familyReadout_tIn_succ dW dP dN1 dk _ lam _
  have htOne : R.tOne (j' + 1 + 1) = Readout.tOne pd (j' + 1) := by rfl
  have htB : R.tB (j' + 1 + 1) = Readout.tB pd (j' + 1) := by rfl
  rw [htOne, htB] at ht'
  have hsin : sinTilt dP dN1 dk R (j' + 1 + 1) = Real.sin Sset.inp.sAngle := by
    unfold sinTilt
    rw [show R.sTilt dP dN1 dk (j' + 1 + 1) = (Protocol.readout dW dP dN1 dk).sTilt dP dN1 dk
      (j' + 1 + 1) from rfl, Skeleton.ReadoutDict.readout_sTilt_succ]
    rfl
  have hσeq : R.sigma (j' + 1) = BoxesGeneric.sigAt pd j' := by rfl
  intro t ht
  rw [htIn] at ht
  have htb : t ∈ Icc (Readout.tIn pd (j' + 1)) (Readout.tB pd (j' + 1)) :=
    ⟨ht.1, ht.2.trans ht'.2⟩
  obtain ⟨hw, hκ0⟩ := hκf t htb
  have hprev : (BoxesGeneric.prevIdx (j' + 1) : Fin (j' + 1 + 1)) = ⟨j', by omega⟩ := by rfl
  have ht'' : t ∈ Icc Sset.tin (Sset.tb pd.pr pd.th) := by grind
  have h0 : Sset.family pd.pr pd.th lam Sset.tin = Sset.x0 := ODE.flow_self
  have hζt : 0 < ‖Readings.zeta Sset.P (Sset.family pd.pr pd.th lam t)
      (BoxesGeneric.prevIdx (j' + 1))‖ :=
    hst.thNonneg.len.trans_lt (hsol.mem t ht'' _).2.1
  have hζ0 : 0 < ‖Readings.zeta Sset.P Sset.x0 (BoxesGeneric.prevIdx (j' + 1))‖ := by
    rw [← h0]
    exact hst.thNonneg.len.trans_lt (hsol.mem Sset.tin ⟨le_rfl, ht''.1.trans ht''.2⟩ _).2.1
  set D := Readings.rho Sset.P (Sset.family pd.pr pd.th lam t) (BoxesGeneric.prevIdx (j' + 1)) -
    Readings.rho Sset.P Sset.x0 (BoxesGeneric.prevIdx (j' + 1)) with hD
  have hD0 : 0 ≤ D := hlo t htb
  have hDK : D ≤ dL.kKappa * depsS := by
    rcases le_or_gt t (Readout.tA pd (j' + 1)) with hta | hta
    · have hg := ((BoxesGrowth.inRecovered_iff dcG.box Sset.P
        (BoxesGrowth.Frozen.ofStage dcG.cap pd (j' + 1))
        (Sset.virtualGrowth pd.pr pd.th t)).1 (hrecGall t ⟨ht.1, hta⟩)).2
      obtain ⟨-, -, -, -, -, hρ, -⟩ := hg
      have hρ2 := hρ.2
      rw [← hfamG t ⟨ht.1, hta⟩] at hρ2
      rcases Nat.eq_zero_or_pos j' with hj0 | hjpos
      · have hdet0 : Mat2.det ((Sset.family pd.pr pd.th lam Sset.tin).M
            (BoxesGeneric.prevIdx (j' + 1))) ≠ 0 :=
          (hst.thNonneg.det.trans_lt (hsol.mem Sset.tin ⟨le_rfl, ht''.1.trans ht''.2⟩ _).1).ne'
        subst hj0
        have hn := Skeleton.StageAux.RigidBase.norm_zeta_first hsol (by omega)
          (by simpa [BoxesGeneric.prevIdx] using hdet0) ht''
        have hDz : D = 0 := by
          simp only [hD, Readings.rho]
          rw [show (BoxesGeneric.prevIdx (0 + 1) : Fin (0 + 1 + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl,
            hn, h0, sub_self]
        rw [hDz]
        have := hst.hL.kKappa_pos; have := hst.hεs; positivity
      · have hbud := hBS.b_rhoDriftPrev_hi (by omega)
        exact ((le_trans hρ2 hbud).trans hBS.s_rhoDriftPrev).trans hdomκ
    · rcases le_or_gt t (Readout.tOne pd (j' + 1)) with ht1 | ht1
      · obtain ⟨-, b2⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend
          (hrecBall t ⟨hta.le, ht1⟩) (BoxesGeneric.spec_rhoDriftPrev_mem_blend dcB pd (j' + 1))
        rw [← hfamB t ⟨hta.le, ht1⟩] at b2
        have : D ≤ dcB.carried.rhoDriftPrevR := b2
        exact (this.trans hBS.s_rhoDriftPrev).trans hdomκ
      · obtain ⟨-, b2⟩ := SteerClosureReadback.recovered_bounds_of_mem (hrecS t ⟨ht1.le, htb.2⟩)
          (BoxesGeneric.spec_rhoDriftPrev_mem_steer dcS pd (j' + 1))
        have : D ≤ dcS.carried.rhoDriftPrevR := b2
        exact this.trans hdomκ
  have hκeq : kappa R (j' + 1 + 1) t = Real.sin Sset.inp.sAngle * Real.exp (-D) := by
    have hexp : Real.exp (-D) = ‖Readings.zeta Sset.P Sset.x0 (BoxesGeneric.prevIdx (j' + 1))‖ /
        ‖Readings.zeta Sset.P (Sset.family pd.pr pd.th lam t) (BoxesGeneric.prevIdx (j' + 1))‖ := by
      simp only [hD, Readings.rho]
      rw [neg_sub, Real.exp_sub, Real.exp_log hζ0, Real.exp_log hζt]
    rw [hexp, mul_div_assoc']
    rw [eq_div_iff hζt.ne']
    exact hw
  refine ⟨?_, ?_, ?_⟩
  · rw [hsin, hκeq]
    have h1 := (exp_neg_window hD0 hDK).1
    have hs0 : 0 ≤ Real.sin Sset.inp.sAngle := by
      have := hκ0; rw [hκeq] at this
      exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp this |>.le
    nlinarith
  · rw [hsin, hκeq]
    have h2 := (exp_neg_window hD0 hDK).2
    have hs0 : 0 ≤ Real.sin Sset.inp.sAngle := by
      have := hκ0; rw [hκeq] at this
      exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp this |>.le
    nlinarith
  · have hA : epsA dP dN1 R (j' + 1 + 1) t =
        Readings.Aamp Sset.P (Sset.family pd.pr pd.th lam t) (BoxesGeneric.prevIdx (j' + 1)) /
          BoxesGeneric.sigAt pd j' ^ 2 - 1 := by
      unfold epsA
      rw [Nat.add_sub_cancel, hσeq]
      congr 1
      have hz := Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam htb ⟨j', by omega⟩
      have hΘ := Skeleton.StageAux.Bridge.familyReadout_Theta_eq dW dP dN1 dk lam htb ⟨j', by omega⟩
      have hN :=
        Skeleton.StageAux.ReadoutAlong.stageSetup_P_Nlay dW dP dN1 dk (j' + 1) ⟨j', by omega⟩
      simp only [SkeletonReadout.Aamp, SkeletonReadout.Pamp, Nat.succ_ne_zero, ite_false,
        Readings.Aamp,
        Readings.Pamp, hprev]
      rw [hz, hΘ, hN]
      rfl
    rw [hA]
    rcases le_or_gt t (Readout.tA pd (j' + 1)) with hta | hta
    · have hg := ((BoxesGrowth.inRecovered_iff dcG.box Sset.P
        (BoxesGrowth.Frozen.ofStage dcG.cap pd (j' + 1))
        (Sset.virtualGrowth pd.pr pd.th t)).1 (hrecGall t ⟨ht.1, hta⟩)).2
      obtain ⟨-, -, -, -, -, -, ha, -⟩ := hg
      rw [← hfamG t ⟨ht.1, hta⟩] at ha
      have haR : dcG.box.aPrevR ≤ dL.kEpsA * depsS := (hBS.b_aPrev.trans hBS.s_aPrev).trans hdomA
      have ha' : 1 - dcG.box.aPrevR ≤ Readings.Aamp Sset.P (Sset.family pd.pr pd.th lam t)
          (BoxesGeneric.prevIdx (j' + 1)) / BoxesGeneric.sigAt pd j' ^ 2 ∧
          Readings.Aamp Sset.P (Sset.family pd.pr pd.th lam t) (BoxesGeneric.prevIdx (j' + 1)) /
            BoxesGeneric.sigAt pd j' ^ 2 ≤ 1 + dcG.box.aPrevR := ha
      rw [abs_le]; constructor <;> linarith [ha'.1, ha'.2]
    · rcases le_or_gt t (Readout.tOne pd (j' + 1)) with ht1 | ht1
      · obtain ⟨b1, b2⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend
          (hrecBall t ⟨hta.le, ht1⟩) (BoxesGeneric.spec_AratioPrev_mem_blend dcB pd (j' + 1))
        rw [← hfamB t ⟨hta.le, ht1⟩] at b1 b2
        have haR : dcB.carried.aPrevTolR ≤ dL.kEpsA * depsS := hBS.s_aPrev.trans hdomA
        have b1' : 1 - dcB.carried.aPrevTolR ≤ Readings.Aamp Sset.P (Sset.family pd.pr pd.th lam t)
            (BoxesGeneric.prevIdx (j' + 1)) / BoxesGeneric.sigAt pd j' ^ 2 := b1
        have b2' : Readings.Aamp Sset.P (Sset.family pd.pr pd.th lam t)
            (BoxesGeneric.prevIdx (j' + 1)) / BoxesGeneric.sigAt pd j' ^ 2 ≤
            1 + dcB.carried.aPrevTolR := b2
        rw [abs_le]; constructor <;> linarith
      · obtain ⟨b1, b2⟩ := SteerClosureReadback.recovered_bounds_of_mem (hrecS t ⟨ht1.le, htb.2⟩)
          (BoxesGeneric.spec_AratioPrev_mem_steer dcS pd (j' + 1))
        have b1' : 1 - dcS.carried.aPrevTolR ≤ Readings.Aamp Sset.P (Sset.family pd.pr pd.th lam t)
            (BoxesGeneric.prevIdx (j' + 1)) / BoxesGeneric.sigAt pd j' ^ 2 := b1
        have b2' : Readings.Aamp Sset.P (Sset.family pd.pr pd.th lam t)
            (BoxesGeneric.prevIdx (j' + 1)) / BoxesGeneric.sigAt pd j' ^ 2 ≤
            1 + dcS.carried.aPrevTolR := b2
        rw [abs_le]; constructor <;> linarith [hdomA]

/-- `(1 + x ε)(1 + y ε) ≤ 1 + ((1 + x)(1 + y) - 1) ε` for `x, y ≥ 0` and `0 ≤ ε ≤ 1`. -/
private theorem v0_mul_tol_le {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + x * ε) * (1 + y * ε) ≤ 1 + ((1 + x) * (1 + y) - 1) * ε := by
  nlinarith [mul_nonneg (mul_nonneg hx hy) hε,
    mul_le_mul_of_nonneg_left hε1 (mul_nonneg (mul_nonneg hx hy) hε)]

/-- `1 - ((1 + x)(1 + y) - 1) ε ≤ (1 - x ε)(1 - y ε)` for `x, y, ε ≥ 0`. -/
private theorem v0_mul_tol_ge {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 ≤ ε) :
    1 - ((1 + x) * (1 + y) - 1) * ε ≤ (1 - x * ε) * (1 - y * ε) := by
  nlinarith [mul_nonneg (mul_nonneg hx hy) hε, mul_nonneg (mul_nonneg hx hy) (mul_nonneg hε hε)]

/-- The arithmetic of the `v0` window: products of quantities in relative windows lie in the window
`k ε` when `(1 + a)(1 + b)(1 + K)(1 + 2c) ≤ 1 + k`. -/
private theorem v0_window_arith {a b K c ε k r q χ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hcε : c * ε ≤ 1 / 2) (haε : a * ε ≤ 1) (hbε : b * ε ≤ 1)
    (hKε : K * ε ≤ 1)
    (hdom : (1 + a) * (1 + b) * (1 + K) * (1 + 2 * c) ≤ 1 + k)
    (hr : (1 - a * ε) * (1 - b * ε) ≤ r ∧ r ≤ (1 + a * ε) * (1 + b * ε))
    (hq : 1 - K * ε ≤ q ∧ q ≤ 1 + K * ε) (hχ : 1 - c * ε ≤ χ ∧ χ ≤ 1 + c * ε) :
    1 - k * ε ≤ r * q / χ ∧ r * q / χ ≤ 1 + k * ε := by
  obtain ⟨hrlo, hrhi⟩ := hr
  obtain ⟨hqlo, hqhi⟩ := hq
  obtain ⟨hχlo, hχhi⟩ := hχ
  have hχpos : 0 < χ := by linarith
  have hr0 : 0 ≤ r := le_trans (mul_nonneg (by linarith) (by linarith)) hrlo
  have hq0 : 0 ≤ q := by linarith
  set B := (1 + a) * (1 + b) - 1 with hB
  have hB0 : 0 ≤ B := by rw [hB]; nlinarith [mul_nonneg ha hb]
  set A := (1 + a) * (1 + b) * (1 + K) - 1 with hA
  have hA' : A = (1 + B) * (1 + K) - 1 := by rw [hA, hB]; ring
  have hA0 : 0 ≤ A := by rw [hA']; nlinarith [mul_nonneg hB0 hK]
  have hBA : B ≤ A := by rw [hA']; nlinarith [mul_nonneg hB0 hK]
  have hr1 : r ≤ 1 + B * ε := hrhi.trans (by rw [hB]; exact v0_mul_tol_le ha hb hε hε1)
  have hup : r * q ≤ 1 + A * ε := by
    have h2 : r * q ≤ (1 + B * ε) * (1 + K * ε) :=
      mul_le_mul hr1 hqhi hq0 (by nlinarith [mul_nonneg hB0 hε])
    have h3 := v0_mul_tol_le hB0 hK hε hε1
    rw [← hA'] at h3
    exact h2.trans h3
  have hr2 : 1 - B * ε ≤ r := le_trans (by rw [hB]; exact v0_mul_tol_ge ha hb hε) hrlo
  have hlow : 1 - A * ε ≤ r * q := by
    rcases le_or_gt 0 (1 - B * ε) with hpos | hneg
    · have h3 := v0_mul_tol_ge hB0 hK hε
      rw [← hA'] at h3
      exact h3.trans (mul_le_mul hr2 hqlo (by linarith) (hpos.trans hr2))
    · have : 1 - A * ε ≤ 1 - B * ε := by nlinarith [mul_le_mul_of_nonneg_right hBA hε]
      exact (this.trans hneg.le).trans (mul_nonneg hr0 hq0)
  have hdom' : (1 + A) * (1 + 2 * c) ≤ 1 + k := by rw [hA]; linarith [hdom]
  have hcε0 : 0 ≤ c * ε := mul_nonneg hc hε
  constructor
  · rw [le_div_iff₀ hχpos]
    rcases le_or_gt 0 (1 - k * ε) with hk | hk
    · have hk0 : 0 ≤ k := by nlinarith [hdom', mul_nonneg hA0 hc]
      have t1 : (c + A - k) * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hdom', mul_nonneg hA0 hc]) hε
      have t2 : 0 ≤ k * c * (ε * ε) := mul_nonneg (mul_nonneg hk0 hc) (mul_nonneg hε hε)
      calc (1 - k * ε) * χ ≤ (1 - k * ε) * (1 + c * ε) := mul_le_mul_of_nonneg_left hχhi hk
        _ = 1 - A * ε + ((c + A - k) * ε - k * c * (ε * ε)) := by ring
        _ ≤ 1 - A * ε := by linarith
        _ ≤ r * q := hlow
    · exact (mul_neg_of_neg_of_pos hk hχpos).le.trans (mul_nonneg hr0 hq0)
  · have h2c : 0 ≤ 2 * c := by linarith
    have hX : r * q / χ ≤ (1 + A * ε) * (1 + 2 * c * ε) := by
      rw [div_le_iff₀ hχpos]
      have h1 : 1 ≤ (1 + 2 * c * ε) * (1 - c * ε) := by
        have : (1 + 2 * c * ε) * (1 - c * ε) = 1 + c * ε * (1 - 2 * (c * ε)) := by ring
        rw [this]
        have : 0 ≤ c * ε * (1 - 2 * (c * ε)) := mul_nonneg hcε0 (by linarith)
        linarith
      have hA1 : 0 ≤ 1 + A * ε := by have := mul_nonneg hA0 hε; linarith
      calc r * q ≤ (1 + A * ε) * 1 := by rw [mul_one]; exact hup
        _ ≤ (1 + A * ε) * ((1 + 2 * c * ε) * (1 - c * ε)) := mul_le_mul_of_nonneg_left h1 hA1
        _ = (1 + A * ε) * (1 + 2 * c * ε) * (1 - c * ε) := by ring
        _ ≤ (1 + A * ε) * (1 + 2 * c * ε) * χ :=
            mul_le_mul_of_nonneg_left hχlo (mul_nonneg hA1 (by have := mul_nonneg h2c hε; linarith))
    refine hX.trans ?_
    have h3 := v0_mul_tol_le hA0 h2c hε hε1
    have h4 : ((1 + A) * (1 + 2 * c) - 1) * ε ≤ k * ε :=
      mul_le_mul_of_nonneg_right (by linarith [hdom']) hε
    linarith

/-- `σ u / (N χ) = (u / us)(σ us / N) / χ`. -/
private theorem v0_identity (σ u us Nm χ : ℝ) (hus : us ≠ 0) :
    σ * u / (Nm * χ) = (u / us) * (σ * us / Nm) / χ := by grind

/-- The quantity `vsh` of the newest layer at `tOne` lies within the relative tolerance `kV0 εs`,
given the recovered boxes, the window of `σ ustar / N` and the domination of the letters. -/
theorem v0_of_recovered (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (hwin1 : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧
      Readout.tOne d.pd d.j ≤ Readout.tB d.pd d.j)
    (htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target)
    (hrecB : (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)))
    (hχ1 : (Window.relTol (d.L.kChi1 * d.epsS)).Mem
      (chiOne (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)))
    {Kus : ℝ} (hKus : 0 ≤ Kus)
    (hus : (Window.relTol (Kus * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)))
    (hdom : (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + Kus) * (1 + 2 * d.L.kChi1) ≤ 1 + d.L.kV0) :
    (Window.relTol (d.L.kV0 * d.epsS)).Mem
      (vsh d.P d.N1 (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tOne (d.j + 1))) := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hcB : dcB = BoxesGeneric.BlendBoxConsts.ofLetters dW dL deps depsS := hst.hcBeq
  have hεs : 0 < depsS := hst.hεs
  have hL : dL.Valid := hst.hL
  have hεs1 : depsS ≤ 1 := hst.steerData.epsS_le.trans hst.steerData.dev_le
  have hbox : (1 + dL.kRed + dL.kChi1 + dL.kW0 + dL.kV0) * depsS ≤ 1 / 2 := hst.hsmall.box_half
  have ha := hL.kLogCoef_pos.le
  have hb := hL.kEigen_pos.le
  have hc := hL.kChi1_pos.le
  have hV0 : dL.kV0 * depsS ≤ 1 / 2 := by
    nlinarith [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hεs]
  have hχhalf : dL.kChi1 * depsS ≤ 1 / 2 := by
    nlinarith [hL.kRed_pos, hL.kV0_pos, hL.kW0_pos, hεs]
  have hdom1 : dL.kLogCoef ≤ dL.kV0 ∧ dL.kEigen ≤ dL.kV0 ∧ Kus ≤ dL.kV0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg ha hb, mul_nonneg ha hKus, mul_nonneg hb hKus,
        mul_nonneg (mul_nonneg ha hb) hKus,
        mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one ha) (add_nonneg zero_le_one hb))
          (add_nonneg zero_le_one hKus)) hc]
  have hlog1 : dL.kLogCoef * depsS ≤ 1 := by nlinarith [hdom1.1, hεs.le]
  have heig1 : dL.kEigen * depsS ≤ 1 := by nlinarith [hdom1.2.1, hεs.le]
  have hus1 : Kus * depsS ≤ 1 := by nlinarith [hdom1.2.2, hεs.le]
  simp only [LeafData.pd] at hfam1 hwin1 hrecB htarget hus ⊢
  set pd := protocolData dW.CS dP dN1 dk
  set Sset := Readout.stageSetup pd (j' + 1)
  set R := familyReadout dW dP dN1 dk (j' + 1 + 1) lam
  set y := Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)
  have sd := hst.steerData
  have sc := hst.boxFacts.scales
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have htOne : R.tOne (j' + 1 + 1) = Readout.tOne pd (j' + 1) := by rfl
  have hΘ :=
    Skeleton.StageAux.Bridge.familyReadout_Theta_eq dW dP dN1 dk lam hwin1 (Fin.last (j' + 1))
  have hΩ :=
    Skeleton.StageAux.Bridge.familyReadout_Omega_eq dW dP dN1 dk lam hwin1 (Fin.last (j' + 1))
  simp only [Fin.val_last] at hΘ hΩ
  obtain ⟨p1, -⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_PampTopB_mem dcB pd (j' + 1))
  have hPamp : BoxesGeneric.seedAmpAt pd (j' + 1) / 2 ≤ Readings.Pamp y (Fin.last (j' + 1)) := by
    have h : dcB.pTopLoR ≤ Readings.Pamp y (Fin.last (j' + 1)) / Sset.inp.target := p1
    have h2 := mul_le_mul_of_nonneg_right h htarget.le
    rw [div_mul_cancel₀ _ htarget.ne'] at h2
    exact sd.clamp.trans h2
  have hclamp : y.Theta (Fin.last (j' + 1)) ≤ -(BoxesGeneric.seedAmpAt pd (j' + 1) / 2) := by
    have : Readings.Pamp y (Fin.last (j' + 1)) = -(y.Theta (Fin.last (j' + 1))) := rfl
    linarith
  obtain ⟨r1, r2⟩ := Skeleton.StageAux.SteerCharts.bound_of_inRecovered_blend hrecB
    (BoxesGeneric.spec_slopeRatioB_mem dcB pd (j' + 1))
  have hr : dcB.rLoR ≤ SlopeRatio.slopeRatio (BoxesGeneric.ustarAt pd (j' + 1))
      (BoxesGeneric.seedAmpAt pd (j' + 1)) (Fin.last (j' + 1)) y ∧
      SlopeRatio.slopeRatio (BoxesGeneric.ustarAt pd (j' + 1))
      (BoxesGeneric.seedAmpAt pd (j' + 1)) (Fin.last (j' + 1)) y ≤ dcB.rHiR := ⟨r1, r2⟩
  rw [SlopeRatio.slopeRatio_eq_div hclamp] at hr
  have hrLo : dcB.rLoR = (1 - dL.kLogCoef * depsS) * (1 - dL.kEigen * depsS) := by rw [hcB]; rfl
  have hrHi : dcB.rHiR = (1 + dL.kLogCoef * depsS) * (1 + dL.kEigen * depsS) := by rw [hcB]; rfl
  rw [hrLo, hrHi] at hr
  have hus0 := sc.ustar_pos
  have hσR : R.sigma (j' + 1) = Readout.sigma pd j' :=
    Skeleton.StageAux.Bridge.readout_sigma_succ dW dP dN1 dk j'
  have hv : vsh dP dN1 R (j' + 1 + 1) (R.tOne (j' + 1 + 1)) =
      (y.Omega (Fin.last (j' + 1)) / y.Theta (Fin.last (j' + 1)) /
          BoxesGeneric.ustarAt pd (j' + 1)) *
        (Readout.sigma pd j' * BoxesGeneric.ustarAt pd (j' + 1) / N dP dN1 (j' + 1 + 1)) /
        chiOne R (j' + 1 + 1) := by
    unfold vsh SkeletonReadout.slope
    rw [htOne, hΘ, hΩ, htimes.2.2.1, hfam1, show j' + 1 + 1 - 1 = j' + 1 from rfl, hσR]
    exact v0_identity _ _ _ _ _ hus0.ne'
  rw [hv]
  simp only [Nat.add_sub_cancel] at hus
  exact v0_window_arith ha hb hKus hc hεs.le hεs1 hχhalf hlog1 heig1 hus1 hdom hr hus hχ1

/-- If `u` lies within the factor `1 ± δ/4` of `N / σ` and `δ/4 ≤ K`, then `σ u / N` lies in
`[1 - K, 1 + K]`. -/
private theorem us_window_of_us0 {σ Nm u δ K : ℝ} (hσ : 0 < σ) (hN : 0 < Nm)
    (hlo : (1 - δ / 4) * (Nm / σ) ≤ u) (hhi : u ≤ (1 + δ / 4) * (Nm / σ)) (hδ : δ / 4 ≤ K) :
    1 - K ≤ σ * u / Nm ∧ σ * u / Nm ≤ 1 + K := by
  have h1 : σ * u / Nm = u / (Nm / σ) := by field_simp
  have hq : 0 < Nm / σ := div_pos hN hσ
  rw [h1, le_div_iff₀ hq, div_le_iff₀ hq]
  constructor <;> nlinarith

/-- The ratio `rho` of the previous layer along the family does not decrease from planting, given
the same fact for the family readout. -/
private theorem hlo_of_record (d : LeafData) (hst : GenStanding d) {lam : ℝ}
    (h13d : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j),
      0 ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).rho d.j t -
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).rho d.j (Readout.tIn d.pd d.j)) :
    ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j),
      0 ≤ Readings.rho (Readout.stageSetup d.pd d.j).P
          ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t) (BoxesGeneric.prevIdx d.j) -
        Readings.rho (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0
          (BoxesGeneric.prevIdx d.j) := by
  obtain ⟨dW, dL, dP, deps, depsS, ddev, dN1, dk, dC, dcG, dcB, dcS, dK, dk1, j⟩ := d
  have hj : 1 ≤ j := hst.one_le
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [LeafData.pd] at h13d ⊢
  set pd := protocolData dW.CS dP dN1 dk
  set Sset := Readout.stageSetup pd (j' + 1)
  intro t ht
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq pd (j' + 1)
  have hz :=
    Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam ⟨ht.1, ht.2⟩ ⟨j', by omega⟩
  have hz0 := Skeleton.StageAux.Bridge.familyReadout_zeta_eq dW dP dN1 dk lam
    ⟨le_rfl, ht.1.trans ht.2⟩ ⟨j', by omega⟩
  have h0 : Sset.family pd.pr pd.th lam Sset.tin = Sset.x0 := ODE.flow_self
  have h := h13d t ht
  unfold SkeletonReadout.rho at h
  rw [hz, hz0, htimes.1, h0] at h
  exact h

/-- The recovered tolerance on the previous amplitude in the steer is at most `kEpsA εs`. -/
private theorem steer_aPrevTolR_le_kEpsA {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs : ℝ} (hW : W.Valid) (hL : L.Valid) (hD : L.Dominates W P) (hεs : 0 < εs)
    (hsm : SmallEnough W L P ε εs) :
    (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs).carried.aPrevTolR ≤ L.kEpsA * εs := by
  change BoxesGeneric.steerAPrevTol W L εs ≤ L.kEpsA * εs
  unfold BoxesGeneric.steerAPrevTol
  set b := BoxesGeneric.blendAPrevTol W L εs with hb
  set c := L.kARate * W.CT * εs with hc
  have hCT : 0 < W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
  have hc0 : 0 ≤ c := by rw [hc]; have := hL.kARate_pos; positivity
  have hb0 : 0 ≤ b := by
    rw [hb]; unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
    have := hL.kARate_pos; have := hL.kClock_pos; have := hL.kRhoIncr_pos; positivity
  have hb2 : 2 * b ≤ 1 := by
    rw [hb]; unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
    have := hsm.ladder_small; linarith
  have hc2 : c ≤ 1 / 2 := by
    rw [hc]; have := hsm.aPrevTol_half; have := hL.kEpsA_pos; nlinarith
  have hexp : Real.exp c ≤ 1 + 2 * c := by cega
  have hmain : (1 + b) * Real.exp c - 1 ≤ b + 3 * c := by nlinarith
  have hlad : b + 3 * c ≤ L.kEpsA * εs := by
    rw [hb, hc]; unfold BoxesGeneric.blendAPrevTol BoxesGeneric.growthAPrevTol
    have h := hD.kEpsA_dom2
    nlinarith
  exact hmain.trans hlad

/-- For a kick `lam ∈ [0, lamMax]`, the family readout satisfies the hypotheses `SteerReductionHyp`
of Lemma 4.14 at time `t'`, given the recovered boxes and the monotonicity of `rho`. -/
theorem steerReductionHyp_of_recovered (d : LeafData) (hst : GenStanding d)
    {lam t' : ℝ} (hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (htb : (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th ≤ (Readout.stageSetup d.pd d.j).thor)
    (hsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam))
    (ht' : t' ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tOne (d.j + 1))
      ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tB (d.j + 1)))
    (hrecS : ∀ t ∈ Icc (Readout.tOne d.pd d.j) (Readout.tB d.pd d.j),
      (BoxesGeneric.steerBoxes d.cS d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t))
    (hUa : BoxesGeneric.blendStart d.pd d.j ∈ (Readout.stageSetup d.pd d.j).U d.pd.th)
    (htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target)
    (hrecGta : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      (StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
        (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t))
    (hfamG : EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)))
    (hrecBseg : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
      (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t))
    (hfamB : EqOn ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
      (Icc (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)))
    (h13d : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j),
      0 ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).rho d.j t -
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).rho d.j (Readout.tIn d.pd d.j)) :
    SteerReductionHyp d.W d.L d.P d.eps d.epsS d.N1 d.k
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
      (d.j + 1) lam t' := by
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  have hj := hst.one_le
  obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by omega⟩
  have hHS : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1) := by
    refine ⟨?_, hst.hExtra⟩
    have h := hst.hH
    rw [hst.hCdef] at h
    exact h
  have hidx : Readout.stageIndex d.pd (d.S.tIn (d.j + 1)) = d.j + 1 - 1 := by
    rw [show d.S.tIn (d.j + 1) = Readout.tIn d.pd d.j from
      Skeleton.StageAux.Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j, Nat.add_sub_cancel]
    exact (hst.idx d.j (Nat.lt_succ_self _)).2
  have h1 : 1 ≤ d.S.tIn (d.j + 1) := HypHTransport.one_le_tIn d.W d.L d.P d.eps d.epsS d.N1 d.k hHS
  have hH : hypH d.W d.L d.P d.eps d.epsS d.N1 d.k R (d.j + 1) :=
    HypHTransport.hypH_familyReadout_of_readout d.W d.L d.P d.eps d.epsS d.N1 d.k (by omega) lam
      hidx h1 hHS
  have hlmax : lam ≤ R.lamMax d.P d.N1 d.k (d.j + 1) := by
    have h := hl.2
    change lam ≤ (Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)
    rw [Skeleton.ReadoutDict.readout_lamMax_succ]; exact h
  have hF := SteerClosedFacts.facts_sched_of_solves (n := d.j) hst.hW hst.hP hst.hsmall hst.hschedF
    (by omega) hsol hH ht'.1 ht'.2 hl.1 hlmax
  have hreg := hF.regular
  have htimes := Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j
  have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
  have hch := hF.tA_chain
  rw [hpd, htimes.1, htimes.2.1, htimes.2.2.1, htimes.2.2.2.1] at hch
  have hrecG : (StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
      (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered (BoxesGeneric.blendStart d.pd d.j) :=
    hrecGta _ ⟨hch.1, le_rfl⟩
  have hrecB : (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)) := hrecBseg _ ⟨hch.2.1, le_rfl⟩
  have hfamG' : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tA d.pd d.j),
      (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t =
        (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t := by grind
  have hrecGall : ∀ t ∈ Icc (Readout.tIn d.pd d.j) (Readout.tA d.pd d.j),
      (StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
        (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) := by grind
  have hfamB' : ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
      (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t =
        (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t := by
    intro t ht; rw [htimes.2.1, htimes.2.2.1] at ht; exact hfamB ⟨hch.1.trans ht.1, ht.2⟩
  have hrecBall : ∀ t ∈ Icc (Readout.tA d.pd d.j) (Readout.tOne d.pd d.j),
      (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t) := by grind
  have hrecS' : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th),
      (BoxesGeneric.steerBoxes d.cS d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam t) := by grind
  have hEpsA : d.L.kEpsA * d.epsS ≤ d.eps ∧ 4 * d.L.kARate * d.W.CT * d.epsS ≤ d.eps :=
    ⟨hst.hsmall.epsA_eps, hst.hsmall.aRate_eps⟩
  have hLad : d.L.kClock + 4 * d.L.kRhoIncr + 4 * (d.L.kARate * d.W.CT) ≤ d.L.kEpsA := by
    have := hst.hDom.kEpsA_dom2; linarith
  have hB := BootBReadback.bootB_of_parts d hst hEpsA hLad hl hrecGta hfamG hrecBseg hfamB
    hrecS' ⟨hch.1, hch.2.1⟩ ht'.2
  have hΓi : 0 < (Readout.inputs d.pd d.j).Gam :=
    (Skeleton.ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j) ▸ hF.Gam_pos
  have hΛi : 0 < (Readout.inputs d.pd d.j).Lam :=
    (Skeleton.ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j) ▸ hF.Lam_pos
  have hsteer : ∀ t ∈ Icc (R.tOne (d.j + 1)) t', (R.zeta (d.j + 1) t) 0 =
      R.ZsteerAt d.P d.N1 d.k (d.j + 1) lam t := by
    intro t ht
    have ht2 : t ∈ Icc (d.S.tOne (d.j + 1)) (d.S.tB (d.j + 1)) := ⟨ht.1, ht.2.trans ht'.2⟩
    rw [familyReadout_ZsteerAt_eq d.W d.P d.N1 d.k d.j lam t hΓi.ne' hfam1
      ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩]
    have htimes := Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j
    have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
    have hch := hF.tA_chain
    rw [hpd, htimes.1, htimes.2.2.1, htimes.2.2.2.1] at hch
    exact ExactLanding.familyReadout_zeta1_eq_Zsteer_of_solves d.W hst.hP d.N1 d.k d.j hreg hΓi lam
      (hsol.mono (hch.1.trans hch.2.1) le_rfl) hfam1 (hch.1.trans hch.2.1) t ht2
  have hBJ : BootBJ d.W R (d.j + 1) t' := by
    refine ⟨?_, ht'.2, ?_⟩
    · rw [hF.tIn_eq]; rw [hF.tOne_eq] at ht'; exact hF.tIn_le_tOne.trans ht'.1
    · have h1 : t' ≤ R.tB (d.j + 1) := ht'.2
      have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
      rw [hF.tIn_eq, hpd, (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).1]
      rw [hF.tB_eq, hpd, (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).2.2.2.1] at h1
      have hhor : (Readout.stageSetup d.pd d.j).inp.horizon = d.W.CS / R.sigma (d.j + 1 - 2) := by
        change (Readout.inputs d.pd d.j).horizon = _
        rw [show d.pd = protocolData d.W.CS d.P d.N1 d.k from rfl,
          Skeleton.ReadoutDict.inputs_eq_scheduleOf]
        change (if d.j + 1 ≤ 1 then _ else
          d.W.CS / (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j - 1)) = _
        rw [ite_eq_right (by omega), show d.j + 1 - 2 = d.j - 1 by omega]
        rfl
      have hthor : (Readout.stageSetup d.pd d.j).thor =
          (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
      linarith
  have ht'B : t' ≤ Readout.tB d.pd d.j := by have h := ht'.2; rw [hF.tB_eq] at h; exact h
  have hBS : bootBS d.P R (d.j + 1) t' :=
    bootBS_of_recovered d hst hfam1 ht'B hsol ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩
      (fun t ht ↦ hrecS t ⟨ht.1, ht.2.trans ht'B⟩)
  have hU1 : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ∈
      (Readout.stageSetup d.pd d.j).U d.pd.th := by
    rw [← hfam1]
    have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
    have h := hF.tA_chain
    rw [hpd, (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).1,
      (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).2.2.1,
      (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).2.2.2.1] at h
    exact hsol.mem _ ⟨h.1.trans h.2.1, h.2.2⟩
  have hχ1 := chiOne_window_of_recovered d hst hfam1
    ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩ hU1 hUa hrecG hrecB
  have hs1 : BoxesGeneric.tiltScaleAt d.pd d.j ≤ 1 / 2 := by
    have h := hF.sTilt_le
    change (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).sAngle ≤ 1 / 2
    rw [← Skeleton.ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j]
    exact h
  have he4 := e4_bound_of_recovered d hst hfam1
    ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩ hU1 hrecB hs1
  have hW0 := W0_of_recovered d hst hfam1 ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩
    hrecB
  obtain ⟨hΘ1, hΩ1⟩ := top_signs_t1_of_recovered d hst hfam1
    ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩ htarget hrecB
  have hκ1 : 0 < kappa R (d.j + 1) (R.tOne (d.j + 1)) := by
    rw [hF.tOne_eq]
    exact (kappa_family d hst hsol ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩).2
  have hlo := hlo_of_record d hst h13d
  have hdomA : d.cS.carried.aPrevTolR ≤ d.L.kEpsA * d.epsS := by
    rw [hst.hcSeq]
    exact steer_aPrevTolR_le_kEpsA hst.hW hst.hL hst.hDom hst.hεs hst.hsmall
  have hdomκ : d.cS.carried.rhoDriftPrevR ≤ d.L.kKappa * d.epsS := by
    rw [hst.hcSeq]
    change (d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS ≤ d.L.kKappa * d.epsS
    exact mul_le_mul_of_nonneg_right hst.hDom.kKappa_dom3 hst.hεs.le
  have hκA :=
    kappaA_of_recovered d hst hsol ht' hfamG' hrecGall hfamB' hrecBall hrecS hlo hdomκ hdomA
  have hKus : 0 ≤ 2 * d.L.kGyr := by have := hst.hL.kGyr_pos; positivity
  have hus' : (Window.relTol (2 * d.L.kGyr * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)) := by
    have sd := hst.us0
    have hσ : 0 < Readout.sigma d.pd (d.j - 1) := by
      have h := hst.hH.sigma_pos d.j (Nat.lt_succ_self _)
      obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by omega⟩
      rw [hj'] at h ⊢
      rw [Nat.add_sub_cancel]
      exact (Skeleton.StageAux.Bridge.readout_sigma_succ d.W d.P d.N1 d.k j') ▸ h
    have hN : 0 < N d.P d.N1 (d.j + 1) :=
      zero_lt_one.trans (SteerClosedFacts.one_lt_N_of_one hst.hN1 (d.j + 1) (by omega))
    have h := us_window_of_us0 (K := 2 * d.L.kGyr * d.epsS) hσ hN sd.us0_lo sd.us0_hi
      (by have := hst.hL.kGyr_pos; have := hst.hεs; nlinarith)
    simp only [Window.relTol]
    exact h
  have hv0 := v0_of_recovered d hst hfam1 ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩
    htarget hrecB hχ1 hKus hus' hst.hDom.kV0_dom2
  refine ⟨hst.hsmall, by omega, hH, hB, hBJ, ht'.1, ht'.2, hBS, hl.1, hlmax, hsteer, hχ1, hW0, hv0,
    hκ1, ?_, he4, hΘ1, hΩ1, hκA⟩
  unfold e4
  field_simp
  ring

end StepFacts
end Leaves
end AffineCore
