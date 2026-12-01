/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ScheduleAux

public import AffineCore.Skeleton.Framework.StageAux.ClockPos
public import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ClockProj
import AffineCore.Skeleton.Framework.StageAux.CloseLandingExact
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH.PlantedState

/-!
# Positivity and size of the new clock at the end of a stage

At the end `tb` of stage `j` the steer boxes are recovered, and the ramp of the new layer is one.
Then the clock size `σ_{j+1}` it leaves behind is positive and `σ_{j+1}² ≥ (pTopLoR / 4) N^β`
(`clockPos_core`, `clockPos_of_standing`), and `σ_{j+1}²` is squeezed between the top layer's
gradient `N Pamp |ζ|` (`top_amp_le_sigma_sq_of_standing`) and that gradient plus `|A0|` and the old
layers (`sigma_sq_le_of_top_product`). These feed the clock window of the hold step and of `HypH`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseClockPos

open Protocol Protocol.StageSetup Leaves

/-- From the stage conclusions, the trajectory at `tb` lies in the recovered steer bands. -/
private theorem steer_recovered_tb {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    {B : Boxes m} {G Bl : RunData m} {taMax : ℝ}
    (hC : StageConclusions pr th S ⟨G, Bl, B.toRunData, taMax⟩) (h1b : S.t1 pr th ≤ S.tb pr th) :
    B.InRecovered (S.traj pr th (S.tb pr th)) := by
  rw [hC.traj_eq]
  exact (Boxes.toRunData_recovered B _).1
    (hC.family_recovered _ ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩ _ ⟨h1b, le_rfl⟩)

/-- At the end `tb` of stage `n + 1` the ramp of the new layer is one, since its ramp time `1/Γ` has
passed before `ta`. -/
private theorem ramp_top_tb (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ)
    (hΓ : 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam)
    (hΛ : 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam)
    (hta : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) :
    Readings.ramp P.eta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
      (Fin.last (n + 1)) = 1 := by
  rw [Protocol.stageSetup_succ_P, Readings.ramp_plant_last]
  apply hP.eta_one
  have hb : (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).blendLen = 1 :=
    ReadoutDict.inputs_blendLen W P N1 k (n + 1)
  have hs : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).steerLen := by
    rw [ReadoutDict.inputs_steerLen]; positivity
  have htin : Readout.tIn (protocolData W.CS P N1 k) (n + 1) =
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin := rfl
  have hlen : (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam⁻¹ ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th -
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin := by
    change _ ≤ (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta
        (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th +
      (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).blendLen /
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam +
      (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).steerLen /
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam - _
    rw [hb, one_div]
    have : 0 ≤ (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).steerLen /
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam :=
      div_nonneg hs hΓ.le
    linarith
  rw [htin]
  calc (1 : ℝ) = (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam *
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam⁻¹ :=
      (mul_inv_cancel₀ hΓ.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen hΓ.le

/-- In the recovered steer bands at `tb`, when the top gradient floor beats the base and the old
layers, the readout clock `σ_{n+2}` is positive and `σ_{n+2}² ≥ (pTopLoR / 4) N_{n+2}^β`. -/
private theorem clockPos_core (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ)
    {C : StageAnalysis.HypConsts} (cS : BoxesGeneric.SteerBoxConsts) {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hx : (BoxesGeneric.steerBoxes cS (protocolData W.CS P N1 k) (n + 1)).InRecovered
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)))
    (hΓ : 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam)
    (hΛ : 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam)
    (hta : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
    (hN : 0 < N P N1 (n + 2))
    (htgt : (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Nlay *
      (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).target =
      N P N1 (n + 2) ^ beta)
    (hl : 1 / 2 ≤ cS.lenLoR) (hp : 0 < cS.pTopLoR)
    (hdom : |(Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.A0| +
        ∑ i ∈ Finset.univ.erase (Fin.last (n + 1)),
          (if i.val + 1 = n + 1 then
            (1 + cS.carried.aPrevTolR) * BoxesGeneric.sigAt (protocolData W.CS P N1 k)
             (n + 1 - 1) ^ 2
            else (1 + cS.carried.aOldTolR) * BoxesGeneric.sigAt (protocolData W.CS P N1 k) i ^ 2) ≤
      (cS.lenLoR * cS.pTopLoR / 2) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay (Fin.last (n + 1)) *
          (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target)) :
    0 < (Protocol.readout W P N1 k).sigma (n + 2) ∧
      cS.pTopLoR / 4 * N P N1 (n + 2) ^ beta ≤ (Protocol.readout W P N1 k).sigma (n + 2) ^ 2 := by
  have hNl : (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Nlay = N P N1 (n + 2) := by rfl
  have hw := ramp_top_tb W P hP N1 k n hΓ hΛ hta
  have hramp : ∀ i : Fin (n + 2), 0 ≤
      Readings.ramp P.eta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) i ∧
      Readings.ramp P.eta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) i ≤ 1 :=
    fun i ↦ RecoverGParentCore.eta_mem_unit hP _
  have hNlast : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay (Fin.last (n + 1)) =
      (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Nlay := by
    rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    rfl
  have hNtop : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay
      (Fin.last (n + 1)) := by
    linarith
  have hsig : ∀ i : ℕ, i < n + 1 → 0 < Readout.sigma (protocolData W.CS P N1 k) i := by
    intro i hi
    rw [← Bridge.readout_sigma_succ]
    exact hH.sigma_pos (i + 1) (by omega)
  have htpos : 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Nlay *
      (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).target := by
    rw [htgt]; exact Real.rpow_pos_of_pos hN _
  have htarget : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target := by
    change 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).target
    rw [hNl] at htpos
    exact pos_of_mul_pos_right htpos hN.le
  have hdom' : |(Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.A0| +
        ∑ i ∈ Finset.univ.erase (Fin.last (n + 1)),
          ClockPos.oldTermBound cS (protocolData W.CS P N1 k) (n + 1) i ≤
      (cS.lenLoR * cS.pTopLoR / 2) *
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay (Fin.last (n + 1)) *
          (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target) := hdom
  have hsq := ClockPos.sigma_succ_sq_ge W P N1 k cS hx hw hramp hNtop hsig htarget hp.le hdom'
  have hb : 0 < N P N1 (n + 2) ^ beta := Real.rpow_pos_of_pos hN _
  have h2 : cS.pTopLoR / 4 * N P N1 (n + 2) ^ beta ≤
      (Protocol.readout W P N1 k).sigma (n + 2) ^ 2 := by
    refine le_trans ?_ hsq
    rw [hNlast]
    change cS.pTopLoR / 4 * N P N1 (n + 2) ^ beta ≤ (cS.lenLoR * cS.pTopLoR / 2) *
      ((Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Nlay *
        (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).target)
    rw [htgt]
    nlinarith [mul_pos hp hb]
  have hσ0 : 0 ≤ (Protocol.readout W P N1 k).sigma (n + 2) := by
    rw [Bridge.readout_sigma_succ]
    exact Real.sqrt_nonneg _
  have hq : 0 < cS.pTopLoR / 4 * N P N1 (n + 2) ^ beta := by positivity
  refine ⟨?_, h2⟩
  rcases eq_or_lt_of_le hσ0 with h | h
  · rw [← h] at h2
    linarith
  · exact h

/-- In standing, the rates `Γ` and `Λ` in the inputs of stage `j` are positive. -/
private theorem gam_pos_lam_pos (d : LeafData) (hst : GenStanding d) :
    0 < (Readout.inputs d.pd d.j).Gam ∧ 0 < (Readout.inputs d.pd d.j).Lam := by
  constructor
  · have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) :=
      hst.sched.Gam_pos
    rw [ReadoutDict.readout_Gam_succ] at h
    exact h
  · have h := hst.sched.Lam_pos
    rw [ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j] at h
    exact h

/-- In standing, with the stage conclusions of `recordOf d`, the trajectory at `tb` lies in the
recovered steer bands. -/
private theorem recovered_tb_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ((recordOf d).sBoxes d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) := by
  obtain ⟨hΓ, hΛ⟩ := gam_pos_lam_pos d hst
  have h1b : (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th ≤
      (Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := by
    change _ ≤ (Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th +
      (Readout.inputs d.pd d.j).steerLen / (Readout.inputs d.pd d.j).Gam
    have hs : 0 ≤ (Readout.inputs d.pd d.j).steerLen := by
      have e : (Readout.inputs d.pd d.j).steerLen = 1 + 1 / (Readout.inputs d.pd d.j).Lam :=
        ReadoutDict.inputs_steerLen d.W d.P d.N1 d.k d.j
      rw [e]; positivity
    have := div_nonneg hs hΓ.le
    linarith
  exact steer_recovered_tb (B := (recordOf d).sBoxes d.pd d.j) hC h1b

/-- In standing, the target of stage `j` is positive: the seed is negative and `-seed < target`. -/
private theorem stage_target_pos (d : LeafData) (hst : GenStanding d) :
    0 < (Readout.stageSetup d.pd d.j).inp.target := by
  have h1 : (Readout.stageSetup d.pd d.j).inp.seed < 0 := hst.growthFacts.seed_neg
  have h2 : -(Readout.stageSetup d.pd d.j).inp.seed < (Readout.stageSetup d.pd d.j).inp.target :=
    hst.growthFacts.seed_lt_target
  linarith

/-- The new clock size squared is the norm of `Gbelow` at the end `tb` of stage `j`. -/
private theorem sigma_succ_sq_eq (d : LeafData) :
    d.S.sigma (d.j + 1) ^ 2 =
      ‖Readings.Gbelow d.pd.pr.eta (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
        ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (d.j + 2)‖ := by
  change (Protocol.readout d.W d.P d.N1 d.k).sigma (d.j + 1) ^ 2 = _
  rw [Bridge.readout_sigma_succ]
  change Real.sqrt _ ^ 2 = _
  rw [Real.sq_sqrt (norm_nonneg _)]
  rfl

/-- In standing, the clock sizes of the stages before `j` are positive. -/
private theorem sigma_pos_of_lt (d : LeafData) (hst : GenStanding d) :
    ∀ i : ℕ, i < d.j → 0 < Readout.sigma d.pd i := by
  intro i hi
  change 0 < Readout.sigma (protocolData d.W.CS d.P d.N1 d.k) i
  rw [← Bridge.readout_sigma_succ]
  exact hst.hH.sigma_pos (i + 1) (by omega)

/-- For leaf data in standing with the stage conclusions of `recordOf d`, the new clock is positive
and `σ_{j+1}² ≥ (pTopLoR / 4) N^β`. -/
theorem clockPos_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    0 < d.S.sigma (d.j + 1) ∧ d.cS.pTopLoR / 4 * N d.P d.N1 (d.j + 1) ^ beta ≤
      d.S.sigma (d.j + 1) ^ 2 := by
  have htgt := GrowthPlanting.nlay_mul_target_eq hst
  have hNl := GrowthPlanting.inputs_Nlay_eq d
  have hN : 0 < N d.P d.N1 (d.j + 1) :=
    lt_trans zero_lt_one (GrowthPlanting.one_lt_N_of_standing hst (d.j + 1) (by omega))
  obtain ⟨hΓ, hΛ⟩ := gam_pos_lam_pos d hst
  have hx := recovered_tb_of_standing d hst hC
  have hdom := hst.initBS.s_clock_dom
  have hl := hst.initBS.s_lenLoR_half
  have hp := hst.initBS.s_pTopLoR_pos
  have hj := hst.one_le
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by simp only at hj; omega⟩
    exact clockPos_core W P hst.hP N1 k cS hst.hH hx hΓ hΛ hC.ta_mem.1.le hN htgt hl hp hdom

/-- In the recovered steer bands at `tb`, the top layer's gradient `N Pamp |ζ|` is at most
`|Gbelow|`. -/
private theorem top_amp_le_norm_Gbelow (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (N1 : ℝ) (hN1 : 1 ≤ N1)
    (k : ℕ → ℕ) (cS : BoxesGeneric.SteerBoxConsts) {n : ℕ}
    (hx : (BoxesGeneric.steerBoxes cS (protocolData W.CS P N1 k) (n + 1)).InRecovered
      ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)))
    (hΓ : 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Gam)
    (hΛ : 0 < (Readout.inputs (protocolData W.CS P N1 k) (n + 1)).Lam)
    (hta : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tin ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th)
    (hsig : ∀ i : ℕ, i < n + 1 → 0 < Readout.sigma (protocolData W.CS P N1 k) i)
    (htarget : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).inp.target)
    (hp : 0 < cS.pTopLoR) (htP : cS.carried.aPrevTolR ≤ 1) (htO : cS.carried.aOldTolR ≤ 1)
    (hlen : 0 < cS.conf.lenLo) (hpsi : cS.conf.psiMax ≤ Real.pi / 2)
    (hζ1 : Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th))
        (Fin.last (n + 1)) 0 = 0) :
    N P N1 (n + 2) *
        (Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj
          (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th
              ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
                (protocolData W.CS P N1 k).pr
              (protocolData W.CS P N1 k).th)) (Fin.last (n + 1)) *
          ‖Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
            ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
              ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
                (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th))
            (Fin.last (n + 1))‖) ≤
      ‖Readings.Gbelow (protocolData W.CS P N1 k).pr.eta
        (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th
          ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th))
        (n + 1 + 2)‖ := by
  set pd := protocolData W.CS P N1 k
  set Q := (Readout.stageSetup pd (n + 1)).P with hQ
  set xb := (Readout.stageSetup pd (n + 1)).traj pd.pr pd.th
      ((Readout.stageSetup pd (n + 1)).tb pd.pr pd.th) with hxb
  set tb := (Readout.stageSetup pd (n + 1)).tb pd.pr pd.th
  have hx' := hx
  unfold BoxesGeneric.steerBoxes at hx'
  rw [Boxes.ofList_inRecovered] at hx'
  obtain ⟨hconf, hbox⟩ := hx'
  have hconf' : |xb.psi| ≤ cS.conf.psiMax ∧ ∀ i : Fin (n + 2), Mat2.det (xb.M i) = 1 ∧
      ‖xb.M i‖ ≤ cS.conf.frameK / BoxesGeneric.tiltScaleAt pd i ∧
      |xb.Theta i| ≤ BoxesGeneric.thetaCap cS.conf pd (n + 1) i ∧
          |xb.Omega i| ≤ BoxesGeneric.omegaCap cS.conf pd (n + 1) i ∧
      cS.conf.lenLo ≤ ‖Readings.zeta Q xb i‖ ∧ ‖Readings.zeta Q xb i‖ ≤ cS.conf.lenHi ∧
      ((1 / 8 : ℝ) ≤ (Readings.zeta Q xb i) 1 ∧
          (n + 1 ≤ i.val + 1 → cS.conf.z2Lo ≤ (Readings.zeta Q xb i) 1)) :=
    hconf
  have bP := hbox _ (BoxesGeneric.spec_PampTop_mem cS pd (n + 1))
  have baP := hbox _ (BoxesGeneric.spec_AratioPrev_mem_steer cS pd (n + 1))
  dsimp only [BoxesGeneric.specPampTop, BoxesGeneric.specAratioPrev] at bP baP
  simp only [BoxesGeneric.setupAt] at baP
  rw [← hQ] at baP
  have hNi : ∀ i : Fin (n + 2), 0 < Q.Nlay i := by
    intro i
    have h : (Readout.stageOut pd (n + 1)).P.Nlay ⟨i.val, i.isLt⟩ = N P N1 (i.val + 1) :=
      ReadoutDict.stageOut_P_Nlay_eq' W P N1 k (n + 1) i.val i.isLt
    have hi : (⟨i.val, i.isLt⟩ : Fin (n + 2)) = i := Fin.ext rfl
    rw [hi] at h
    change Q.Nlay i = N P N1 (i.val + 1) at h
    rw [h]
    have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P hP.one_le_A0
    exact lt_of_lt_of_le zero_lt_one (ScheduleAux.one_le_N P N1 h0 hN1 (i.val + 1))
  have hramp : ∀ i : Fin (n + 2), 0 ≤ Readings.ramp pd.pr.eta Q tb i :=
    fun i ↦ (RecoverGParentCore.eta_mem_unit hP _).1
  have hTh : ∀ i : Fin (n + 2), xb.Theta i ≤ 0 := by
    intro i
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      have h := (le_div_iff₀ htarget).1 bP.1
      unfold Readings.Pamp at h
      nlinarith [hp, htarget]
    · have hiv : i.val < n + 1 := by grind
      have hA : 0 ≤ Readings.Aamp Q xb i := by
        by_cases hpar : i.val + 1 = n + 1
        · have hpi : i = BoxesGeneric.prevIdx (n + 1) :=
            Fin.ext (by change i.val = n + 1 - 1; omega)
          rw [hpi]
          have hs := hsig (n + 1 - 1) (by omega)
          have hs2 : (0 : ℝ) < BoxesGeneric.sigAt pd (n + 1 - 1) ^ 2 := pow_pos hs 2
          have h := (le_div_iff₀ hs2).1 baP.1
          nlinarith
        · have hio : i.val < n + 1 - 1 := by omega
          have bO := hbox _ (BoxesGeneric.spec_AratioOld_mem_steer cS pd (n + 1) ⟨i.val, hio⟩)
          dsimp only [BoxesGeneric.spec_AratioOld] at bO
          simp only [BoxesGeneric.setupAt] at bO
          rw [← hQ] at bO
          have hii : (⟨i.val, by omega⟩ : Fin (n + 2)) = i := Fin.ext rfl
          rw [hii] at bO
          have hs := hsig i.val hiv
          have hs2 : (0 : ℝ) < BoxesGeneric.sigAt pd i ^ 2 := pow_pos hs 2
          have h := (le_div_iff₀ hs2).1 bO.1
          nlinarith
      unfold Readings.Aamp Readings.Pamp at hA
      have hz : 0 < ‖Readings.zeta Q xb i‖ := hlen.trans_le (hconf'.2 i).2.2.2.2.1
      have hNz : 0 < Q.Nlay i * ‖Readings.zeta Q xb i‖ := mul_pos (hNi i) hz
      by_contra hcon
      nlinarith
  have hz2' : ∀ i : Fin (n + 2), 0 ≤ (Readings.zeta Q xb i) 1 := fun i ↦
    le_trans (by norm_num) (hconf'.2 i).2.2.2.2.2.2.1
  have hb : 0 ≤ (Readings.baseDir xb) 1 := by
    rw [ClockProj.baseDir_snd]
    have hψ := abs_le.1 (hconf'.1.trans hpsi)
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1], hψ.2⟩
  have hA0 : 0 ≤ Q.A0 := by
    have h : (Readout.stageOut pd (n + 1)).P.A0 = P.A0 :=
      ReadoutDict.stageOut_P_A0_eq W P N1 k (n + 1)
    change Q.A0 = P.A0 at h
    rw [h]; linarith [hP.one_le_A0]
  have hmain := ClockProj.top_le_norm_Gbelow pd.pr.eta Q tb xb hramp (fun i ↦ (hNi i).le)
      hTh hz2' hA0 hb
  have hw : Readings.ramp pd.pr.eta Q tb (Fin.last (n + 1)) = 1 :=
    ramp_top_tb W P hP N1 k n hΓ hΛ hta
  have hNlast : Q.Nlay (Fin.last (n + 1)) = N P N1 (n + 2) := by
    change (Readout.stageSetup pd (n + 1)).P.Nlay (Fin.last (n + 1)) = _
    rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
    exact ReadoutDict.inputs_Nlay W P N1 k (n + 1)
  have hζ2 : (Readings.zeta Q xb (Fin.last (n + 1))) 1 =
      ‖Readings.zeta Q xb (Fin.last (n + 1))‖ := by
    have hsq : ‖Readings.zeta Q xb (Fin.last (n + 1))‖ ^ 2 =
        ((Readings.zeta Q xb (Fin.last (n + 1))) 1) ^ 2 := by
      rw [normSq_coord, hζ1]; ring
    have h0 : 0 ≤ (Readings.zeta Q xb (Fin.last (n + 1))) 1 := hz2' _
    have := (sq_eq_sq₀ (norm_nonneg _) h0).1 hsq
    exact this.symm
  rw [hw, hNlast, hζ2, one_mul, mul_assoc] at hmain
  exact hmain

/-- For leaf data in standing with the stage conclusions, the top layer's gradient at `tb` is at
most `σ_{j+1}²`. -/
theorem top_amp_le_sigma_sq_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (htP : d.cS.carried.aPrevTolR ≤ 1) (htO : d.cS.carried.aOldTolR ≤ 1)
    (hlen : 0 < d.cS.conf.lenLo) (hpsi : d.cS.conf.psiMax ≤ Real.pi / 2) :
    N d.P d.N1 (d.j + 1) *
        (Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
            (Fin.last d.j) *
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
            ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
              ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j)‖) ≤
      d.S.sigma (d.j + 1) ^ 2 := by
  have hj := hst.one_le
  obtain ⟨hΓ, hΛ⟩ := gam_pos_lam_pos d hst
  have hx := recovered_tb_of_standing d hst hC
  have hζ1 := CloseLandingExact.zeta1_top_landed d.W hst.hP d.N1 d.k d.j hC hΓ hΛ
  have htarget := stage_target_pos d hst
  have hp := hst.initBS.s_pTopLoR_pos
  have hsig := sigma_pos_of_lt d hst
  rw [sigma_succ_sq_eq d]
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by simp only at hj; omega⟩
    exact top_amp_le_norm_Gbelow W P hst.hP N1 hst.hN1.le k cS hx hΓ hΛ hC.ta_mem.1.le hsig htarget
        hp htP htO hlen hpsi hζ1

/-- For leaf data in standing with the stage conclusions, if the top gradient at `tb` is at most
`M`, then `σ_{j+1}² ≤ M + |A0| + Σ oldTermBound`. -/
theorem sigma_sq_le_of_top_product (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) {M : ℝ}
    (hM : N d.P d.N1 (d.j + 1) *
        (Readings.Pamp ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
          ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))
            (Fin.last d.j) *
          ‖Readings.zeta (Readout.stageSetup d.pd d.j).P
            ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
              ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)) (Fin.last d.j)‖) ≤ M) :
    d.S.sigma (d.j + 1) ^ 2 ≤
      M + |(Readout.stageSetup d.pd d.j).P.A0| + ∑ i ∈ Finset.univ.erase (Fin.last d.j),
        ClockPos.oldTermBound d.cS d.pd d.j i := by
  have hj := hst.one_le
  obtain ⟨hΓ, hΛ⟩ := gam_pos_lam_pos d hst
  have hx := recovered_tb_of_standing d hst hC
  have htarget := stage_target_pos d hst
  have hp := hst.initBS.s_pTopLoR_pos
  have hNl := GrowthPlanting.inputs_Nlay_eq d
  have hsig := sigma_pos_of_lt d hst
  rw [sigma_succ_sq_eq d]
  cases d with
  | mk W L P eps epsS dev N1 k C cG cB cS K k1 j =>
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by simp only at hj; omega⟩
    have hw := ramp_top_tb W P hst.hP N1 k n hΓ hΛ hC.ta_mem.1.le
    have hramp : ∀ i : Fin (n + 2), 0 ≤
        Readings.ramp P.eta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) i ∧
        Readings.ramp P.eta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th) i ≤ 1 :=
      fun i ↦ RecoverGParentCore.eta_mem_unit hst.hP _
    have hNlast : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay
        (Fin.last (n + 1)) = N P N1 (n + 2) := by
      rw [Protocol.stageSetup_succ_P, Planting.Nlay_plant_last]
      exact ReadoutDict.inputs_Nlay W P N1 k (n + 1)
    have hNtop : 0 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay
        (Fin.last (n + 1)) := by
      rw [hNlast]
      exact (lt_trans zero_lt_one (GrowthPlanting.one_lt_N_of_standing hst (n + 2) (by omega))).le
    have bP : cS.pTopLoR ≤ Readings.Pamp
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
          (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)) (Fin.last (n + 1)) / (Readout.stageSetup (protocolData
            W.CS P N1 k) (n + 1)).inp.target := by
      have hx' : (BoxesGeneric.steerBoxes cS (protocolData W.CS P N1 k) (n + 1)).InRecovered
          ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th)) := hx
      unfold BoxesGeneric.steerBoxes at hx'
      rw [Boxes.ofList_inRecovered] at hx'
      have b := hx'.2 _ (BoxesGeneric.spec_PampTop_mem cS _ (n + 1))
      exact b.1
    have hTheta :
        ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
          (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)).Theta (Fin.last (n + 1)) ≤ 0 := by
      have h := (le_div_iff₀ htarget).1 bP
      unfold Readings.Pamp at h
      nlinarith [hp, htarget]
    have hM' : (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P.Nlay (Fin.last (n + 1)) *
        Readings.Pamp ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj
          (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
            (protocolData W.CS P N1 k).pr
            (protocolData W.CS P N1 k).th)) (Fin.last (n + 1)) *
        ‖Readings.zeta (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
          ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).traj
            (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
            ((Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).tb
              (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th))
          (Fin.last (n + 1))‖ ≤ M := by
      rw [hNlast, mul_assoc]
      exact hM
    exact ClockPos.norm_Gbelow_le_of_top_product cS (protocolData W.CS P N1 k) hx hw hramp hNtop
        hsig hTheta hM'

end CloseClockPos
end StageAux
end Skeleton
end AffineCore
