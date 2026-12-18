/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.Stage2Blend
import AffineCore.Skeleton.Framework.StageAux.PlantingSlopeAt
import AffineCore.Skeleton.Framework.StageAux.Conclusions

/-!
# The blend of the second stage is quiet

At stage index `1` in standing, every member of the landing family runs quietly from `tin` to `t1`
(`quietRun_of_genStanding`, from `Stage2Blend`). Read on the protocol readout this says that on the
blend window `[tA 2, tOne 2]` the first layer keeps zero tilt and zero vorticity amplitude
(`parent_quiet_blend`) and the coefficients `a` and `b` of the second layer stay at their values at
`tA 2` (`coef_const_blend_two`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2QuietBlend

open Leaves

/-- At stage two each member of the family runs quietly from `tin` to `t1`, and
`tin < ta ≤ t1 ≤ tb`. -/
private theorem quietRun_of_genStanding (d : LeafData) (hst : GenStanding d) (hj : d.j = 1)
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    {l : ℝ} (hl : l ∈ Icc 0 (Protocol.Readout.stageSetup d.pd d.j).inp.lamMax) :
    Stage2Growth.QuietRun (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr.eta
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).P
        (StageField.control (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).P
          (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).clock
          ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).frozenWith
            (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
            (Protocol.protocolData d.W.CS d.P d.N1 d.k).th 0 0 0))
        ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).U
          (Protocol.protocolData d.W.CS d.P d.N1 d.k).th)
          (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).tin
          ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).t1
            (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
            (Protocol.protocolData d.W.CS d.P d.N1 d.k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).family
          (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
          (Protocol.protocolData d.W.CS d.P d.N1 d.k).th l) ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).tin <
        (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).ta
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).ta
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).t1
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).t1
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) 1).tb
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  dsimp only [LeafData.j] at hj
  subst hj
  dsimp only [LeafData.S, LeafData.pd] at hC hl ⊢
  have hP : P.Admissible := hst.hP
  have hpf := ReadoutAlong.profileFacts_protocolData (CS := W.CS) hP N1 k
  have hth := ReadoutAlong.thresholds_protocolData W.CS P N1 k
  have hN1 : 1 < N1 := hst.hN1
  have hN : ∀ i : ℕ, 1 ≤ i → N P N1 i ≠ 0 := by
    suffices h : ∀ i : ℕ, 0 < N P N1 (i + 1) from
      fun i hi ↦ by obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩; exact (h i).ne'
    intro i
    induction i with
    | zero => change 0 < N1; linarith
    | succ i ih =>
      change 0 < N P N1 (i + 1) ^ Q P (i + 2)
      exact pow_pos ih _
  have hN' : ∀ i : Fin 2, (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P.Nlay
      i ≠ 0 := by
    intro i; rw [ReadoutAlong.stageSetup_P_Nlay]; exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  have hS := hst.sched
  have hΓ2 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.Gam := by
    have := hS.Gam_pos
    dsimp only [LeafData.S] at this
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hΛ2 : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.Lam := by
    have := hS.Lam_pos; dsimp only [LeafData.S] at this
    rw [Skeleton.ReadoutDict.readout_Lam_succ] at this; exact this.le
  have hR : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) :=
    { profiles := hpf, thresholds := hth, freq := hN', Gam_nonneg := hΓ2.le, Lam_nonneg := hΛ2,
      blend_nonneg := by
        have hbl :
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.blendLen = 1 :=
          Skeleton.ReadoutDict.inputs_blendLen W P N1 k 1
        rw [hbl]; exact div_nonneg zero_le_one hΓ2.le }
  have ht1tb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    have hsl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.steerLen =
        1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.Lam :=
      Skeleton.ReadoutDict.inputs_steerLen W P N1 k 1
    change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.steerLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.Gam
    rw [hsl]
    have :
        0 ≤ (1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.Lam) /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).inp.Gam :=
      div_nonneg (by have := one_div_nonneg.2 hΛ2; linarith) hΓ2.le
    linarith
  have htinta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := tin_lt_ta hC
  have htat1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Protocol.StageSetup.ta_le_t1_of hR
  obtain ⟨-, -, -, hsolv, -⟩ := hC.noDefault
  have hfam :
      ODE.SolvesOn ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) :=
    ODE.flow_solvesOn (ReadoutAlong.uniqueSolutions_protocolData W hP N1 k hN 1 _ _ _) (hsolv l hl)
  have hpre :
      ODE.SolvesOn ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).preField
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) :=
    (hfam.mono le_rfl ht1tb).congr_field (fun s hs ↦
      Protocol.StageSetup.agree_free_of hR l s _ hs.2.le)
  have et : (Protocol.readout W P N1 k).tIn 2 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tIn_succ W P N1 k 1
  have hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1) = 1 := by
    have h := (hst.idx 1 (Nat.lt_succ_self 1)).2
    dsimp only [LeafData.pd] at h
    exact h
  obtain ⟨etIn, -, -, _, -, etraj, eP⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 1
  have hx0 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin := by
    rw [Protocol.StageSetup.StageLeaves.family_self, Protocol.traj_tin]
  have hZ := Bridge.readout_zeta_eq W P N1 k hidx (0 : Fin 2)
  have hO := Bridge.readout_Omega_eq W P N1 k hidx (0 : Fin 2)
  have hM := Bridge.readout_M_eq W P N1 k hidx (0 : Fin 2)
  simp only [Fin.val_zero, zero_add] at hZ hO hM
  rw [eP, etraj, etIn] at hZ
  rw [etraj, etIn] at hO hM
  have hzl : (Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin) 0) 0 = 0 := by
    have h : ((Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tIn 2)) 0 = 0 :=
      hst.hH.land_zeta1
    rw [et, etIn, hZ] at h
    rwa [hx0]
  have hOl :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin).Omega 0 = 0 := by
    have h : (Protocol.readout W P N1 k).Omega 1 ((Protocol.readout W P N1 k).tIn 2) = 0 :=
      hst.hH.land_Omega
    rw [et, etIn, hO] at h
    rwa [hx0]
  have hdl :
      Mat2.det (((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin).M 0) ≠ 0 := by
    have h : Mat2.det ((Protocol.readout W P N1 k).M 1 ((Protocol.readout W P N1 k).tIn 2)) = 1 :=
      hst.hH.det_one 1 le_rfl (by norm_num)
    rw [et, etIn, hM] at h
    rw [hx0, h]
    exact one_ne_zero
  have hBR := Stage2Blend.BlendRun.of_preField (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) hpre hzl hOl hdl
  have hQ := hBR.quietRun_of_Uopen hpf.eta_smooth.continuous
      (th := (Protocol.protocolData W.CS P N1 k).th) (fun x hx ↦ hx)
    hth.det hth.len hth.z2
  exact ⟨hQ, htinta, htat1, ht1tb⟩

/-- In standing at stage index `1`, for every kick `l ∈ [0, lamMax]` and every `t` in the blend
window `[tA 2, tOne 2]`, the family readout has `phi 1 t = 0` and `Omega 1 t = 0`: the first layer
does not move during the second blend. -/
theorem parent_quiet_blend (d : LeafData) (hst : GenStanding d) (hj : d.j = 1)
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1)),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).phi (d.j + 1 - 1) t = 0 ∧
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).Omega (d.j + 1 - 1) t = 0 := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  dsimp only [LeafData.j] at hj
  subst hj
  dsimp only [LeafData.S, LeafData.pd] at hC ⊢
  intro l hl t ht
  obtain ⟨hQ, htinta, -, ht1tb⟩ := quietRun_of_genStanding _ hst rfl hC hl
  dsimp only at hQ htinta ht1tb
  obtain ⟨etIn, -, -, etB, -, -, eP⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 1
  have eA : (Protocol.readout W P N1 k).tA 2 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [Bridge.readout_tA_succ]; rfl
  have eO : (Protocol.readout W P N1 k).tOne 2 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [Bridge.readout_tOne_succ]; rfl
  rw [eA, eO] at ht
  have htI : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    ⟨(htinta.le.trans ht.1), ht.2⟩
  have hz := hQ.zeta_zero_fst_eq_zero t htI
  have hΩ := hQ.Omega_zero_eq_zero t htI
  have hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 1 := by
    rw [etIn, etB]; exact ⟨htI.1, ht.2.trans ht1tb⟩
  refine ⟨?_, ?_⟩
  · have hφ := Bridge.familyReadout_phi_eq W P N1 k l hw (0 : Fin 2)
    simp only [Fin.val_zero, zero_add] at hφ
    change (Protocol.familyReadout W P N1 k 2 l).phi 1 t = 0
    rw [hφ, eP]
    unfold Readings.ehat
    rw [Skeleton.ReadoutDict.unitVec_apply, hz, zero_div, Real.arcsin_zero]
  · have hΩ' := Bridge.familyReadout_Omega_eq W P N1 k l hw (0 : Fin 2)
    simp only [Fin.val_zero, zero_add] at hΩ'
    change (Protocol.familyReadout W P N1 k 2 l).Omega 1 t = 0
    rw [hΩ']
    exact hΩ

/-- In standing at stage index `1`, for every kick `l ∈ [0, lamMax]` the coefficients `acoef` and
`bcoef` of layer `2` in the family readout are constant on the blend window `[tA 2, tOne 2]`. -/
theorem coef_const_blend_two (d : LeafData) (hst : GenStanding d) (hj : d.j = 1)
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup d.pd d.j).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1)),
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1) t =
            (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).acoef d.P d.N1 d.k (d.j + 1)
              ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1)) ∧
          (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1) t =
            (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) l).bcoef d.P d.N1 (d.j + 1)
              ((Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1)) := by
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  dsimp only [LeafData.j] at hj
  subst hj
  dsimp only [LeafData.S, LeafData.pd] at hC ⊢
  intro l hl t ht
  obtain ⟨hQ, htinta, htat1, ht1tb⟩ := quietRun_of_genStanding _ hst rfl hC hl
  dsimp only at hQ htinta htat1 ht1tb
  have hP : P.Admissible := hst.hP
  have et : (Protocol.readout W P N1 k).tIn 2 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 :=
    Bridge.readout_tIn_succ W P N1 k 1
  have hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1) = 1 := by
    have h := (hst.idx 1 (Nat.lt_succ_self 1)).2
    dsimp only [LeafData.pd] at h
    exact h
  obtain ⟨etIn, -, -, etB, -, etraj, eP⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 1
  have hx0 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin := by
    rw [Protocol.StageSetup.StageLeaves.family_self, Protocol.traj_tin]
  have hZ := Bridge.readout_zeta_eq W P N1 k hidx (0 : Fin 2)
  simp only [Fin.val_zero, zero_add] at hZ
  rw [eP, etraj, etIn] at hZ
  have eA : (Protocol.readout W P N1 k).tA 2 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [Bridge.readout_tA_succ]; rfl
  have eO : (Protocol.readout W P N1 k).tOne 2 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [Bridge.readout_tOne_succ]; rfl
  rw [eA, eO] at ht
  rw [eA]
  have htI : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    ⟨(htinta.le.trans ht.1), ht.2⟩
  have haI : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∈
      Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    ⟨htinta.le, htat1⟩
  have hwt : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 1 := by
    rw [etIn, etB]; exact ⟨htI.1, ht.2.trans ht1tb⟩
  have hwa : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 1 := by
    rw [etIn, etB]; exact ⟨htinta.le, htat1.trans ht1tb⟩
  have hramp :
      ∀ s ∈ Icc (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      Readings.ramp (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P s 0 = 1 := by
    intro s hs
    have h := PlantingSlopeAt.ramp_parent_eq_one_of_le (n := 0) hst.hH hP (t := s)
        (by rw [etIn]; exact hs.1)
    exact h
  have hz2 :
      0 < (Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin) 0) 1 := by
    have h :
        C.zeta2Floor ≤ ((Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tIn 2)) 1 :=
      hst.hH.zeta2_floor 1 le_rfl (by norm_num)
    rw [et, etIn, hZ] at h
    rw [hx0]
    exact hst.cpos.zeta2Floor_pos.trans_le h
  have hchart :
      ∀ s ∈ Icc (Protocol.Readout.stageSetup
        (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 ≤ s ∧
      s ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 1 →
      ∀ i' : Fin 2, i'.val + 1 < (1 : Fin 2).val + 1 →
        0 < (Protocol.familyReadout W P N1 k 2 l).zeta (i'.val + 1) s 1 := by
    intro s hs hws i' hi'
    have hi0 : i' = 0 := by omega
    subst hi0
    rw [Bridge.familyReadout_zeta_eq W P N1 k l hws (0 : Fin 2), eP, hQ.zeta_zero_eq s hs]
    exact hz2
  refine ⟨?_, ?_⟩
  · have h1 := ReadoutAlong.familyReadout_acoef_eq W P N1 k l hwt (1 : Fin 2) (hchart t htI hwt)
    have h2 := ReadoutAlong.familyReadout_acoef_eq W P N1 k l hwa (1 : Fin 2) (hchart _ haI hwa)
    simp only [Fin.val_one] at h1 h2
    change (Protocol.familyReadout W P N1 k 2 l).acoef P N1 k 2 t =
        (Protocol.familyReadout W P N1 k 2 l).acoef P N1 k 2 _
    rw [h1, h2, hQ.acoef_one_eq hramp t htI, hQ.acoef_one_eq hramp _ haI]
  · have h1 := ReadoutAlong.familyReadout_bcoef_eq W P N1 k l hwt (1 : Fin 2)
    have h2 := ReadoutAlong.familyReadout_bcoef_eq W P N1 k l hwa (1 : Fin 2)
    simp only [Fin.val_one] at h1 h2
    change (Protocol.familyReadout W P N1 k 2 l).bcoef P N1 2 t =
        (Protocol.familyReadout W P N1 k 2 l).bcoef P N1 2 _
    rw [h1, h2, hQ.bcoef_one_eq t htI, hQ.bcoef_one_eq _ haI]

end Stage2QuietBlend
end StageAux
end Skeleton
end AffineCore
