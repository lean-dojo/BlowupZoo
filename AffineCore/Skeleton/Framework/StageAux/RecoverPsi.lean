/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.Hitting
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.PlantBridge

import AffineCore.Skeleton.Framework.StageAux.RigidBase
public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes

/-!
# Recovering the angle `psi` from the first layer

During the blend and steer of a later stage the angle `psi` is read off the first layer. Its
covector is turned only by the stirring, so it stays a fixed multiple of `unitAt (s* - psi)`
(`FirstRigid`, `firstRigid_transport`), and `s* - psi` is the tilt of the first layer. That tilt is
the tilt of the layer under the newest minus the relative tilts in between (`abs_tilt_first_le`),
and the boxes bound both. `psi_recoverS_of` and `psi_recoverB_of` turn this into the recovery of the
angle box `|s* - psi| ≤ psiTolR s*` of the steer and of the blend.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverPsi

open Readings BoxesGeneric Protocol Protocol.StageSetup

/-- The first covector is `r · unitAt (s* - psi)`. -/
def FirstRigid {n : ℕ} (P : Planting (n + 1)) (sStar r : ℝ) (y : StageState (n + 1)) : Prop :=
  zeta P y ⟨0, Nat.succ_pos n⟩ = r • Mat2.unitAt (sStar - y.psi)

/-- Along a solution of a stage field with invertible first flow map, `FirstRigid` at the start
holds at every later time. -/
private theorem firstRigid_transport {n : ℕ} {eta : ℝ → ℝ} {P : Planting (n + 1)}
    {u : ℝ → StageState (n + 1) → ℝ} {U : Set (StageState (n + 1))} {a c : ℝ}
    {x : ℝ → StageState (n + 1)} (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x)
    (hdet : Mat2.det ((x a).M ⟨0, Nat.succ_pos n⟩) ≠ 0)
    {sStar r : ℝ} (ha : FirstRigid P sStar r (x a)) :
    ∀ t ∈ Icc a c, FirstRigid P sStar r (x t) := by
  intro t ht
  unfold FirstRigid at ha ⊢
  rw [RigidBase.zeta_first hx (Nat.succ_pos n) hdet ht, ha, ContinuousLinearMap.map_smul,
    Stage1Basics.rot_unitAt]
  congr 2
  ring

/-- An upward first covector whose tilt plus `psi` is `s*` satisfies `FirstRigid` with `r = ‖ζ‖`. -/
private theorem firstRigid_of_chart {n : ℕ} (P : Planting (n + 1)) (y : StageState (n + 1))
    (h2 : 0 < zeta P y ⟨0, Nat.succ_pos n⟩ 1) {sStar : ℝ}
    (hϑ : Real.arcsin (ehat P y ⟨0, Nat.succ_pos n⟩ 0) + y.psi = sStar) :
    FirstRigid P sStar ‖zeta P y ⟨0, Nat.succ_pos n⟩‖ y := by
  unfold FirstRigid
  have h := ReadoutDict.unitAt_arcsin_unitVec h2
  have hang : sStar - y.psi = Real.arcsin (ehat P y ⟨0, Nat.succ_pos n⟩ 0) := by linarith
  rw [hang]
  unfold ehat
  rw [h, ReadoutDict.norm_smul_unitVec]

/-- Under `FirstRigid` with `r > 0` and `|s* - psi| ≤ π/2`, the tilt of the first layer is
`s* - psi` and its covector is upward or horizontal. -/
private theorem tilt_first_eq_of_firstRigid {n : ℕ} (P : Planting (n + 1)) (y : StageState (n + 1))
    {sStar r : ℝ} (hr : 0 < r) (h : FirstRigid P sStar r y)
    (hψ : |sStar - y.psi| ≤ Real.pi / 2) :
    tiltIdx P y ⟨0, Nat.succ_pos n⟩ = sStar - y.psi ∧ 0 ≤ zeta P y ⟨0, Nat.succ_pos n⟩ 1 := by
  unfold FirstRigid at h
  obtain ⟨u0, u1⟩ := Mat2.unitAt_coord (sStar - y.psi)
  have hnorm : ‖zeta P y ⟨0, Nat.succ_pos n⟩‖ = r := by
    rw [h, norm_smul, Stage1Basics.norm_unitAt, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨hlo, hhi⟩ := abs_le.1 hψ
  constructor
  · unfold tiltIdx
    rw [ReadoutDict.unitVec_apply, hnorm, h, PiLp.smul_apply, smul_eq_mul, u0,
      mul_div_cancel_left₀ _ hr.ne', Real.arcsin_sin hlo hhi]
  · rw [h, PiLp.smul_apply, smul_eq_mul, u1]
    exact mul_nonneg hr.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hlo hhi)

/-- The tilt of the first layer is at most the tilt bound `A` of the layer under the newest plus the
bounds on the relative tilts in between. -/
private theorem abs_tilt_first_le {j : ℕ} (P : Planting (j + 1)) (y : StageState (j + 1))
    {A : ℝ} {w : Fin (j + 1) → ℝ} (hprev : |tiltIdx P y (prevIdx j)| ≤ A)
    (hvth : ∀ l : Fin (j + 1), 0 < l.val → l.val ≤ j - 1 → |varthetaIdx P y l| ≤ w l) :
    |tiltIdx P y ⟨0, Nat.succ_pos j⟩| ≤
      A + ∑ l : Fin (j + 1),
        if (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) < l ∧ l ≤ prevIdx j then w l else 0 := by
  have hki : (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) ≤ prevIdx j := Fin.le_def.2 (Nat.zero_le _)
  have hwin : ∀ l : Fin (j + 1), (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) < l → l ≤ prevIdx j →
      -w l ≤ BoxesGrowth.relTilt P y l ∧ BoxesGrowth.relTilt P y l ≤ w l := by
    intro l h1 h2
    have h1' : 0 < l.val := Fin.lt_def.1 h1
    have h2' : l.val ≤ j - 1 := Fin.le_def.1 h2
    rw [← RecoverBPampBoxes.varthetaIdx_eq_relTilt]
    exact abs_le.1 (hvth l h1' h2')
  obtain ⟨hlo, hhi⟩ := OldStrainState.thetaIdx_window P y _ _ hki hwin
  have hneg : (∑ l : Fin (j + 1),
      if (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) < l ∧ l ≤ prevIdx j then -w l else 0) =
      -∑ l : Fin (j + 1),
        if (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) < l ∧ l ≤ prevIdx j then w l else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp
  rw [hneg] at hlo
  have hθ : OldStrainState.thetaIdx P y ⟨0, Nat.succ_pos j⟩ (prevIdx j) =
      tiltIdx P y (prevIdx j) - tiltIdx P y ⟨0, Nat.succ_pos j⟩ := rfl
  rw [hθ] at hlo hhi
  obtain ⟨hp1, hp2⟩ := abs_le.1 hprev
  rw [abs_le]
  constructor <;> linarith

/-- The sum over the layers strictly between the first and up to the one under the newest is a sum
over `[1, j)`. -/
theorem sum_fin_window_eq_sum_Ico {j : ℕ} (g : ℕ → ℝ) :
    (∑ l : Fin (j + 1),
        if (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) < l ∧ l ≤ prevIdx j then g l.val else 0) =
      ∑ i ∈ Finset.Ico 1 j, g i := by
  have h1 : (∑ l : Fin (j + 1),
      if (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) < l ∧ l ≤ prevIdx j then g l.val else 0) =
      ∑ l : Fin (j + 1), if l.val < j then (if 0 < l.val then g l.val else 0) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have e1 : ((⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) < l) ↔ 0 < l.val := Fin.lt_def
    have e2 : (l ≤ prevIdx j) ↔ l.val ≤ j - 1 := Fin.le_def
    by_cases ha : 0 < l.val
    · by_cases hb : l.val < j
      · rw [ite_eq_left (⟨e1.2 ha, e2.2 (by omega)⟩), ite_eq_left hb, ite_eq_left ha]
      · rw [ite_eq_right (fun h ↦ hb (by have := e2.1 h.2; omega)), ite_eq_right hb]
    · rw [ite_eq_right (fun h ↦ ha (e1.1 h.1)), ite_eq_right ha]
      split_ifs <;> rfl
  rw [h1,
    ReadoutDict.sum_fin_ite_lt_eq_sum_range (Nat.le_succ j) (fun i ↦ if 0 < i then g i else 0),
    Finset.range_eq_Ico]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Finset.Ico_self, Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty]
  rw [Finset.sum_eq_sum_Ico_succ_bot hj, ite_eq_right (lt_irrefl 0), zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (by have := (Finset.mem_Ico.1 hi).1; omega)

/-- A value in `[lo s, hi s]` with `s ≥ 0` has absolute value at most `max (-lo) hi · s`. -/
private theorem abs_le_max_mul_of_box {v lo hi s : ℝ} (hs : 0 ≤ s) (h : lo * s ≤ v ∧ v ≤ hi * s) :
    |v| ≤ max (-lo) hi * s := by
  rw [abs_le]
  constructor
  · have : -lo * s ≤ max (-lo) hi * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs
    linarith [h.1]
  · exact h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)

/-- In the assumed steer boxes, `|s* - psi| ≤ psiTolA s*`. -/
private theorem psi_dev_steer {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)}
    (hIn : (steerBoxes c pd j).InAssumed y) : |sStarAt pd - y.psi| ≤ c.psiTolA * sStarAt pd := by
  have h := bound_of_inAssumed_steer hIn (spec_psiS_mem c pd j)
  change (1 - c.psiTolA) * sStarAt pd ≤ y.psi ∧ y.psi ≤ (1 + c.psiTolA) * sStarAt pd at h
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- In the assumed blend boxes, `|s* - psi| ≤ psiTolA s*`. -/
private theorem psi_dev_blend {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)}
    (hIn : (blendBoxes c pd j).InAssumed y) : |sStarAt pd - y.psi| ≤ c.psiTolA * sStarAt pd := by
  have h := bound_of_inAssumed_blend hIn (spec_psiB_mem c pd j)
  change (1 - c.psiTolA) * sStarAt pd ≤ y.psi ∧ y.psi ≤ (1 + c.psiTolA) * sStarAt pd at h
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- The first tilt is at most `A` plus the old-layer window sum once the previous tilt is at most
`A` and each old vartheta lies in its box `[lo * s, hi * s]`. -/
theorem tilt_first_window_of_boxes {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    {A lo hi : ℝ} (hs : ∀ i : ℕ, i ≤ j → 0 ≤ tiltScaleAt pd i)
    (hprev : |tiltIdx (setupAt pd j).P y (prevIdx j)| ≤ A)
    (hbox : ∀ i : Fin j, 0 < i.val →
      lo * tiltScaleAt pd i.val ≤ varthetaIdx (setupAt pd j).P y i.castSucc ∧
        varthetaIdx (setupAt pd j).P y i.castSucc ≤ hi * tiltScaleAt pd i.val) :
    |tiltIdx (setupAt pd j).P y ⟨0, Nat.succ_pos j⟩| ≤
      A + ∑ i ∈ Finset.Ico 1 j, max (-lo) hi * tiltScaleAt pd i := by
  have hvth : ∀ l : Fin (j + 1), 0 < l.val → l.val ≤ j - 1 →
      |varthetaIdx (setupAt pd j).P y l| ≤ max (-lo) hi * tiltScaleAt pd l.val := by
    intro l h1 h2
    have h := hbox ⟨l.val, by omega⟩ h1
    rw [show (⟨l.val, _⟩ : Fin j).castSucc = l from Fin.ext rfl] at h
    exact abs_le_max_mul_of_box (hs l.val (by omega)) h
  have h := abs_tilt_first_le (setupAt pd j).P y hprev hvth
  rwa [sum_fin_window_eq_sum_Ico (fun i ↦ max (-lo) hi * tiltScaleAt pd i)] at h

/-- In the assumed steer boxes, the tilt of the first layer is at most `phiPrevA varpi` plus the
older relative tilt bounds. -/
theorem tilt_first_window_steer {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hIn : (steerBoxes c pd j).InAssumed y)
    (hs : ∀ i : ℕ, i ≤ j → 0 ≤ tiltScaleAt pd i) :
    |tiltIdx (setupAt pd j).P y ⟨0, Nat.succ_pos j⟩| ≤
      c.phiPrevA * varpiAt pd j +
        ∑ i ∈ Finset.Ico 1 j,
          max (-c.carried.vthOldLoA) c.carried.vthOldHiA * tiltScaleAt pd i := by
  refine tilt_first_window_of_boxes hs ?_ (fun i _ ↦ ?_)
  · exact abs_le.2 (bound_of_inAssumed_steer hIn (spec_phiPrevS_mem c pd j))
  · exact bound_of_inAssumed_steer hIn (spec_varthetaAll_mem_steer c pd j i)

/-- In the assumed blend boxes, the tilt of the first layer is at most `phiPrevA tiltScale` plus the
older relative tilt bounds. -/
theorem tilt_first_window_blend {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hIn : (blendBoxes c pd j).InAssumed y)
    (hs : ∀ i : ℕ, i ≤ j → 0 ≤ tiltScaleAt pd i) :
    |tiltIdx (setupAt pd j).P y ⟨0, Nat.succ_pos j⟩| ≤
      c.phiPrevA * tiltScaleAt pd j +
        ∑ i ∈ Finset.Ico 1 j,
          max (-c.carried.vthOldLoA) c.carried.vthOldHiA * tiltScaleAt pd i := by
  refine tilt_first_window_of_boxes hs ?_ (fun i _ ↦ ?_)
  · exact abs_le.2 (bound_of_inAssumed_blend hIn (spec_phiPrevB_mem c pd j))
  · exact bound_of_inAssumed_blend hIn (spec_varthetaAll_mem_blend c pd j i)

/-- The planting angle `sStarAt` of the protocol instance is the design tilt `s*`. -/
theorem sStarAt_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    sStarAt (Protocol.protocolData W.CS P N1 k) = P.sStar := by rfl

/-- Under `HypH` at the next stage, the first layer at the planting of stage `n + 1` has unit
length, points upward and has tilt plus `psi` equal to `s*`. -/
theorem first_layer_planting {C : StageAnalysis.HypConsts} {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hidx : Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1) :
    ‖zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
        ⟨0, Nat.succ_pos _⟩‖ = 1 ∧
      C.zeta2Floor ≤ zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 ⟨0, Nat.succ_pos _⟩ 1 ∧
      Real.arcsin (ehat (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
          (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
          ⟨0, Nat.succ_pos _⟩ 0) +
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi = P.sStar := by
  have htIn : (Protocol.readout W P N1 k).tIn (n + 2) =
      Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) :=
    Bridge.readout_tIn_succ W P N1 k (n + 1)
  obtain ⟨htin, -, -, -, -, htraj, hP⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) (n + 1)
  have hx0 : (Readout.stageOut (Protocol.protocolData W.CS P N1 k) (n + 1)).traj
      (Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) =
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0 := by
    rw [htraj, htin, Protocol.traj_tin]
  have hwin : (Protocol.readout W P N1 k).tIn (n + 2) ∈
      Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tIn (n + 2)) :=
    ⟨InitGeneric.tIn_one_le hH (n + 2) (by omega) le_rfl, le_rfl⟩
  have hzeta : (Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tIn (n + 2)) =
      zeta (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
        ⟨0, Nat.succ_pos _⟩ := by
    have h := Bridge.readout_zeta_eq W P N1 k hidx (⟨0, by omega⟩ : Fin (n + 2))
    rw [htIn, h, hx0, hP]
  have hphi : (Protocol.readout W P N1 k).phi 1 ((Protocol.readout W P N1 k).tIn (n + 2)) =
      Real.arcsin (ehat (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0
        ⟨0, Nat.succ_pos _⟩ 0) := by
    have h := Bridge.readout_phi_eq W P N1 k hidx (⟨0, by omega⟩ : Fin (n + 2))
    rw [htIn, h, hx0, hP]
  have hpsi : (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tIn (n + 2)) =
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).x0.psi := by
    have hle : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
        Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) := by
      rw [Bridge.protocolData_tin, ← htIn, ← hH.tIn_one]
      exact hwin.1
    rw [htIn, Bridge.readout_psi_eq W P N1 k hle hidx, hx0]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hzeta]; exact hH.rigid_base _ hwin
  · rw [← hzeta]; exact hH.zeta2_floor 1 le_rfl (by omega)
  · rw [← hphi, ← hpsi, ← Bridge.vartheta_one]; exact hH.vartheta_one _ hwin

/-- Recovery of the angle box during the steer: from the first layer at the planting and the tilt
budget `phiPrevA varpi + Σ ≤ psiTolR s*`, every steer run in the assumed boxes keeps `psi` in its
recovered band. -/
theorem psi_recoverS_of (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (cS : SteerBoxConsts) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := setupAt pd j
    ‖zeta Sset.P Sset.x0 ⟨0, Nat.succ_pos j⟩‖ = 1 → 0 < zeta Sset.P Sset.x0 ⟨0, Nat.succ_pos j⟩ 1 →
    Real.arcsin (ehat Sset.P Sset.x0 ⟨0, Nat.succ_pos j⟩ 0) + Sset.x0.psi = sStarAt pd →
    (∀ i : ℕ, i ≤ j → 0 ≤ tiltScaleAt pd i) →
    cS.psiTolA * sStarAt pd ≤ Real.pi / 2 →
    cS.phiPrevA * varpiAt pd j +
        (∑ i ∈ Finset.Ico 1 j,
          max (-cS.carried.vthOldLoA) cS.carried.vthOldHiA * tiltScaleAt pd i) ≤
      cS.psiTolR * sStarAt pd →
    0 < Sset.inp.Gam → Sset.tin ≤ Sset.thor →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
      (Sset.preSteer pd.pr pd.th) →
    ∀ l c : ℝ, ∀ x : ℝ → StageState (j + 1),
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
      x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (steerBoxes cS pd j).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c,
        (1 - cS.psiTolR) * sStarAt pd ≤ (x t).psi ∧ (x t).psi ≤ (1 + cS.psiTolR) * sStarAt pd := by
  intro pd Sset hnorm h2 hϑ hs htol hbud hΓ htin hpre l c x hx h0 hA t ht
  have hth : pd.th.Nonneg := Protocol.thresholdsOfRecord_nonneg
  have hbl : Sset.inp.blendLen = 1 := ReadoutDict.inputs_blendLen W P N1 k j
  have ht1 : Sset.tin ≤ Sset.t1 pd.pr pd.th := by
    have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htin
    have h1 : Sset.t1 pd.pr pd.th = Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam := rfl
    rw [h1, hbl]
    have : 0 ≤ 1 / Sset.inp.Gam := by positivity
    linarith [hta.1]
  have hR0 : FirstRigid Sset.P (sStarAt pd) 1 Sset.x0 := by
    have h := firstRigid_of_chart Sset.P Sset.x0 h2 hϑ
    rwa [hnorm] at h
  have hpre' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta Sset.P
      (StageField.control pd.pr Sset.P Sset.clock (Sset.frozenWith pd.pr pd.th 0 0 0)))
      (Sset.U pd.th)
      Sset.tin (Sset.t1 pd.pr pd.th) (Sset.preSteer pd.pr pd.th) := hpre
  have hstart : Sset.preSteer pd.pr pd.th Sset.tin = Sset.x0 := ODE.flow_self
  have hdet0 : Mat2.det ((Sset.preSteer pd.pr pd.th Sset.tin).M ⟨0, Nat.succ_pos j⟩) ≠ 0 :=
    (hth.det.trans_lt ((hpre.mem _ ⟨le_rfl, ht1⟩) ⟨0, Nat.succ_pos j⟩).1).ne'
  have hR1 := firstRigid_transport hpre' hdet0 (by rw [hstart]; exact hR0) _ ⟨ht1, le_rfl⟩
  rw [← h0] at hR1
  have hx' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta Sset.P
      (StageField.control pd.pr Sset.P Sset.clock (Sset.frozenAt pd.pr pd.th l))) (Sset.U pd.th)
      (Sset.t1 pd.pr pd.th) c x := hx
  have hdet1 : Mat2.det ((x (Sset.t1 pd.pr pd.th)).M ⟨0, Nat.succ_pos j⟩) ≠ 0 :=
    (hth.det.trans_lt ((hx.mem _ ⟨le_rfl, ht.1.trans ht.2⟩) ⟨0, Nat.succ_pos j⟩).1).ne'
  have hRt := firstRigid_transport hx' hdet1 hR1 t ht
  have hdev := (psi_dev_steer (hA t ht)).trans htol
  have heq := (tilt_first_eq_of_firstRigid Sset.P (x t) one_pos hRt hdev).1
  have hwin := (tilt_first_window_steer (hA t ht) hs).trans hbud
  rw [heq] at hwin
  obtain ⟨hw1, hw2⟩ := abs_le.1 hwin
  constructor <;> nlinarith [hw1, hw2]

/-- Recovery of the angle box during the blend, with the tilt budget
`phiPrevA tiltScale + Σ ≤ psiTolR s*`. -/
theorem psi_recoverB_of (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (cB : BlendBoxConsts) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := setupAt pd j
    ‖zeta Sset.P Sset.x0 ⟨0, Nat.succ_pos j⟩‖ = 1 → 0 < zeta Sset.P Sset.x0 ⟨0, Nat.succ_pos j⟩ 1 →
    Real.arcsin (ehat Sset.P Sset.x0 ⟨0, Nat.succ_pos j⟩ 0) + Sset.x0.psi = sStarAt pd →
    (∀ i : ℕ, i ≤ j → 0 ≤ tiltScaleAt pd i) →
    cB.psiTolA * sStarAt pd ≤ Real.pi / 2 →
    cB.phiPrevA * tiltScaleAt pd j +
        (∑ i ∈ Finset.Ico 1 j,
          max (-cB.carried.vthOldLoA) cB.carried.vthOldHiA * tiltScaleAt pd i) ≤
      cB.psiTolR * sStarAt pd →
    Sset.tin ≤ Sset.thor →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    ∀ c : ℝ, ∀ x : ℝ → StageState (j + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd j).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        (1 - cB.psiTolR) * sStarAt pd ≤ (x t).psi ∧ (x t).psi ≤ (1 + cB.psiTolR) * sStarAt pd := by
  intro pd Sset hnorm h2 hϑ hs htol hbud htin hG c x hx h0 hA t ht
  have hth : pd.th.Nonneg := Protocol.thresholdsOfRecord_nonneg
  have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htin
  have hR0 : FirstRigid Sset.P (sStarAt pd) 1 Sset.x0 := by
    have h := firstRigid_of_chart Sset.P Sset.x0 h2 hϑ
    rwa [hnorm] at h
  have hG' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta Sset.P
      (StageField.growthControl pd.pr Sset.P)) (Sset.U pd.th) Sset.tin (Sset.ta pd.pr pd.th)
      (Sset.virtualGrowth pd.pr pd.th) := hG.mono le_rfl hta.2
  have hstart : Sset.virtualGrowth pd.pr pd.th Sset.tin = Sset.x0 := ODE.flow_self
  have hdet0 : Mat2.det ((Sset.virtualGrowth pd.pr pd.th Sset.tin).M ⟨0, Nat.succ_pos j⟩) ≠ 0 :=
    (hth.det.trans_lt ((hG.mem _ ⟨le_rfl, htin⟩) ⟨0, Nat.succ_pos j⟩).1).ne'
  have hR1 := firstRigid_transport hG' hdet0 (by rw [hstart]; exact hR0) _ ⟨hta.1, le_rfl⟩
  rw [← h0] at hR1
  have hx' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta Sset.P
      (StageField.control pd.pr Sset.P Sset.clock (Sset.frozenWith pd.pr pd.th 0 0 0)))
      (Sset.U pd.th)
      (Sset.ta pd.pr pd.th) c x := hx
  have hdet1 : Mat2.det ((x (Sset.ta pd.pr pd.th)).M ⟨0, Nat.succ_pos j⟩) ≠ 0 :=
    (hth.det.trans_lt ((hx.mem _ ⟨le_rfl, ht.1.trans ht.2⟩) ⟨0, Nat.succ_pos j⟩).1).ne'
  have hRt := firstRigid_transport hx' hdet1 hR1 t ht
  have hdev := (psi_dev_blend (hA t ht)).trans htol
  have heq := (tilt_first_eq_of_firstRigid Sset.P (x t) one_pos hRt hdev).1
  have hwin := (tilt_first_window_blend (hA t ht) hs).trans hbud
  rw [heq] at hwin
  obtain ⟨hw1, hw2⟩ := abs_le.1 hwin
  constructor <;> nlinarith [hw1, hw2]

end RecoverPsi
end StageAux
end Skeleton
end AffineCore
