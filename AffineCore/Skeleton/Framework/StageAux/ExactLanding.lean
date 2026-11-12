/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue

import AffineCore.Skeleton.Framework.StageAux.SteerAlong
public import AffineCore.Skeleton.Framework.StageAux.SelectedSteer
import CAS.CEGA

/-!
# Exact landing for every kick

For every kick `l ∈ [0, lamMax]`, the family trajectory of a stage keeps the horizontal component of
its top covector equal to the steer prescription `Zsteer` on the steer window
(`familyReadout_zeta1_eq_Zsteer`), and `Zsteer` vanishes at `tb` (`Zsteer_tb_eq_zero`). So the new
layer ends with `ζ 0 = 0` and zero tilt at `tb` for every kick (`familyReadout_zeta1_tb_eq_zero`,
`familyReadout_phi_tb_eq_zero`). Only its vorticity depends on the kick, which is what the landing
root selects.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ExactLanding

/-- For an admissible design, the steer prescription `Zsteer` of stage `n` vanishes at `tb` for
every kick. -/
private theorem Zsteer_tb_eq_zero (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)
    (hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam) (l : ℝ) :
    StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) = 0 :=
  ReadoutDict.Zsteer_at_tb W P N1 k n hP.eta_one hP.eta2_support hΓ hΛ l

/-- For an admissible design, on the steer window the horizontal component of the top covector of
the family readout at kick `l` equals `Zsteer`. -/
private theorem familyReadout_zeta1_eq_Zsteer (W : LemmaSWindows) {P : DesignParams}
    (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)
    (hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam)
    {l : ℝ}
    (hl : l ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)),
      ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (n + 1) t) 0 =
        StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).clock
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).frozenAt
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t := by
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd n
  have hpr : Regularity.ProfileFacts pd.pr := ReadoutAlong.profileFacts_protocolData hP N1 k
  have h1b : Sset.t1 pd.pr pd.th ≤ Sset.tb pd.pr pd.th := by
    have h := ReadoutDict.tb_sub_t1 W P N1 k n
    have : 0 ≤ (1 + 1 / (Protocol.Readout.inputs pd n).Lam) / (Protocol.Readout.inputs pd n).Gam :=
      div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hΛ.le)) hΓ.le
    rw [← h] at this
    linarith
  have hth : Sset.tin ≤ Sset.thor := by obtain ⟨t, ht, -⟩ := hnd.2.1; exact ht.1.trans ht.2
  have hta : Sset.tin ≤ Sset.ta pd.pr pd.th := (ODE.hitTime_mem hth).1
  have ht1 : Sset.tin ≤ Sset.t1 pd.pr pd.th := hta.trans (le_add_of_nonneg_right H.blend_nonneg)
  have hx : ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th)
      (Sset.tb pd.pr pd.th) (Sset.family pd.pr pd.th l) :=
    (RunGlue.solvesOn_family H hnd hl).mono ht1 le_rfl
  have h0 : Sset.family pd.pr pd.th l (Sset.t1 pd.pr pd.th) =
      Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) :=
    RunGlue.family_eqOn_preSteer H hnd h1b hl ⟨ht1, le_rfl⟩
  have hω : ∀ t ∈ Ioo (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
      StageField.omega1 pd.pr Sset.clock (Sset.frozenAt pd.pr pd.th l) t = 0 := fun t ht ↦
    SelectedSteer.omega1_eq_zero W hP N1 k n l hΓ ht.1.le
  have key := SteerAlong.zeta1_eq_Zsteer hpr H.Gam_nonneg H.Lam_nonneg H.thresholds.z2 hx h0 hω
  intro t ht
  have htS : t ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th) := by
    rw [ReadoutDict.readout_tOne_succ_eq, ReadoutDict.readout_tB_succ_eq] at ht; exact ht
  have hw : Protocol.Readout.tIn pd n ≤ t ∧ t ≤ Protocol.Readout.tB pd n := ⟨ht1.trans htS.1, htS.2⟩
  have hζ := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last n)
  rw [Fin.val_last] at hζ
  rw [hζ]
  exact key t htS

/-- `familyReadout_zeta1_eq_Zsteer` for a family trajectory given to solve the field on the stage
window. -/
theorem familyReadout_zeta1_eq_Zsteer_of_solves (W : LemmaSWindows) {P : DesignParams}
    (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam) (l : ℝ)
    (hx : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (h0 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    (ht1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)),
      ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (n + 1) t) 0 =
        StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).clock
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).frozenAt
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t := by
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd n
  have hpr : Regularity.ProfileFacts pd.pr := ReadoutAlong.profileFacts_protocolData hP N1 k
  have hω : ∀ t ∈ Ioo (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
      StageField.omega1 pd.pr Sset.clock (Sset.frozenAt pd.pr pd.th l) t = 0 := fun t ht ↦
    SelectedSteer.omega1_eq_zero W hP N1 k n l hΓ ht.1.le
  have key := SteerAlong.zeta1_eq_Zsteer hpr H.Gam_nonneg H.Lam_nonneg H.thresholds.z2 hx h0 hω
  intro t ht
  have htS : t ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th) := by
    rw [ReadoutDict.readout_tOne_succ_eq, ReadoutDict.readout_tB_succ_eq] at ht; exact ht
  have hw : Protocol.Readout.tIn pd n ≤ t ∧ t ≤ Protocol.Readout.tB pd n := ⟨ht1.trans htS.1, htS.2⟩
  have hζ := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last n)
  rw [Fin.val_last] at hζ
  rw [hζ]
  exact key t htS

/-- For every kick in `[0, lamMax]`, the top covector of the family readout has `ζ 0 = 0` at
`tB`. -/
theorem familyReadout_zeta1_tb_eq_zero (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)
    (hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam)
    {l : ℝ}
    (hl : l ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax) :
    ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (n + 1)
      ((Protocol.readout W P N1 k).tB (n + 1))) 0 = 0 := by
  have h1b : (Protocol.readout W P N1 k).tOne (n + 1) ≤ (Protocol.readout W P N1 k).tB (n + 1) := by
    have h := ReadoutDict.tb_sub_t1 W P N1 k n
    have : 0 ≤ (1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam) /
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam :=
      div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hΛ.le)) hΓ.le
    rw [← h, ← ReadoutDict.readout_tOne_succ_eq, ← ReadoutDict.readout_tB_succ_eq] at this
    linarith
  rw [familyReadout_zeta1_eq_Zsteer W hP N1 k n H hnd hΓ hΛ hl _ ⟨h1b, le_rfl⟩,
    ReadoutDict.readout_tB_succ_eq]
  exact Zsteer_tb_eq_zero W hP N1 k n hΓ hΛ l

/-- For every kick in `[0, lamMax]`, the top layer of the family readout has zero tilt at `tB`. -/
theorem familyReadout_phi_tb_eq_zero (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)
    (hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam)
    {l : ℝ}
    (hl : l ∈ Icc 0
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax) :
    (Protocol.familyReadout W P N1 k (n + 1) l).phi (n + 1)
      ((Protocol.readout W P N1 k).tB (n + 1)) = 0 := by
  have hz := familyReadout_zeta1_tb_eq_zero W hP N1 k n H hnd hΓ hΛ hl
  have hth : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).thor := by cas
  have hta : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    (ODE.hitTime_mem hth).1
  have h1b : (Protocol.readout W P N1 k).tOne (n + 1) ≤ (Protocol.readout W P N1 k).tB (n + 1) := by
    have h := ReadoutDict.tb_sub_t1 W P N1 k n
    have : 0 ≤ (1 + 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam) /
        (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam :=
      div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hΛ.le)) hΓ.le
    rw [← h, ← ReadoutDict.readout_tOne_succ_eq, ← ReadoutDict.readout_tB_succ_eq] at this
    linarith
  have hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤
      (Protocol.readout W P N1 k).tB (n + 1) ∧
      (Protocol.readout W P N1 k).tB (n + 1) ≤
        Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by
    refine ⟨?_, le_rfl⟩
    have ht1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ≤
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
      hta.trans (le_add_of_nonneg_right H.blend_nonneg)
    rw [← ReadoutDict.readout_tOne_succ_eq W P N1 k n] at ht1
    exact ht1.trans h1b
  have hφ := Bridge.familyReadout_phi_eq W P N1 k l hw (Fin.last n)
  have hζ := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last n)
  rw [Fin.val_last] at hφ hζ
  rw [hφ]
  unfold Readings.ehat
  rw [← hζ, ReadoutDict.unitVec_apply, hz, zero_div, Real.arcsin_zero]

end ExactLanding
end StageAux
end Skeleton
end AffineCore
