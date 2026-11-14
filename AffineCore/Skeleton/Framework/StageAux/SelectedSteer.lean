/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts

public import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue

/-!
# The family readout during the steer and the growth

Identities for the family readouts of a later stage. After the first clock unit of the blend the
blend weight is zero, the readout amplitude of the newest layer is the growth amplitude of the stage
and hits the target at `tA` from below (`Pamp_hits`), and the stirring rate of the family readout is
the control: the feedback minus `ZdotAt / ζ_1` during the steer (`family_steer_control`) and the
feedback of the layer below during growth (`family_growth_control`).
-/

public section

namespace AffineCore

open Set Skeleton.StageAux

namespace Skeleton.StageAux.SelectedSteer

/-- For an admissible design, one clock unit after the hit the blend weight of stage `n` is zero,
for every kick `l`. -/
theorem omega1_eq_zero (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (l : ℝ)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam) {t : ℝ}
    (ht : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤ t) :
    StageField.omega1 (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t =
      0 := by
  unfold StageField.omega1
  change 1 - P.eta ((Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam *
      (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) = 0
  have h1 : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by rfl
  have hge : 1 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam *
      (t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rw [h1] at ht
    have : 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam ≤
        t - (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
      linarith
    calc (1 : ℝ) = (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam *
          (1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam) := by grind
      _ ≤ _ := mul_le_mul_of_nonneg_left this hΓ.le
  rw [hP.eta_one _ hge, sub_self]

/-- With regular inputs and no default branch, during growth the readout amplitude of layer `n + 1`
is the growth amplitude of stage `n`. -/
private theorem Pamp_eq_growthAmp (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (h1b : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hmax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
    {t : ℝ} (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
      ((Protocol.readout W P N1 k).tA (n + 1)))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n) :
    (Protocol.readout W P N1 k).Pamp (n + 1) t =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).growthAmp
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t := by
  have hΘ := Bridge.readout_Theta_eq W P N1 k hidx (Fin.last n)
  rw [Fin.val_last] at hΘ
  unfold SkeletonReadout.Pamp Protocol.StageSetup.growthAmp Readings.Pamp
  rw [hΘ]
  have ht' : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tA_succ] at ht; exact ht
  have htraj := RunGlue.family_eqOn_virtualGrowth H hnd h1b
    (RunGlue.selected_lam_mem (pr := (Protocol.protocolData W.CS P N1 k).pr)
      (th := (Protocol.protocolData W.CS P N1 k).th) _ hmax) ht'
  change -((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).Theta
      (Fin.last n) = _
  unfold Protocol.StageSetup.traj
  rw [htraj]

/-- With regular inputs and no default branch, the readout amplitude of layer `n + 1` equals the
target at `tA` and is below it on `[tIn, tA)`. -/
theorem Pamp_hits (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (h1b : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hmax : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
    (hlow : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).growthAmp
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.target)
    (hidx : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
        ((Protocol.readout W P N1 k).tA (n + 1)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n) :
    (Protocol.readout W P N1 k).Pamp (n + 1) ((Protocol.readout W P N1 k).tA (n + 1)) =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.target ∧
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tA (n + 1)),
        (Protocol.readout W P N1 k).Pamp (n + 1) t <
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.target := by
  obtain ⟨hta, heq, hbefore⟩ := RunGlue.growthAmp_hits H hnd hlow
  have eA : (Protocol.readout W P N1 k).tA (n + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).ta
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Bridge.readout_tA_succ W P N1 k n
  have eI : (Protocol.readout W P N1 k).tIn (n + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin :=
    Bridge.readout_tIn_succ W P N1 k n
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [Pamp_eq_growthAmp W P N1 k n H hnd h1b hmax ⟨by rw [eI, eA]; exact hta.1.le, le_rfl⟩
      (hidx _ ⟨by rw [eI, eA]; exact hta.1.le, le_rfl⟩), eA, heq]
  · rw [Pamp_eq_growthAmp W P N1 k n H hnd h1b hmax ⟨ht.1, ht.2.le⟩ (hidx _ ⟨ht.1, ht.2.le⟩)]
    exact hbefore t ⟨eI ▸ ht.1, eA ▸ ht.2⟩

/-- On the window, with upward covectors, the feedback of the family readout is the stage feedback
of the run with kick `l`. -/
theorem familyReadout_feedback_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)
    (j : Fin (n + 1))
    (hsign : ∀ i : Fin (n + 1), i < j →
      0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (i.val + 1) t 1) :
    (Protocol.familyReadout W P N1 k (n + 1) l).feedback P N1 k (j.val + 1) t =
      Readings.feedback P.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        (j.val + 1) := by
  have key : (Protocol.familyReadout W P N1 k (n + 1) l).feedback P N1 k (j.val + 1) t =
      Readings.feedbackIdx P.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j := by
    unfold SkeletonReadout.feedback Readings.feedbackIdx
    rw [Bridge.familyReadout_zeta_eq W P N1 k l hw j]
    refine congrArg₂ (fun a b : ℝ ↦ -a / b) ?_ rfl
    rw [← Skeleton.ReadoutDict.sum_fin_ite_succ_lt_eq_sum_Ico (show j.val + 1 ≤ n + 1 + 1 by omega)]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases hc : i < j
    · have hc' : i.val + 1 < j.val + 1 := by rw [Fin.lt_def] at hc; omega
      rw [ite_eq_left hc', ite_eq_left hc, ReadoutAlong.familyReadout_ramp_eq W P N1 k l i t,
        Bridge.familyReadout_Omega_eq W P N1 k l hw i,
        ReadoutAlong.familyReadout_ehat_eq W P N1 k l hw i (hsign i hc)]
      rfl
    · have hc' : ¬ (i.val + 1 < j.val + 1) := by rw [Fin.lt_def] at hc; omega
      rw [ite_eq_right hc', ite_eq_right hc]
  rw [key]
  unfold Readings.feedback
  rw [dite_eq_left ⟨Nat.succ_pos _, by omega⟩]
  congr 1

/-- On the steer window, the readout rate `ZdotAt` of the family readout is the steer rate `Zdot` of
stage `n` at kick `lam`. -/
private theorem familyReadout_ZdotAt_eq (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)
    (h1b : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    {l : ℝ}
    (hl : l ∈ Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
    (lam t : ℝ) :
    (Protocol.familyReadout W P N1 k (n + 1) l).ZdotAt P N1 k (n + 1) lam t =
      StageField.Zdot (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam) t := by
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd n with hS
  have hpr : Regularity.ProfileFacts pd.pr := ReadoutAlong.profileFacts_protocolData hP N1 k
  have hth : Sset.tin ≤ Sset.thor := by obtain ⟨s, hs, -⟩ := hnd.2.1; exact hs.1.trans hs.2
  have ht1 : Sset.tin ≤ Sset.t1 pd.pr pd.th :=
    (ODE.hitTime_mem hth).1.trans (le_add_of_nonneg_right H.blend_nonneg)
  have hw1 : Protocol.Readout.tIn pd n ≤ (Protocol.readout W P N1 k).tOne (n + 1) ∧
      (Protocol.readout W P N1 k).tOne (n + 1) ≤ Protocol.Readout.tB pd n := by
    rw [Skeleton.ReadoutDict.readout_tOne_succ_eq]; exact ⟨ht1, h1b⟩
  have hζ1 : (Protocol.familyReadout W P N1 k (n + 1) l).zeta (n + 1)
      ((Protocol.familyReadout W P N1 k (n + 1) l).tOne (n + 1)) =
      Readings.zeta Sset.P (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)) (Fin.last n) := by
    have e1 : (Protocol.familyReadout W P N1 k (n + 1) l).tOne (n + 1) =
        (Protocol.readout W P N1 k).tOne (n + 1) := rfl
    have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw1 (Fin.last n)
    rw [Fin.val_last] at hz
    rw [e1, hz, Skeleton.ReadoutDict.readout_tOne_succ_eq,
      ← RunGlue.family_eqOn_preSteer H hnd h1b hl ⟨ht1, le_rfl⟩]
    rfl
  have hz1 : ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (n + 1)
      ((Protocol.familyReadout W P N1 k (n + 1) l).tOne (n + 1))) 0 = Sset.z1 pd.pr pd.th := by
    rw [hζ1]; rfl
  have hchi1 : ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta (n + 1)
      ((Protocol.familyReadout W P N1 k (n + 1) l).tOne (n + 1))‖ = Sset.chi1 pd.pr pd.th := by
    rw [hζ1]; rfl
  rw [Regularity.Zdot_eq hpr]
  unfold SkeletonReadout.ZdotAt
  rw [hz1, hchi1, ReadoutAlong.familyReadout_Gam, Skeleton.ReadoutDict.readout_Gam_succ W P N1 k n,
    Skeleton.ReadoutDict.readout_Lam_succ W P N1 k n,
    show (Protocol.familyReadout W P N1 k (n + 1) l).tOne (n + 1) =
      (Protocol.readout W P N1 k).tOne (n + 1) from rfl,
    Skeleton.ReadoutDict.readout_tOne_succ_eq W P N1 k n, Skeleton.ReadoutDict.steer_dip_arg hΓ.ne']
  have he : pd.pr.eta = P.eta := rfl
  have he' : pd.pr.eta2 = P.eta2 := rfl
  simp only [Protocol.StageSetup.frozenAt, Protocol.StageSetup.frozenWith,
    Protocol.StageSetup.clock, Protocol.Readout.inputs, he, he', hS]
  ring

/-- During the steer, the stirring rate of the family readout is the feedback of the newest layer
minus `ZdotAt / ζ_1`. -/
theorem family_steer_control (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (hnd : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).NoDefault
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam)
    (h1b : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    {l : ℝ}
    (hl : l ∈ Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.lamMax)
    (hchart : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 1))
        ((Protocol.readout W P N1 k).tB (n + 1)), ∀ i : Fin (n + 1), i < Fin.last n →
      0 < ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (i.val + 1) t) 1) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) l).psidot t =
        (Protocol.familyReadout W P N1 k (n + 1) l).feedback P N1 k (n + 1) t -
          (Protocol.familyReadout W P N1 k (n + 1) l).ZdotAt P N1 k (n + 1) l t /
            ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (n + 1) t) 1 := by
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd n
  intro t ht
  have hth : Sset.tin ≤ Sset.thor := by obtain ⟨s, hs, -⟩ := hnd.2.1; exact hs.1.trans hs.2
  have ht1 : Sset.tin ≤ Sset.t1 pd.pr pd.th :=
    (ODE.hitTime_mem hth).1.trans (le_add_of_nonneg_right H.blend_nonneg)
  have ht' : Sset.t1 pd.pr pd.th ≤ t := by
    rw [← Skeleton.ReadoutDict.readout_tOne_succ_eq]; exact ht.1
  have hw : Protocol.Readout.tIn pd n ≤ t ∧ t ≤ Protocol.Readout.tB pd n := ⟨ht1.trans ht', ht.2⟩
  have hf := familyReadout_feedback_eq W P N1 k l hw (Fin.last n) (hchart t ht)
  have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last n)
  rw [Fin.val_last] at hf hz
  rw [Bridge.familyReadout_psidot_eq W P N1 k l hw, hf, hz,
    familyReadout_ZdotAt_eq W hP N1 k n H hnd hΓ h1b hl l t]
  change StageField.control pd.pr Sset.P Sset.clock (Sset.frozenAt pd.pr pd.th l) t
      (Sset.family pd.pr pd.th l t) = _
  unfold StageField.control
  rw [omega1_eq_zero W hP N1 k n l hΓ ht', zero_mul, add_zero]
  unfold StageField.topZeta2
  rw [dite_eq_left (Nat.succ_pos n)]
  rfl

/-- During growth, the stirring rate of the family readout is the feedback of the layer below the
newest. -/
theorem family_growth_control (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n))
    (h1b : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (l : ℝ) {j : Fin (n + 1)} (hj : j.val + 1 = n)
    (hchart : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
        ((Protocol.readout W P N1 k).tA (n + 1)), ∀ i : Fin (n + 1), i < j →
      0 < ((Protocol.familyReadout W P N1 k (n + 1) l).zeta (i.val + 1) t) 1) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tA (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) l).psidot t =
        (Protocol.familyReadout W P N1 k (n + 1) l).feedback P N1 k n t := by
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd n
  intro t ht
  have hpr : Regularity.ProfileFacts pd.pr := ReadoutAlong.profileFacts_protocolData hP N1 k
  have hta : t ≤ Sset.ta pd.pr pd.th := by
    have h := ht.2; rw [Bridge.readout_tA_succ] at h; exact h
  have hF : (Sset.frozenAt pd.pr pd.th l).ta ≤ (Sset.frozenAt pd.pr pd.th l).t1 :=
    le_add_of_nonneg_right H.blend_nonneg
  have hw : Protocol.Readout.tIn pd n ≤ t ∧ t ≤ Protocol.Readout.tB pd n := by
    refine ⟨?_, (hta.trans (le_add_of_nonneg_right H.blend_nonneg)).trans h1b⟩
    have h := ht.1; rw [Bridge.readout_tIn_succ] at h; exact h
  have hf := familyReadout_feedback_eq W P N1 k l hw j (hchart t ht)
  rw [hj] at hf
  rw [Bridge.familyReadout_psidot_eq W P N1 k l hw, hf]
  change StageField.control pd.pr Sset.P Sset.clock (Sset.frozenAt pd.pr pd.th l) t
      (Sset.family pd.pr pd.th l t) = _
  rw [Regularity.control_eq_growthControl (P := Sset.P) (c := Sset.clock) hpr H.Gam_nonneg
    H.Lam_nonneg hF hta]
  unfold StageField.growthControl
  rw [Nat.add_sub_cancel]
  rfl

/-- For a later stage with `N > 1`, the growth amplitude starts below the target. -/
theorem growthAmp_tin_lt_target (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hN : 1 < N P N1 (n + 1)) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).growthAmp
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin <
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.target := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  unfold Protocol.StageSetup.growthAmp Protocol.StageSetup.virtualGrowth
  rw [ODE.flow_self, Protocol.stageSetup_succ_x0, Protocol.Pamp_plantState_last]
  change -(Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).seed <
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).target
  rw [Skeleton.ReadoutDict.inputs_eq_scheduleOf]
  change -(-(N P N1 (n + 2) ^ (-((k (n + 2) : ℝ) + 6)))) < N P N1 (n + 2) ^ (beta - 1)
  rw [neg_neg]
  refine Real.rpow_lt_rpow_of_exponent_lt hN ?_
  unfold beta
  linarith

end Skeleton.StageAux.SelectedSteer

end AffineCore
