/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis

/-!
# Dictionary for the family readout

The family readout `familyReadout W P N1 k (m + 1) l` at readout layer `j + 1` and the family
trajectory of protocol stage `m` at layer `j`: the ramps, unit covectors and feedback rates agree on
the stage window. On the growth window the control of the family is the feedback of the top old
layer (`fam_growth_control`), in particular under the bootstrap `BootB`
(`fam_growth_control_of_bootB`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FamilyDict

open StageAnalysis

/-- The ramp of readout layer `j + 1` of the family readout is the ramp of layer `j` of protocol
stage `m`. -/
private theorem fam_ramp_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (l : ℝ) (j : Fin (m + 1)) (t : ℝ) :
    (Protocol.familyReadout W P N1 k (m + 1) l).ramp P N1 k (j.val + 1) t =
      Readings.ramp P.eta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        t j := by
  change (Protocol.readout W P N1 k).ramp P N1 k (j.val + 1) t = _
  exact ReadoutDict.readout_ramp_succ W P N1 k m j t

/-- On the stage window, the unit covector of readout layer `j + 1` of the family readout is that of
layer `j` of the family trajectory. -/
private theorem fam_ehat_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1))
    (hζ : 0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j) 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).ehat (j.val + 1) t =
      Readings.ehat (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j := by
  unfold SkeletonReadout.ehat
  rw [ite_eq_right (Nat.succ_ne_zero _), Bridge.familyReadout_phi_eq W P N1 k l hw j]
  unfold Readings.ehat
  exact ReadoutDict.unitAt_arcsin_unitVec hζ

/-- On the stage window, the feedback rate of the family readout at layer `j + 1` is the feedback of
the family trajectory. -/
theorem fam_feedback_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    {m : ℕ} {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) (j : Fin (m + 1))
    (hsign : ∀ i : Fin (m + 1), i < j →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i) 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).feedback P N1 k (j.val + 1) t =
        Readings.feedbackIdx P.eta
          (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P t
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j ∧
      (Protocol.familyReadout W P N1 k (m + 1) l).feedback P N1 k (j.val + 1) t =
        Readings.feedback P.eta (Protocol.Readout.stageOut
          (Protocol.protocolData W.CS P N1 k) m).P t
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
              (j.val + 1) := by
  have key : (Protocol.familyReadout W P N1 k (m + 1) l).feedback P N1 k (j.val + 1) t =
      Readings.feedbackIdx P.eta
        (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) j := by
    unfold SkeletonReadout.feedback Readings.feedbackIdx
    rw [Bridge.familyReadout_zeta_eq W P N1 k l hw j]
    congr 2
    rw [← ReadoutDict.sum_fin_ite_succ_lt_eq_sum_Ico (show j.val + 1 ≤ m + 1 + 1 by omega)]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases hc : i < j
    · have hc' : i.val + 1 < j.val + 1 := by rw [Fin.lt_def] at hc; omega
      rw [ite_eq_left hc', ite_eq_left hc, fam_ramp_succ W P N1 k m l i t,
        Bridge.familyReadout_Omega_eq W P N1 k l hw i, fam_ehat_succ W P N1 k l hw i (hsign i hc)]
    · have hc' : ¬ (i.val + 1 < j.val + 1) := by rw [Fin.lt_def] at hc; omega
      rw [ite_eq_right hc', ite_eq_right hc]
  refine ⟨key, ?_⟩
  rw [key]
  unfold Readings.feedback
  rw [dite_eq_left ⟨Nat.succ_pos _, by omega⟩]
  congr 1

/-- On the growth window of stage `m ≥ 1`, with the covectors pointing upwards, the family readout
has `psidot` equal to the feedback of layer `m`. -/
private theorem fam_growth_control (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (l : ℝ) {m : ℕ}
    (hm : 1 ≤ m)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m))
    {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    (hta : t ≤ Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) m)
    (hsign : ∀ i : Fin (m + 1), i.val + 1 < m →
      0 < (Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i) 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).psidot t =
      (Protocol.familyReadout W P N1 k (m + 1) l).feedback P N1 k m t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Bridge.familyReadout_psidot_eq W P N1 k l hw, Protocol.StageSetup.agree_growth_of H l t _ hta]
  rw [show (StageField.growthField (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P t
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)).psi =
      Readings.feedback (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
            (n + 1) from by
    rfl]
  have hfb := (fam_feedback_succ W P N1 k l hw ⟨n, by omega⟩
    (fun i hi ↦ hsign i (by rw [Fin.lt_def] at hi; simpa using hi))).2
  rw [hfb]
  rfl

/-- `fam_growth_control` with the upward covectors supplied by the bootstrap `BootB`. -/
theorem fam_growth_control_of_bootB (W : StageWindows) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ) (l : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m))
    {t' : ℝ} (ht' : t' ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    (hboot : BootB W P ε N1 k (Protocol.familyReadout W P N1 k (m + 1) l) (m + 1) t') {t : ℝ}
    (ht : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧ t ≤ t')
    (hta : t ≤ Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) m) :
    (Protocol.familyReadout W P N1 k (m + 1) l).psidot t =
      (Protocol.familyReadout W P N1 k (m + 1) l).feedback P N1 k m t := by
  have hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m := ⟨ht.1, ht.2.trans ht'⟩
  refine fam_growth_control W P N1 k l hm H hw hta fun i hi ↦ ?_
  obtain ⟨-, hmid, -⟩ := hboot.2 t
    ⟨by change (Protocol.readout W P N1 k).tIn (m + 1) ≤
         t; rw [Bridge.readout_tIn_succ]; exact ht.1, ht.2⟩
  obtain ⟨-, -, hfloor⟩ := hmid (i.val + 1) (by omega) (by omega)
  rw [Bridge.familyReadout_zeta_eq W P N1 k l hw i] at hfloor
  exact (by norm_num : (0 : ℝ) < 1 / 16).trans hfloor

end FamilyDict
end StageAux
end Skeleton
end AffineCore
