/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Interface.Proofs.DeliveredFrameRelations
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RunGlue

public import AffineCore.Skeleton.Framework.StageAux.CloseInstancesC
import AffineCore.Framework.ODE.Mat2Mathlib
import AffineCore.Skeleton.Statement.StageAnalysis.Comparison
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldStrainMass
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The frame hypotheses for the newest layer

`frameSlot_top` proves the frame hypotheses `IsStrainFlow` of Lemma 4.4 for the new layer `j + 1`
on its window `[tIn (j + 1), tB (j + 1)]`, for leaf data in standing with the stage conclusions. The
new flow map starts at the identity (`readout_M_new_tIn`), the family trajectory at the selected
kick solves the stage field (`hsol_top`), and the readout strain agrees with that of the family
(`atLam_Dbelow_eq`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FrameSlotTop

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- For leaf data in standing with the stage conclusions, the family trajectory of stage `j` at the
selected kick solves the stage field at that kick on `[tin, tb]`. -/
theorem hsol_top (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1)) :
    ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).fieldAt
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
          (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
        ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1)))
      ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).U
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).tb
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
          (Protocol.protocolData d.W.CS d.P d.N1 d.k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).family
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
          (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
        ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))) := by
  have H := CloseInstancesC.regularInputs_at d hst (m := d.j + 1)
      (by have := hst.one_le; omega) le_rfl
  rw [Nat.add_sub_cancel] at H
  have hnd := CloseInstances.noDefault_top d hC
  rw [Nat.add_sub_cancel] at hnd
  have hl := sel.lam_mem
  rw [ReadoutDict.readout_lamMax_succ] at hl
  exact RunGlue.solvesOn_family H hnd hl

/-- At the planting time of a stage the flow map of its new layer is the identity. -/
private theorem readout_M_new_tIn (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {n : ℕ}
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1) :
    (Protocol.readout W P N1 k).M (n + 1 + 1) ((Protocol.readout W P N1 k).tIn (n + 1 + 1)) =
      ContinuousLinearMap.id ℝ R2 := by
  have h := Bridge.readout_M_eq W P N1 k hidx (Fin.last (n + 1))
  rw [Fin.val_last] at h
  rw [Bridge.readout_tIn_succ, h, CloseLanding.traj_tIn_succ, Protocol.M_plantState_last]

/-- At the selected kick, the strain `Dbelow` of the family readout and of the readout agree on
`[tIn m, tB m)`. -/
private theorem atLam_Dbelow_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FamilyAtLam W P N1 k m) {t : ℝ}
    (ht : t ∈ Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m))
    {jj : ℕ} (hjj : jj ≤ m + 1) :
    (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Dbelow P N1 k jj t =
      (Protocol.readout W P N1 k).Dbelow P N1 k jj t := by
  have ht' : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m) :=
    ⟨ht.1, ht.2.le⟩
  unfold SkeletonReadout.Dbelow
  rw [FamilyAtLam.atLam_psidot_eq h ht]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hi
  rw [CloseInstancesC.atLam_ramp_eq, FamilyAtLam.atLam_Omega_eq h ht' hi1 (by omega),
    StageAnalysis.HoldStrainMassStatement.atLam_ehat_eq h ht' (by omega)]

/-- For leaf data in standing, on the window of the top stage the readout strain is continuous and
every readout flow map satisfies `M' = D M`. -/
theorem slot_at (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1))
    (hroot : Root d.W d.L d.P d.epsS d.N1 d.k (d.j + 1))
    (hpsidot : ContinuousOn (Protocol.readout d.W d.P d.N1 d.k).psidot
      (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))))
    {jj : ℕ} (hjj : 1 ≤ jj) (hjm : jj ≤ d.j + 1) :
    ContinuousOn (fun t ↦ (Protocol.readout d.W d.P d.N1 d.k).Dbelow d.P d.N1 d.k jj t)
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))) ∧
      ContinuousOn ((Protocol.readout d.W d.P d.N1 d.k).M jj)
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))) ∧
      ∀ t ∈ Ioo ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)),
        HasDerivAt ((Protocol.readout d.W d.P d.N1 d.k).M jj)
          (((Protocol.readout d.W d.P d.N1 d.k).Dbelow d.P d.N1 d.k jj t).comp
            ((Protocol.readout d.W d.P d.N1 d.k).M jj t)) t := by
  have hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1) := hroot.2.2.2.2.2.2
  have hsol := hsol_top d hst hC sel
  have htin : (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1) =
      Protocol.Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j :=
    Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  have htb : (Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1) =
      Protocol.Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j :=
    Bridge.readout_tB_succ d.W d.P d.N1 d.k d.j
  set i : Fin (d.j + 1) := ⟨jj - 1, by omega⟩ with hi
  have hiv : i.val + 1 = jj := by simp [hi]; omega
  have hchart : ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)), ∀ i' : Fin (d.j + 1),
        i'.val + 1 < d.j + 1 →
      0 < (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).zeta (i'.val + 1) t 1 := by
    intro t ht i' hi'
    have hB2 := ((sel.bootB_fam _ le_rfl).2 t ht).2.1 (i'.val + 1) (by omega) (by omega)
    have hz := hst.hW.zeta2Lo_pos
    change (0 : ℝ) < _
    linarith
  have hagreeM : ∀ s ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)),
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
        ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).M jj s =
      (Protocol.readout d.W d.P d.N1 d.k).M jj s :=
    fun s hs ↦ ((hfal.2 s hs).2 jj hjj hjm).1
  refine ⟨?_, ?_, ?_⟩
  · have hramp : ∀ i : ℕ, 1 ≤ i →
        ContinuousOn ((Protocol.readout d.W d.P d.N1 d.k).ramp d.P d.N1 d.k i)
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))) := by
      intro i hi
      have hfun : (Protocol.readout d.W d.P d.N1 d.k).ramp d.P d.N1 d.k i = fun t ↦
          d.P.eta ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k i *
            (t - (Protocol.readout d.W d.P d.N1 d.k).tIn i)) := by
        funext t
        simp [SkeletonReadout.ramp, Nat.pos_iff_ne_zero.mp hi]
      rw [hfun]
      exact (hst.hP.eta_smooth.continuous.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hOmega : ∀ i : ℕ, 1 ≤ i → i ≤ d.j →
        ContinuousOn ((Protocol.readout d.W d.P d.N1 d.k).Omega i)
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))) := by
      intro i hi hij
      have h :=
        (ReadoutAlong.familyReadout_continuousOn_Omega d.W d.P d.N1 d.k _ hsol ⟨i - 1, by omega⟩).1
      rw [show (⟨i - 1, _⟩ : Fin (d.j + 1)).val + 1 = i from by simp; omega, ← htin, ← htb] at h
      exact h.congr fun t ht ↦ (FamilyAtLam.atLam_Omega_eq hfal ht hi (by omega)).symm
    have hehat : ∀ i : ℕ, 1 ≤ i → i ≤ d.j →
        ContinuousOn ((Protocol.readout d.W d.P d.N1 d.k).ehat i)
        (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))) := by
      intro i hi hij
      have hζ :=
        (ReadoutAlong.familyReadout_continuousOn_zeta d.W d.P d.N1 d.k _ hsol ⟨i - 1, by omega⟩).1
      rw [show (⟨i - 1, _⟩ : Fin (d.j + 1)).val + 1 = i from by simp; omega, ← htin, ← htb] at hζ
      have hne : ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)),
          ‖(Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
              ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).zeta i t‖ ≠ 0 := by
        intro t ht h0
        have h2 := hchart t ht ⟨i - 1, by omega⟩ (by simp; omega)
        rw [show (⟨i - 1, _⟩ : Fin (d.j + 1)).val + 1 = i from by simp; omega] at h2
        rw [norm_eq_zero] at h0
        rw [h0] at h2
        simp at h2
      have hpolar : ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
          ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)),
          (Protocol.readout d.W d.P d.N1 d.k).ehat i t =
            ‖(Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
                ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).zeta i t‖⁻¹ •
              (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
                ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).zeta i t := by
        intro t ht
        have h2 := hchart t ht ⟨i - 1, by omega⟩ (by simp; omega)
        rw [show (⟨i - 1, _⟩ : Fin (d.j + 1)).val + 1 = i from by simp; omega] at h2
        have hz := ReadoutAlong.familyReadout_zeta_chart d.W d.P d.N1 d.k (d.j + 1) _ i t h2
        rw [← StageAnalysis.HoldStrainMassStatement.atLam_ehat_eq hfal ht (by omega)]
        unfold SkeletonReadout.ehat
        rw [ite_eq_right (by omega)]
        symm
        calc _ = ‖(Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
                ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).zeta i t‖⁻¹ •
              (‖(Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
                ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).zeta i t‖ •
                Mat2.unitAt ((Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
                  ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).phi i t)) :=
              congrArg (fun w ↦ ‖(Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1)
                ((Protocol.readout d.W d.P d.N1 d.k).lam (d.j + 1))).zeta i t‖⁻¹ • w) hz
          _ = _ := by rw [smul_smul, inv_mul_cancel₀ (hne t ht), one_smul]
      refine ContinuousOn.congr ?_ hpolar
      exact (hζ.norm.inv₀ hne).smul hζ
    have houter : Continuous fun u : R2 ↦ Mat2.outer (Mat2.perp u) u :=
      Mat2.contDiff_outer.continuous.comp (Mat2.contDiff_perp.continuous.prodMk continuous_id)
    unfold SkeletonReadout.Dbelow
    refine (hpsidot.smul continuousOn_const).add (continuousOn_finsetSum _ fun i hi ↦ ?_)
    obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hi
    exact ((hramp i hi1).mul (hOmega i hi1 (by omega))).smul
      (houter.continuousOn.comp (hehat i hi1 (by omega)) (mapsTo_univ _ _))
  · have h := (ReadoutAlong.familyReadout_continuousOn_zeta d.W d.P d.N1 d.k _ hsol i).2.1
    rw [hiv, ← htin, ← htb] at h
    exact h.congr fun t ht ↦ (hagreeM t ht).symm
  · intro t ht
    have ht' : t ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j)
        (Protocol.Readout.tB (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) := by grind
    have h := ReadoutAlong.familyReadout_hasDerivAt_M d.W d.P d.N1 d.k _ hsol i ht'
      (fun i' hi' ↦ hchart t ⟨ht.1.le, ht.2.le⟩ i' (by rw [hiv] at hi'; omega))
    rw [hiv] at h
    rw [atLam_Dbelow_eq hfal ⟨ht.1.le, ht.2⟩ (by omega), hagreeM t ⟨ht.1.le, ht.2.le⟩] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hagreeM s ⟨hs.1.le, hs.2.le⟩).symm

/-- For leaf data in standing with the stage conclusions, the new layer satisfies the frame
hypotheses of Lemma 4.4 on `[tIn (j + 1), tB (j + 1)]`. -/
theorem frameSlot_top (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1))
    (hroot : Root d.W d.L d.P d.epsS d.N1 d.k (d.j + 1))
    (hpsidot : ContinuousOn (Protocol.readout d.W d.P d.N1 d.k).psidot
      (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)))) :
    IsStrainFlow ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).Dbelow d.P d.N1 d.k (d.j + 1))
      ((Protocol.readout d.W d.P d.N1 d.k).M (d.j + 1)) := by
  obtain ⟨hDcont, hMcont, hMderiv⟩ :=
    slot_at d hst hC sel hroot hpsidot (jj := d.j + 1) (by omega) le_rfl
  obtain ⟨ht1, ht2, ht3⟩ := sel.times
  have hM0 : (Protocol.readout d.W d.P d.N1 d.k).M (d.j + 1)
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)) = ContinuousLinearMap.id ℝ R2 := by
    obtain ⟨n, hn⟩ : ∃ n, d.j = n + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
    have hidx := CloseInstances.idxIn_at d hst (m := d.j + 1) (by omega) le_rfl
    simp only [LeafData.pd] at hidx
    rw [Nat.add_sub_cancel, Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j, hn] at hidx
    rw [hn]
    exact readout_M_new_tIn d.W d.P d.N1 d.k hidx
  refine ⟨(ht1.trans (ht2.trans ht3)).le, hDcont, fun t _ ↦ ?_, hMcont, hMderiv, hM0⟩
  rw [← Mat2.tr_eq_trace]
  exact Interface.DeliveredFrameRelationsStatement.s2_tr_Dbelow d.P d.N1 d.k _ (d.j + 1) t

end FrameSlotTop
end StageAux
end Skeleton
end AffineCore
