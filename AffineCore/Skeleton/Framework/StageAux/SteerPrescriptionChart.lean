/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.WedgePlanting

public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.SteerWedgeGlue
import AffineCore.Skeleton.Framework.StageAux.SteerDictionary

/-!
# Chart identities for the steer of a family member

Small identities in the polar chart of the newest covector of a family readout: `sin φ = ζ_0 / χ`,
`sin ϑ = kappa / χ`, and on a steer that follows the prescription `sin φ = Zsteer / χ`.
`kappa_pos_family` shows that `kappa` stays positive on the whole stage window of a family member.
-/

public section

noncomputable section
open Real Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerPrescriptionChart

open BoussinesqBlowup StageAnalysis

/-- `|v 0 / ‖v‖| ≤ 1` for a plane vector `v`. -/
private theorem abs_apply_zero_div_norm_le_one (v : R2) : |v 0 / ‖v‖| ≤ 1 := by
  rcases eq_or_lt_of_le (norm_nonneg v) with h | h
  · rw [← h]; simp
  · rw [abs_div, abs_norm, div_le_one h, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v 0

/-- On a family readout, `sin(phi j) = (zeta j)_0 / χ_j`. -/
private theorem sin_phi_familyReadout (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (lam : ℝ) (j : ℕ) (t : ℝ) :
    Real.sin ((Protocol.familyReadout W P N1 k m lam).phi j t) =
      ((Protocol.familyReadout W P N1 k m lam).zeta j t) 0 /
        chi (Protocol.familyReadout W P N1 k m lam) j t := by
  have hb :=
    abs_le.1 (abs_apply_zero_div_norm_le_one ((Protocol.familyReadout W P N1 k m lam).zeta j t))
  have hphi : (Protocol.familyReadout W P N1 k m lam).phi j t =
      Real.arcsin ((Mat2.unitVec ((Protocol.familyReadout W P N1 k m lam).zeta j t)) 0) := rfl
  rw [hphi, ReadoutDict.unitVec_apply, Real.sin_arcsin hb.1 hb.2]
  rfl

/-- For a nonzero covector, `sin ϑ_m = kappa / χ`. -/
theorem sin_vartheta_eq_kappa_div_chi (S : SkeletonReadout) (m : ℕ) (t : ℝ)
    (hζ : S.zeta m t ≠ 0) :
    Real.sin (S.vartheta m t) = kappa S m t / chi S m t := by
  have hn : ‖S.zeta m t‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  unfold kappa chi SkeletonReadout.rho
  rw [Real.exp_log (norm_pos_iff.2 hζ), mul_div_cancel_left₀ _ hn]

/-- When `ζ_0` follows the steering curve, `sin(phi m) = Zsteer / χ`. -/
theorem sin_phi_eq_Zsteer_div_chi (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (lam t : ℝ)
    (hZ : ((Protocol.familyReadout W P N1 k m lam).zeta m t) 0 =
      (Protocol.familyReadout W P N1 k m lam).ZsteerAt P N1 k m lam t) :
    Real.sin ((Protocol.familyReadout W P N1 k m lam).phi m t) =
      (Protocol.familyReadout W P N1 k m lam).ZsteerAt P N1 k m lam t /
        chi (Protocol.familyReadout W P N1 k m lam) m t := by
  rw [sin_phi_familyReadout, hZ]

/-- Under (H) at stage `n + 2` with `tIn < tB`, `sin s > 0` and a solution of the stage field at
`lam`, the family readout has `kappa > 0` for the newest layer on `[tIn, tB]`. -/
theorem kappa_pos_family (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (lam : ℝ)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2))
    (hlt : (Protocol.readout W P N1 k).tIn (n + 2) < (Protocol.readout W P N1 k).tB (n + 2))
    (hsin : 0 < sinTilt P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam))
    {t : ℝ}
    (ht : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2))
      ((Protocol.readout W P N1 k).tB (n + 2))) :
    0 < kappa (Protocol.familyReadout W P N1 k (n + 2) lam) (n + 2) t := by
  set pd := Protocol.protocolData W.CS P N1 k with hpd
  set Sset := Protocol.Readout.stageSetup pd (n + 1) with hS
  have htw : Protocol.Readout.tIn pd (n + 1) ≤ t ∧ t ≤ Protocol.Readout.tB pd (n + 1) := by
    rw [Bridge.readout_tIn_succ, Bridge.readout_tB_succ] at ht
    exact ht
  have ht' : t ∈ Icc Sset.tin (Sset.tb pd.pr pd.th) := by
    rw [(Bridge.stage_times_eq pd (n + 1)).1, (Bridge.stage_times_eq pd (n + 1)).2.2.2.1] at htw
    exact htw
  have hth : pd.th.Nonneg := by
    change (Protocol.protocolData W.CS P N1 k).th.Nonneg
    rw [Protocol.protocolData_th]
    exact Protocol.thresholdsOfRecord_nonneg
  have pf : InitGeneric.PlantingFacts (HypConsts.ofLetters W L P εs) W P N1 k n :=
    InitGeneric.planting_facts_of_hypH hH.1
      (by
        have h := HypHTransport.stageIndex_tIn_of_hypH W L P ε εs N1 k hH hlt
        rw [Bridge.readout_tIn_succ] at h
        exact h)
  have hU : ∀ s ∈ Icc Sset.tin (Sset.tb pd.pr pd.th), ∀ i : Fin (n + 1 + 1),
      Mat2.det ((Sset.family pd.pr pd.th lam s).M i) ≠ 0 ∧
        (n + 1 + 1 ≤ i.val + 2 → 0 < Readings.zeta Sset.P (Sset.family pd.pr pd.th lam s) i 1) :=
    fun s hs i ↦ SteerWedgeGlue.det_ne_and_chart_of_mem_U (hsol.mem s hs) hth.det hth.z2 i
  have hij : (Fin.last (n + 1)).val = (BoxesGeneric.prevIdx (n + 1)).val + 1 := by rfl
  have h0 : Sset.family pd.pr pd.th lam Sset.tin = Sset.x0 := ODE.flow_self
  have hprev : BoxesGeneric.prevIdx (n + 1) = (⟨n, by omega⟩ : Fin (n + 2)) := by rfl
  have hw := WedgePlanting.wedge_eq_planting_of_solvesOn hsol
    (BoxesGeneric.prevIdx (n + 1)) (Fin.last (n + 1)) hij (fun s hs ↦ (hU s hs _).1)
    (fun s hs ↦ (hU s hs _).1) (fun s hs ↦ (hU s hs _).2 (by simp [BoxesGeneric.prevIdx]))
    (fun s hs ↦ (hU s hs _).2 (by simp [Fin.val_last]))
    (by rw [h0, hprev]; exact pf.land_zeta1) (by rw [h0]; exact pf.top_zeta) t ht'
  rw [h0] at hw
  have hζ : (Protocol.familyReadout W P N1 k (n + 1 + 1) lam).zeta (n + 1 + 1) t ≠ 0 := by
    have hz := Bridge.familyReadout_zeta_eq W P N1 k lam htw (Fin.last (n + 1))
    simp only [Fin.val_last] at hz
    rw [hz]
    exact norm_pos_iff.1 (hth.len.trans_lt (hsol.mem t ht' (Fin.last (n + 1))).2.1)
  have hκ := SteerDictionary.familyReadout_kappa_eq_kapSt W P N1 k lam htw hζ
  have hκ0 : 0 < Real.sin Sset.inp.sAngle := by
    have hs : Sset.inp.sAngle = (Protocol.readout W P N1 k).sTilt P N1 k (n + 1 + 1) :=
      (ReadoutDict.readout_sTilt_succ W P N1 k (n + 1)).symm
    rw [hs]; exact hsin
  have htin : Sset.tin ∈ Icc Sset.tin (Sset.tb pd.pr pd.th) := ⟨le_rfl, ht'.1.trans ht'.2⟩
  have hζ0 : 0 < ‖Readings.zeta Sset.P Sset.x0 (BoxesGeneric.prevIdx (n + 1))‖ := by
    rw [← h0]; exact hth.len.trans_lt (hsol.mem Sset.tin htin _).2.1
  have hζt : 0 < ‖Readings.zeta Sset.P (Sset.family pd.pr pd.th lam t)
      (BoxesGeneric.prevIdx (n + 1))‖ := hth.len.trans_lt (hsol.mem t ht' _).2.1
  change 0 < kappa (Protocol.familyReadout W P N1 k (n + 1 + 1) lam) (n + 1 + 1) t
  rw [hκ]
  have : SteerBoxesState.kapSt (Nat.succ_pos n) Sset.P (Sset.family pd.pr pd.th lam t) =
      Real.sin Sset.inp.sAngle * ‖Readings.zeta Sset.P Sset.x0 (BoxesGeneric.prevIdx (n + 1))‖ /
        ‖Readings.zeta Sset.P (Sset.family pd.pr pd.th lam t) (BoxesGeneric.prevIdx (n + 1))‖ := by
    rw [eq_div_iff hζt.ne']; exact hw
  rw [this]; positivity

end SteerPrescriptionChart
end StageAux
end Skeleton
end AffineCore
