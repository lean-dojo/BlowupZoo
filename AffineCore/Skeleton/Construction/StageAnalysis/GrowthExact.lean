/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.GrowthExact

import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.GrowthRates
import AffineCore.Skeleton.Framework.StageAux.BootBReadback
import AffineCore.Skeleton.Framework.StageAux.ReadoutRates
import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun

/-!
# The exact part of Step G

We prove the exact part of Step G (`StageAnalysis.GrowthExact`, `goalExact_of_standing`). During
growth of stage `j + 1`, the growth control freezes the layer below: its covector stays vertical
(`ζ_0 = 0`), its tilt and vorticity stay zero (`prev_exact_state`). The polar angle of the newest
layer then equals its relative tilt, the relative tilt is antitone (`relTilt_antitoneOn_of`,
`vartheta_antitoneOn_record`), and the tilt error term `E1` is nonnegative
(`E1_nonneg_of_standing`), because it equals the nonnegative growth quantity `ErelTilt`
(`E1_eq_ErelTilt`).
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthExact

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves
open Protocol Protocol.StageSetup BoxesGrowth AffineCore.StageAnalysis

/-- Along a growth solution from the planted state, the layer below the newest stays flat and still:
`ζ_0 = 0`, tilt chart zero and `Ω = 0`. -/
theorem prev_exact_state (d : LeafData) (hst : GenStanding d) {c : ℝ} {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0) :
    ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1,
        by have := hst.one_le; omega⟩ 0 = 0 ∧
      tiltChart (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by have := hst.one_le; omega⟩ = 0 ∧
      (x s).Omega ⟨d.j - 1, by have := hst.one_le; omega⟩ = 0 := by
  have hj := hst.one_le
  have hth := hst.thNonneg
  obtain ⟨hz1, hΩ0, -, -⟩ := RecoverGTop.planting_of d hst
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 :=
    fun s hs ↦ ne_of_gt (lt_of_le_of_lt hth.det (hx.mem s hs ⟨d.j - 1, by omega⟩).1)
  have hP2 : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 ≠ 0 := fun s hs ↦
    (lt_of_le_of_lt hth.z2 ((hx.mem s (Ioo_subset_Icc_self hs) ⟨d.j - 1, by omega⟩).2.2
      (by simp; omega))).ne'
  have h1 : Readings.zeta (Readout.stageSetup d.pd d.j).P (x (Readout.stageSetup d.pd d.j).tin)
      ⟨d.j - 1, by omega⟩ 0 = 0 := by rw [hx0]; exact hz1
  have hΩ : (x (Readout.stageSetup d.pd d.j).tin).Omega ⟨d.j - 1, by omega⟩ = 0 := by
    rw [hx0]; exact hΩ0
  intro s hs
  exact ⟨GrowthExact.zeta1_prev_eq_zero hx hj hdet hP2 h1 s hs,
    GrowthExact.tiltChart_prev_eq_zero hx hj hdet hP2 h1 s hs,
    GrowthExact.Omega_prev_eq_zero hx hj hdet hP2 h1 hΩ s hs⟩

/-- The conclusion of `prev_exact_state` in the family readout at kick `λ`, as long as the member
agrees with the growth solution: the layer below has `ζ_0 = 0`, `φ = 0`, `Ω = 0`, and the polar
angle of the newest layer equals its relative tilt `ϑ`. -/
private theorem prev_exact_record (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0) (lam : ℝ)
    (hfam : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam s = x s)
    (hc : c ≤ Readout.tB d.pd d.j) :
    ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta d.j s 0 = 0 ∧
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).phi d.j s = 0 ∧
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega d.j s = 0 ∧
      (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).phi (d.j + 1) s =
        (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).vartheta (d.j + 1) s := by
  have hj := hst.one_le
  intro s hs
  obtain ⟨hz, hφ, hΩ⟩ := prev_exact_state d hst hx hx0 s hs
  have hw : Readout.tIn d.pd d.j ≤ s ∧ s ≤ Readout.tB d.pd d.j := ⟨hs.1, hs.2.trans hc⟩
  have ej : d.j - 1 + 1 = d.j := Nat.sub_add_cancel hj
  have hz' := Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k lam hw ⟨d.j - 1, by omega⟩
  have hφ' := Bridge.familyReadout_phi_eq d.W d.P d.N1 d.k lam hw ⟨d.j - 1, by omega⟩
  have hΩ' := Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k lam hw ⟨d.j - 1, by omega⟩
  simp only [ej] at hz' hφ' hΩ'
  have hfam' : (Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).family
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr
        (Protocol.protocolData d.W.CS d.P d.N1 d.k).th lam s = x s :=
    hfam s hs
  have e1 : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta d.j s 0 = 0 := by
    rw [hz', hfam']; exact hz
  have e2 : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).phi d.j s = 0 := by
    rw [hφ', hfam']; exact hφ
  have e3 : (Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega d.j s = 0 := by grind
  refine ⟨e1, e2, e3, ?_⟩
  change _ = SkeletonReadout.tilt _ (d.j + 1) s - SkeletonReadout.tilt _ (d.j + 1 - 1) s
  simp only [SkeletonReadout.tilt, Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero d.j),
      ite_eq_right (show d.j ≠ 0 by omega),
    e2, sub_zero]

/-- Along a growth run in the assumed boxes, the relative tilt error `ErelTilt` is nonnegative. -/
private theorem erelTilt_nonneg_of (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 ≤ GrowthExact.ErelTilt d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) := by
  have ⟨hx, _, hass⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hcb : RecoverGParent.ChartBudget d := RecoverGTop.chartBudgetG_of_standing d hst
  have hb : RecoverGTop.VthTopSigns d := RecoverGTop.vthTopSignsG_of_standing d hst
  have hspos := RecoverGTop.s_top_window d hst
  have hT2 : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 1 := fun s hs ↦
    lt_of_le_of_lt hth.z2 ((hx.mem s hs (Fin.last d.j)).2.2 (by simp))
  have hP2 : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 := fun s hs ↦
    lt_of_le_of_lt hth.z2 ((hx.mem s hs ⟨d.j - 1, by omega⟩).2.2 (by simp; omega))
  intro t htI
  have hassT := hass t htI
  have hwin := RecoverGTop.assumed_of_mem d hj hassT (BootBReadback.specVthTop_mem d.cG d.pd d.j)
  refine (GrowthExact.ErelTilt_window d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) hj
    (Θ := fun kk ↦ GrowthRates.oldTiltSum d.cG d.pd d.j kk)
    (Ωhi := fun kk ↦ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk)
    (ϑhi := d.cG.box.vthTopHiA * (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
    (fun kk hkk ↦ RecoverGParent.zeta2_pos_of d hst hcb hrun kk
      (by change kk.val ≤ d.j - 1; omega) t htI)
    (hT2 t htI) (hP2 t htI) (fun kk hkk ↦ ?_) ?_ hb.chart_top (fun kk _ ↦ ?_) (fun kk hkk ↦ ?_)).1
  · have h := RecoverGParent.thetaIdx_prev_window_of d hst hcb hassT kk
        (by change kk.val ≤ d.j - 1; omega)
    exact ⟨h.1, (le_abs_self _).trans h.2⟩
  · have hs0 : 0 ≤ (Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) := hspos.1.le
    exact ⟨(mul_nonneg hb.loA_nonneg hs0).trans hwin.1, hwin.2⟩
  · change 0 ≤ d.P.eta _ ∧ d.P.eta _ ≤ 1
    exact RecoverGParentCore.eta_mem_unit hst.hP _
  · have hkk' : kk.val < d.j - 1 := hkk
    have hmem := BootBReadback.specOmOld_mem d.cG d.pd d.j (i := kk.val) hkk'
    have hw := RecoverGTop.assumed_of_mem d hj hassT hmem
    have hidx : layerIdx d.j kk.val = kk := Fin.ext (layerIdx_val (by omega))
    have hw' : d.cG.box.OmOldLoA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk ≤ (x t).Omega kk ∧
        (x t).Omega kk ≤ d.cG.box.OmOldHiA * (Frozen.ofStage d.cG.cap d.pd d.j).sig kk := by
      have := hw; simp only [specOmOld, boxOmegaOld, hidx] at this; exact this
    have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig kk := by
      change 0 < Readout.sigma d.pd kk.val
      have h := hst.hH.sigma_pos (kk.val + 1) (by omega)
      dsimp only [LeafData.S] at h
      rw [Bridge.readout_sigma_succ] at h
      exact h
    exact ⟨(mul_nonneg hb.OmOldLoA_nonneg hσ.le).trans hw'.1, hw'.2⟩

/-- Along a growth run, the relative tilt `arcsin (ê_{j+1} 0) - arcsin (ê_j 0)` is antitone. -/
private theorem relTilt_antitoneOn_of (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) :
    AntitoneOn (fun s ↦
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) -
        Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1,
          by have := hst.one_le; omega⟩ 0))
      (Icc (Readout.stageSetup d.pd d.j).tin c) := by
  have ⟨hx, hx0, _⟩ := hrun
  have hj := hst.one_le
  have hth := hst.thNonneg
  obtain ⟨hz1, hΩ0, -, -⟩ := RecoverGTop.planting_of d hst
  have hT2 : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 1 := fun s hs ↦
    lt_of_le_of_lt hth.z2 ((hx.mem s hs (Fin.last d.j)).2.2 (by simp))
  have hP2 : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 1 := fun s hs ↦
    lt_of_le_of_lt hth.z2 ((hx.mem s hs ⟨d.j - 1, by omega⟩).2.2 (by simp; omega))
  have hdet : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Mat2.det ((x s).M ⟨d.j - 1, by omega⟩) ≠ 0 :=
    fun s hs ↦ ne_of_gt (lt_of_le_of_lt hth.det (hx.mem s hs ⟨d.j - 1, by omega⟩).1)
  have hζT : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) ≠ 0 := fun s hs h ↦
    absurd (hT2 s hs) (by rw [h]; exact lt_irrefl _)
  have hζP : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ ≠ 0 := fun s hs h ↦
    absurd (hP2 s hs) (by rw [h]; exact lt_irrefl _)
  have h1 : Readings.zeta (Readout.stageSetup d.pd d.j).P (x (Readout.stageSetup d.pd d.j).tin)
      ⟨d.j - 1, by omega⟩ 0 = 0 := by rw [hx0]; exact hz1
  have hΩ : (x (Readout.stageSetup d.pd d.j).tin).Omega ⟨d.j - 1, by omega⟩ = 0 := by
    rw [hx0]; exact hΩ0
  have hΩ0' := GrowthExact.Omega_prev_eq_zero hx hj hdet (fun s hs ↦
      (hP2 s (Ioo_subset_Icc_self hs)).ne') h1 hΩ
  have hcont : ContinuousOn (fun s ↦
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) -
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 0))
      (Icc (Readout.stageSetup d.pd d.j).tin c) :=
    (Along.continuousOn_tilt hx (Fin.last d.j) hζT).sub
      (Along.continuousOn_tilt hx ⟨d.j - 1, by omega⟩ hζP)
  have hder : ∀ t ∈ interior (Icc (Readout.stageSetup d.pd d.j).tin c),
      HasDerivWithinAt (fun s ↦
        Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) (Fin.last d.j) 0) -
        Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P (x s) ⟨d.j - 1, by omega⟩ 0))
        (-GrowthExact.ErelTilt d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t))
        (interior (Icc (Readout.stageSetup d.pd d.j).tin c)) t := by
    intro t ht
    rw [interior_Icc] at ht ⊢
    exact (GrowthExact.hasDerivAt_relTilt_top_growth hx hj ht (hT2 t (Ioo_subset_Icc_self ht))
      (hP2 t (Ioo_subset_Icc_self ht)) (hΩ0' t (Ioo_subset_Icc_self ht))).hasDerivWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcont hder ?_
  intro t ht
  rw [interior_Icc] at ht
  exact neg_nonpos.2 (erelTilt_nonneg_of d hst hrun t (Ioo_subset_Icc_self ht))

/-- The relative tilt `ϑ_{j+1}` of the family readout is antitone on the growth run. -/
private theorem vartheta_antitoneOn_record (d : LeafData) (hst : GenStanding d) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hrun : GenGrowthRun d c x) (lam : ℝ)
    (hfam : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam s = x s)
    (hc : c ≤ Readout.tB d.pd d.j) :
    AntitoneOn ((Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).vartheta (d.j + 1))
      (Icc (Readout.stageSetup d.pd d.j).tin c) := by
  have hj := hst.one_le
  have hA := relTilt_antitoneOn_of d hst hrun
  intro a ha b hb hab
  have hwa : Readout.tIn d.pd d.j ≤ a ∧ a ≤ Readout.tB d.pd d.j := ⟨ha.1, ha.2.trans hc⟩
  have hwb : Readout.tIn d.pd d.j ≤ b ∧ b ≤ Readout.tB d.pd d.j := ⟨hb.1, hb.2.trans hc⟩
  have ea := BootBReadback.familyReadout_vartheta_eq_relTilt d.W d.P d.N1 d.k lam hwa (Fin.last d.j)
  have eb := BootBReadback.familyReadout_vartheta_eq_relTilt d.W d.P d.N1 d.k lam hwb (Fin.last d.j)
  have hfa : (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).family
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
        lam a = x a := hfam a ha
  have hfb : (BoxesGeneric.setupAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).family
      (Protocol.protocolData d.W.CS d.P d.N1 d.k).pr (Protocol.protocolData d.W.CS d.P d.N1 d.k).th
        lam b = x b := hfam b hb
  have hrel : ∀ y : StageState (d.j + 1), relTilt (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) =
      Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P y (Fin.last d.j) 0) -
        Real.arcsin (Readings.ehat (Readout.stageSetup d.pd d.j).P y ⟨d.j - 1, by omega⟩ 0) := by
    intro y; unfold relTilt tiltChart; rw [dite_eq_right (by simp; omega)]; congr 2
  rw [show Fin.last d.j = ⟨(Fin.last d.j).val, (Fin.last d.j).isLt⟩ from rfl] at ea eb
  simp only [Fin.val_last] at ea eb
  rw [ea, eb, hfa, hfb]
  change relTilt (Readout.stageSetup d.pd d.j).P (x b) (Fin.last d.j) ≤
      relTilt (Readout.stageSetup d.pd d.j).P (x a) (Fin.last d.j)
  rw [hrel, hrel]
  exact hA ha hb hab

section Assembly
open GrowthRun

/-- The exact part of Step G for every member of the kick family, given `E1 ≥ 0` under the bootstrap
boxes and the growth control. -/
private theorem growthExact_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (hE1 : ∀ lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ,
      BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t' →
      BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t' →
      (∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t) →
      ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
        0 ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).E1 (d.j + 1) t) :
    ∀ lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ,
      GrowthExact d.W d.L d.P d.eps d.epsS d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
        (d.j + 1) t' := by
  intro lam hl t' _ hBJ _ hB hctrl
  have hj := hst.one_le
  have hl0 := hl
  rw [lamDom_eq] at hl
  have ht' := window_of_bootB_J d hBJ
  have htimes := Bridge.stage_times_eq d.pd d.j
  simp only [Nat.add_sub_cancel] at hctrl
  have hctrl' : ∀ s ∈ Icc (Readout.tIn d.pd d.j) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot s =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j s := by
    intro s hs; exact hctrl s (by rw [famR_tIn, ← htimes.1]; exact hs)
  have heq := family_eqOn_virtualGrowth_of_control d hst hC hl ht' hB hctrl'
  have ht'su : t' ∈ Icc (su d).tin (su d).thor :=
    ⟨htimes.1 ▸ ht'.1, (htimes.2.2.2.1 ▸ ht'.2).trans hC.tb_le_thor⟩
  have hx := growth_solvesOn d hC ht'su
  have hx0 := growth_tin d
  have hass : ∀ s ∈ Icc (su d).tin t',
      ((recordOf d).gBoxes d.pd d.j).InAssumed ((su d).virtualGrowth d.pd.pr d.pd.th s) :=
    fun s hs ↦ growth_inAssumed d hst hC s ⟨hs.1, hs.2.trans ht'su.2⟩
  have hfam : ∀ s ∈ Icc (su d).tin t', (su d).family d.pd.pr d.pd.th lam s =
      (su d).virtualGrowth d.pd.pr d.pd.th s :=
    fun s hs ↦ heq hs
  have hc : t' ≤ Readout.tB d.pd d.j := ht'.2
  have hI : Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t' =
      Icc (su d).tin t' := by
    rw [famR_tIn, ← htimes.1]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hI]; exact vartheta_antitoneOn_record d hst ⟨hx, hx0, hass⟩ lam hfam hc
  · have ht2 : t ∈ Icc (su d).tin t' := hI ▸ ht
    obtain ⟨e1, e2, e3, e4⟩ := prev_exact_record d hst hx hx0 lam hfam hc t ht2
    simp only [Nat.add_sub_cancel]
    exact ⟨e1, e2, e3, e4, hE1 lam hl0 t' hBJ hB (fun s hs ↦ by
      have := hctrl s hs; simpa only [Nat.add_sub_cancel] using this) t ht⟩

end Assembly

section EOne
open GrowthRun

/-- Where every covector points upward, the tilt error `E1` of the family readout equals the growth
quantity `ErelTilt` of the stage state. -/
private theorem E1_eq_ErelTilt (d : LeafData) (hst : GenStanding d) (lam : ℝ) {s : ℝ}
    (hs : s ∈ Icc (Readout.tIn d.pd d.j) (Readout.tB d.pd d.j))
    (hch : ∀ a : Fin (d.j + 1), 0 <
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (a.val + 1) s 1) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).E1 (d.j + 1) s =
      GrowthExact.ErelTilt d.pd.pr.eta (su d).P s ((su d).family d.pd.pr d.pd.th lam s) := by
  have hj := hst.one_le
  have htin : (su d).tin ≤ s := (Bridge.stage_times_eq d.pd d.j).1 ▸ hs.1
  unfold SkeletonReadout.E1 GrowthExact.ErelTilt
  rw [show d.j + 1 - 2 = d.j - 1 by omega, show Finset.Icc 1 (d.j - 1) = Finset.Ico 1 d.j by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  rw [← ReadoutDict.sum_fin_ite_succ_lt_eq_sum_Ico (N := d.j + 1) (jn := d.j) (by omega)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hguard : (a.val < d.j - 1) = (a.val + 1 < d.j) := by apply propext; omega
  simp only [hguard]
  split_ifs with ha
  · have hramp : Readings.ramp d.pd.pr.eta (su d).P s a = 1 :=
      RecoverGOldRates.ramp_old_eq_one_of d hst a (by simp only [Fin.le_def, prevIdx]; omega) htin
    have hΩ : (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Omega (a.val + 1) s =
        ((su d).family d.pd.pr d.pd.th lam s).Omega a :=
          Bridge.familyReadout_Omega_eq d.W d.P d.N1 d.k lam hs a
    have hT : inner ℝ (Mat2.perp (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) a))
        (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) (Fin.last d.j)) =
        -Real.sin ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).thetaPair
          (a.val + 1) (d.j + 1) s) := by
      have h := ReadoutRates.inner_perp_ehat_ehat d.W d.P d.N1 d.k lam a (Fin.last d.j) hs
          (hch a) (hch _)
      rw [Fin.val_last] at h; exact h
    have hP : inner ℝ (Mat2.perp (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) a))
        (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) ⟨d.j - 1, by omega⟩) =
        -Real.sin ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).thetaPair (a.val + 1) d.j s) := by
      have h := ReadoutRates.inner_perp_ehat_ehat d.W d.P d.N1 d.k lam a ⟨d.j - 1, by omega⟩ hs
          (hch a) (hch _)
      have ej : (⟨d.j - 1, by omega⟩ : Fin (d.j + 1)).val + 1 = d.j := by simp only; omega
      rw [ej] at h; exact h
    change _ = Readings.ramp d.pd.pr.eta (su d).P s a *
        ((su d).family d.pd.pr d.pd.th lam s).Omega a *
      ((inner ℝ (Mat2.perp (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) a))
        (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) (Fin.last d.j))) ^ 2 -
      (inner ℝ (Mat2.perp (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) a))
        (Readings.ehat (su d).P ((su d).family d.pd.pr d.pd.th lam s) ⟨d.j - 1, by omega⟩)) ^ 2)
    rw [hramp, one_mul, ← hΩ, hT, hP, neg_sq, neg_sq, show d.j + 1 - 1 = d.j from rfl]
  · rfl

/-- `E1 ≥ 0` for every member of the kick family under the bootstrap boxes and the growth
control. -/
private theorem E1_nonneg_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j)) :
    ∀ lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ,
      BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t' →
      BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t' →
      (∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t) →
      ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
        0 ≤ (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).E1 (d.j + 1) t := by
  intro lam hl t' hBJ hB hctrl t ht
  have hj := hst.one_le
  have hth := hst.thNonneg
  rw [lamDom_eq] at hl
  obtain ⟨htI, hthor, -, ht'tb, hxt⟩ := member_at d hst hC hl hBJ hB hctrl ht
  have ht' := window_of_bootB_J d hBJ
  have htimes := Bridge.stage_times_eq d.pd d.j
  have ht'su : t' ∈ Icc (su d).tin (su d).thor :=
    ⟨htimes.1 ▸ ht'.1, (htimes.2.2.2.1 ▸ ht'.2).trans hC.tb_le_thor⟩
  have hx := growth_solvesOn d hC ht'su
  have htt' : t ∈ Icc (su d).tin t' := ⟨hthor.1, by rw [famR_tIn] at ht; exact ht.2⟩
  have hlow := charts_of_bootB d hB ⟨htI.1, htt'.2⟩
  have htop : 0 < (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta
      ((Fin.last d.j).val + 1) t 1 := by
    rw [Bridge.familyReadout_zeta_eq d.W d.P d.N1 d.k lam htI (Fin.last d.j)]
    change 0 < Readings.zeta (su d).P ((su d).family d.pd.pr d.pd.th lam t) (Fin.last d.j) 1
    rw [hxt]
    exact lt_of_le_of_lt hth.z2 ((hx.mem t htt' (Fin.last d.j)).2.2 (by simp))
  have hch : ∀ a : Fin (d.j + 1), 0 <
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).zeta (a.val + 1) t 1 := by
    grind
  rw [E1_eq_ErelTilt d hst lam htI hch, hxt]
  have hass : ∀ s ∈ Icc (su d).tin t',
      ((recordOf d).gBoxes d.pd d.j).InAssumed ((su d).virtualGrowth d.pd.pr d.pd.th s) :=
    fun s hs ↦ growth_inAssumed d hst hC s ⟨hs.1, hs.2.trans ht'su.2⟩
  exact erelTilt_nonneg_of d hst ⟨hx, growth_tin d, hass⟩ t htt'

/-- The exact part of Step G for every member of the kick family, from standing and the stage
conclusions. -/
theorem goalExact_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j)) :
    ∀ lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)),
      ∀ t' : ℝ,
      GrowthExact d.W d.L d.P d.eps d.epsS d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
        (d.j + 1) t' :=
  growthExact_of_standing d hst hC (E1_nonneg_of_standing d hst hC)

end EOne

end AffineCore.Construction.StageAnalysis.GrowthExact
