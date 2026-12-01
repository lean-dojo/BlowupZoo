/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.HitsSigns
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun

/-!
# The amplitude increases through growth

Helpers for the hit part of Step G: the positive amplitude `-Θ` of the newest layer is strictly
increasing on the growth window `[t_in, t_a]` of every member of the kick family. The family
readout's growth end is the stage's `t_a` (`famR_tA`) and its amplitude is the growth amplitude of
the stage (`famR_Pamp_eq_growthAmp`), so strict monotonicity follows from `a > 0` and `Ω < 0` along
the virtual growth.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthHit

open AffineCore AffineCore.Skeleton AffineCore.Skeleton.StageAux AffineCore.Leaves
open Protocol Protocol.StageSetup AffineCore.StageAnalysis GrowthRun

/-- The growth end of the family readout at stage `j + 1` is the stage's `t_a`. -/
theorem famR_tA (d : LeafData) (lam : ℝ) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1) = (su d).ta d.pd.pr d.pd.th := by
  rfl

/-- On the growth window, the newest amplitude of the family readout is the growth amplitude of the
stage. -/
theorem famR_Pamp_eq_growthAmp (d : LeafData)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t : ℝ}
    (ht : t ∈ Icc (su d).tin ((su d).ta d.pd.pr d.pd.th)) (htb : t ≤ Readout.tB d.pd d.j) :
    (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1) t =
      (su d).growthAmp d.pd.pr d.pd.th t := by
  have hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j :=
    ⟨(Bridge.stage_times_eq d.pd d.j).1.symm ▸ ht.1, htb⟩
  have hΘ := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam hw (Fin.last d.j)
  rw [Fin.val_last] at hΘ
  change -(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t =
      -((su d).virtualGrowth d.pd.pr d.pd.th t).Theta (Fin.last d.j)
  rw [hΘ]
  change -((su d).family d.pd.pr d.pd.th lam t).Theta (Fin.last d.j) = _
  rw [hC.family_eq_growth lam hl ht]

/-- The newest amplitude of the family readout is strictly increasing on `[t_in, t_a]` when `a > 0`
and `Ω < 0` along the virtual growth. -/
private theorem pamp_strictMonoOn_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    (ha : ∀ t ∈ Ioo (su d).tin ((su d).ta d.pd.pr d.pd.th),
      0 < Readings.acoef d.pd.pr.eta (su d).P t ((su d).virtualGrowth d.pd.pr d.pd.th t)
        (Fin.last d.j))
    (hOm : ∀ t ∈ Ioo (su d).tin ((su d).ta d.pd.pr d.pd.th),
      ((su d).virtualGrowth d.pd.pr d.pd.th t).Omega (Fin.last d.j) < 0)
    {lam : ℝ}
    (hl : lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)))
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)
      ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1))) :
    StrictMonoOn ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1))
      (Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1))) := by
  have hj := hst.one_le
  rw [lamDom_eq] at hl
  have hta : (su d).ta d.pd.pr d.pd.th ∈ Icc (su d).tin (su d).thor :=
    ⟨hC.ta_mem.1.le, by
      have h := (window_of_bootB_J d hBJ).2
      rw [famR_tA] at h
      exact ((Bridge.stage_times_eq d.pd d.j).2.2.2.1 ▸ h).trans hC.tb_le_thor⟩
  have htatb : (su d).ta d.pd.pr d.pd.th ≤ Readout.tB d.pd d.j := by
    have h := (window_of_bootB_J d hBJ).2; rw [famR_tA] at h; exact h
  have hmono := strictMonoOn_growthAmp d.pd.pr d.pd.th (su d) (growth_solvesOn d hC hta) ha hOm
  rw [famR_tIn, famR_tA]
  intro a ha' b hb' hab
  rw [famR_Pamp_eq_growthAmp d hC hl ha' (ha'.2.trans htatb),
      famR_Pamp_eq_growthAmp d hC hl hb' (hb'.2.trans htatb)]
  exact hmono ha' hb' hab

/-- The newest amplitude of the family readout is strictly increasing on `[t_in, t_a]`, from
standing and the stage conclusions. -/
theorem goalHit_strictMono_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ}
    (hl : lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)))
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1)
      ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1))) :
    StrictMonoOn ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1))
      (Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1))
        ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tA (d.j + 1))) := by
  have hta : (su d).ta d.pd.pr d.pd.th ∈ Icc (su d).tin (su d).thor :=
    ⟨hC.ta_mem.1.le, by
      have h := (window_of_bootB_J d hBJ).2
      rw [famR_tA] at h
      exact ((Bridge.stage_times_eq d.pd d.j).2.2.2.1 ▸ h).trans hC.tb_le_thor⟩
  have hW := growth_windows d hst hC hta
  have hsg := top_neg_along_growth d hst hC hta
  exact pamp_strictMonoOn_of_standing d hst hC
    (fun t ht ↦ (RecoverGTop.aLoG_pos d hst hst.hCdef).trans_le
      (hW.acoef_lo t (Ioo_subset_Icc_self ht)))
    (fun t ht ↦ (hsg t (Ioo_subset_Icc_self ht)).2) hl hBJ

/-- Strict increase up to any time `t'` where the bootstrap boxes and the growth control hold. -/
theorem pamp_strictMonoOn_of_control (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ}
    (hl : lam ∈ Icc (0 : ℝ) ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)))
    {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t) :
    StrictMonoOn ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1))
      (Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') := by
  have hj := hst.one_le
  have hl0 := hl
  rw [lamDom_eq] at hl
  have ht' := window_of_bootB_J d hBJ
  have htimes := Bridge.stage_times_eq d.pd d.j
  have hctrl' : ∀ s ∈ Icc (Readout.tIn d.pd d.j) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot s =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j s := by
    intro s hs; exact hctrl s (by rw [famR_tIn, ← htimes.1]; exact hs)
  have heq := family_eqOn_virtualGrowth_of_control d hst hC hl ht' hB hctrl'
  have ht'su : t' ∈ Icc (su d).tin (su d).thor :=
    ⟨htimes.1 ▸ ht'.1, (htimes.2.2.2.1 ▸ ht'.2).trans hC.tb_le_thor⟩
  have hW := growth_windows d hst hC ht'su
  have hsg := top_neg_along_growth d hst hC ht'su
  have hmono := strictMonoOn_growthAmp d.pd.pr d.pd.th (su d) (growth_solvesOn d hC ht'su)
    (fun t ht ↦ (RecoverGTop.aLoG_pos d hst hst.hCdef).trans_le
      (hW.acoef_lo t (Ioo_subset_Icc_self ht)))
    (fun t ht ↦ (hsg t (Ioo_subset_Icc_self ht)).2)
  have hP : ∀ t ∈ Icc (su d).tin t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Pamp (d.j + 1) t =
      (su d).growthAmp d.pd.pr d.pd.th t := by
    intro t ht
    have hw : Readout.tIn d.pd d.j ≤ t ∧ t ≤ Readout.tB d.pd d.j :=
      ⟨htimes.1.symm ▸ ht.1, ht.2.trans ht'.2⟩
    have hΘ := Bridge.familyReadout_Theta_eq d.W d.P d.N1 d.k lam hw (Fin.last d.j)
    rw [Fin.val_last] at hΘ
    change -(familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Theta (d.j + 1) t =
        -((su d).virtualGrowth d.pd.pr d.pd.th t).Theta (Fin.last d.j)
    rw [hΘ]
    change -((su d).family d.pd.pr d.pd.th lam t).Theta (Fin.last d.j) = _
    rw [heq ht]
  rw [famR_tIn]
  intro a ha b hb hab
  rw [hP a ha, hP b hb]
  exact hmono ha hb hab

end AffineCore.Construction.StageAnalysis.GrowthHit
