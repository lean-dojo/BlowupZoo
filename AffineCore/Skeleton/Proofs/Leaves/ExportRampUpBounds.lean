/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToWramp
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesC
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Exporting the ramp-up bounds

We prove `ExportRampUpBoundsStatement`, the export leaf that gives the ramp-up bounds of Lemma S
(`RampUpBoundsUpTo`) up to the landing time of stage `j + 1`.
-/

public section

namespace AffineCore.Leaves

open Set Skeleton.StageAux StageAnalysis

/-- After a generic stage has run, the ramp-up bounds of Lemma S hold up to its landing time. -/
theorem ExportRampUpBoundsStatement.proof : ExportRampUpBoundsStatement := by
  intro d hst hCS hC hT _ hidxB hF
  obtain ⟨hm, lv, lo, up, hfal, sel⟩ := CloseInstancesC.instances_top d hst hCS hC hT hidxB
  obtain ⟨hΓ, ht'A⟩ := hT.ramp_done_new
  obtain ⟨-, h2, h3, -⟩ := hT.times_new
  have ht'B : d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤ d.S.tB (d.j + 1) :=
    ht'A.trans (h2.trans h3).le
  have htin' : d.S.tIn (d.j + 1) ≤ d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ := by cas
  have hG := lo.stepG _ sel.lam_mem (d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹)
  have hBJ := sel.bootBJ _ ⟨htin', ht'B⟩
  have hBf := sel.bootB_fam _ ht'B
  have hctl := fun t (ht : t ∈ Icc (d.S.tIn (d.j + 1))
      (d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹)) ↦
    sel.control_fam t ⟨ht.1, ht.2.trans ht'A⟩
  have hTopR := hG.2.2.2.2.2.2.2.2.1 hm hBJ sel.hypH_fam hBf hctl
  have hTrackR := hG.2.2.2.2.2.2.2.1 hm hBJ sel.hypH_fam hBf hctl
  refine GenUpToWramp.ramp_continue d hst hC hT ?_ ?_ hF.ramp
  · intro t ht
    have htW : t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)) := ⟨ht.1, ht.2.trans ht'B⟩
    have h := hTopR t ht
    rw [FamilyAtLam.atLam_Theta_eq hfal htW (by omega) le_rfl,
      FamilyAtLam.atLam_Omega_eq hfal htW (by omega) le_rfl,
      FamilyAtLam.atLam_Pamp_eq hfal htW (by omega) le_rfl] at h
    exact h
  · intro t ht
    have htW : t ∈ Icc (d.S.tIn (d.j + 1)) (d.S.tB (d.j + 1)) := ⟨ht.1, ht.2.trans ht'B⟩
    have h := (hTrackR t ht).2.1
    rw [CloseInstancesC.atLam_acoef_eq hfal htW (by omega) le_rfl,
      CloseInstancesC.atLam_slope_eq hfal htW (by omega) le_rfl] at h
    exact h

end AffineCore.Leaves
