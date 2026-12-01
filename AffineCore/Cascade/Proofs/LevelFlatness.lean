/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.ClassesOps

public import AffineCore.Cascade.Statement.Structure
import AffineCore.Cascade.Construction.FlatCoreCalculus

/-!
# Lemma 5.6 (B): the higher levels vanish on the core

In the level setting, every level `n ≥ 1` of a layer, its stream function, its corrector `calZ` and
its sources vanish on the flat core `|a| < ℓ/2` (`FlatCore`), and every level and source is flat to
all orders at the planting time (`FlatAtTin`) (`LevelFlatnessStatement.proof`). So on the core a
layer is its level zero term, which Lemma 2.4 makes exactly linear.
-/

public section

noncomputable section

namespace AffineCore.Cascade


open AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.FlatCoreCalculus

/-- Lemma 5.6 (B). Under `LevelSetting`, for `n ≥ 1` the levels, stream functions, correctors and
sources vanish on the flat core and the sources and correctors are flat at the planting time, and
the levels of every order are flat at the planting time. -/
theorem LevelFlatnessStatement.proof : LevelFlatnessStatement := by
  intro D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y hLS
  obtain ⟨hData, hEqs, -⟩ := hLS
  obtain ⟨-, -, -, -, -, -, -, -, -, hah, hbh, -, -, -, -, hearly, -,
      -, -, -, -, -, hf1, -⟩ := hData
  obtain ⟨hV0, hW0, hsol⟩ := hEqs
  have eV0 : Early D.tin (lvV Y 0) := by
    rw [hV0]; exact l56B_prod_early (fun t ht ↦ (hearly t ht).1) F f
  have eW0 : Early D.tin (lvW Y 0) := by
    rw [hW0]; exact l56B_prod_early (fun t ht ↦ (hearly t ht).2) F f
  have iV0 : InnerIndep D (lvV Y 0) := by rw [hV0]; exact l56B_prod_ind PΘ F hf1
  have iW0 : InnerIndep D (lvW Y 0) := by rw [hW0]; exact l56B_prod_ind PΩ F hf1
  have flatY := l56B_levels_flat (L := L) hah hbh hsol iV0 iW0
  have eYt : ∀ j, Early D.tin (lvV (truncLv Y (J + 1)) j) ∧
      Early D.tin (lvW (truncLv Y (J + 1)) j) := by
    intro j
    rcases le_or_gt j J with hj | hj
    · obtain ⟨e1, e2⟩ := l56B_trunc_of_le (Y := Y) hj
      rw [e1, e2]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact ⟨eV0, eW0⟩
      · exact l56B_early_of_solves (hsol j hpos hj)
    · obtain ⟨e1, e2⟩ := l56B_trunc_of_gt (Y := Y) hj
      rw [e1, e2]
      exact ⟨Early.zero D.tin, Early.zero D.tin⟩
  have iV0t : InnerIndep D (lvV (truncLv Y (J + 1)) 0) := by
    rw [(l56B_trunc_of_le (Y := Y) (Nat.zero_le J)).1]; exact iV0
  have iW0t : InnerIndep D (lvW (truncLv Y (J + 1)) 0) := by
    rw [(l56B_trunc_of_le (Y := Y) (Nat.zero_le J)).2]; exact iW0
  have fYt : ∀ j, 1 ≤ j → FlatCore D (lvV (truncLv Y (J + 1)) j) ∧
      FlatCore D (lvW (truncLv Y (J + 1)) j) := by
    intro j hj
    rcases le_or_gt j J with hjJ | hjJ
    · obtain ⟨e1, e2⟩ := l56B_trunc_of_le (Y := Y) hjJ
      rw [e1, e2]; exact flatY j hj hjJ
    · obtain ⟨e1, e2⟩ := l56B_trunc_of_gt (Y := Y) hjJ
      rw [e1, e2]; exact ⟨FlatCore.zero D, FlatCore.zero D⟩
  have hH : ∀ n j, j < n → L56BHyp D L (truncLv Y (J + 1)) j :=
    fun n ↦ l56B_hyp_all L iV0t iW0t n (fun j hj _ ↦ fYt j hj)
  obtain ⟨eΨ, -, eZq, ecZ, eSθ, eSω, eSωt⟩ := l56B_early_objects L eYt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hSθ, hSω, hSωt, hcZ⟩ := l56B_fc_sources L hn (hH n)
    exact ⟨(fYt n hn).1, (fYt n hn).2, l56B_fc_Psi L (fYt n hn).2, hcZ, hSθ, hSω, hSωt,
      (eSθ n).flatAtTin, (eSω n).flatAtTin, (eSωt n).flatAtTin, (ecZ n).flatAtTin⟩
  · intro n
    exact ⟨(eYt n).1.flatAtTin, (eYt n).2.flatAtTin, (eΨ n).flatAtTin, (eZq n).flatAtTin⟩
  · exact ((eV0.dd _).add (((l56B_early_Psi L eW0).dd _).mul_right _)).flatAtTin
  · exact ((((((l56B_early_Psi L eW0).dd _).dd _).mul_right _).dd _).sub
      ((eV0.dd _).mul_right _)).flatAtTin

end AffineCore.Cascade
