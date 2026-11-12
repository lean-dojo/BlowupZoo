/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Prop57iiParityAux

public import AffineCore.Cascade.Construction.Prop57iiSettingAux
import AffineCore.Cascade.Construction.Prop57iiLegitAux
import AffineCore.Cascade.Construction.LevelFamilyAux

/-!
# The cascade levels solve the level equations

For the existence part of Proposition 5.7, the levels of framework level data are shown to solve the
statement's forced systems (`prop_5_7_ii_levels_solvesForced`), so that the cascade is a level
family in the sense of `LevelFamilyOK` (`levelFamilyOK_levels`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- Each cascade level `n ≥ 1` with `2n + 1 ≤ rstar` solves the statement's forced system with
forcing `fPair L C.levels n`, when the sources of the level data are the builders of `L` and the
amplitude matrix is `ampOp ah bh`. -/
private theorem prop_5_7_ii_levels_solvesForced (C : LevelData) (L : AffineCore.Cascade.LayerCoeffs)
    (ah bh : ℝ → ℝ) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta) (hpω : C.ParityLeafOmega)
    (hBθ : C.Stheta = Construction.Cascade.Stheta C.S (Decomp.fieldsOf L))
    (hBω : C.Stomega = Construction.Cascade.Stomega C.S (Decomp.fieldsOf L))
    (hagree : Decomp.CoeffsAgree C.D C.S L (Decomp.fieldsOf L)) (hreg : Decomp.CoeffsRegular C.D L)
    (hA : ∀ t ∈ C.D.cdom, C.Acoef t = AffineCore.Cascade.ampOp (ah t) (bh t))
    (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * n + 1 ≤ C.rstar) :
    AffineCore.Cascade.SolvesForced C.D ah bh (AffineCore.Cascade.fPair L C.levels n)
      (AffineCore.Cascade.yPair C.levels n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hF := C.levels_isCascade
  obtain ⟨hkS, -, hrest⟩ := hreg
  have hreg' :=
    familyRegular_trunc C hZ hθ hω hZp hpθ hpω C.levels hF (m + 1) (by omega)
  have heq : ∀ j < m + 1, trunc C.levels (m + 1) j = C.levels j := fun j hj ↦ trunc_of_lt hj
  have hΘ : ∀ x ∈ C.D.slab, AffineCore.Cascade.Stheta L C.levels (m + 1) x
      = Construction.Cascade.Stheta C.S (Decomp.fieldsOf L) C.levels (m + 1) x := by
    intro x hx
    have := LevelSourcesAux.Stheta_eqOn hagree hkS hreg' (m + 1) hx
    rwa [LevelFamilyAux.lf_st_Stheta_congr L (Nat.succ_pos m) heq,
      LevelFamilyAux.lf_Stheta_congr C.S (Decomp.fieldsOf L) (Nat.succ_pos m) heq] at this
  have hΩ : ∀ x ∈ C.D.slab, AffineCore.Cascade.Stomega L C.levels (m + 1) x
      = Construction.Cascade.Stomega C.S (Decomp.fieldsOf L) C.levels (m + 1) x := by
    intro x hx
    have := LevelSourcesAux.Stomega_eqOn hagree hkS (fun k ↦ (hrest k).1)
      (fun k l ↦ (hrest k).2.2.2 l) hreg' (Nat.succ_pos m) hx
    rwa [LevelFamilyAux.lf_st_Stomega_congr L (Nat.succ_pos m) heq,
      LevelFamilyAux.lf_Stomega_congr C.S (Decomp.fieldsOf L) (Nat.succ_pos m) heq] at this
  have hfa := LevelFamilyAux.lf_forcing_agree C.toLevelGeom hBθ hBω hΘ hΩ
  have hfc : C.forcing C.levels (m + 1) = C.forcing (trunc C.levels (m + 1)) (m + 1) :=
    LevelFamilyAux.lf_forcing_congr C.toLevelGeom hBθ hBω (Nat.succ_pos m)
      (fun j hj ↦ (heq j hj).symm)
  refine ⟨fun s a t ht ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx : ((t, s, a) : P3) ∈ C.D.slab := ht
    have hd := level_succ_hasDerivAt C hZ hθ hω C.levels hF m hn (t, s, a) hx
    have ev : AffineCore.Cascade.ampOp (ah t) (bh t)
          (AffineCore.Cascade.yPair C.levels (m + 1) (t, s, a))
        + AffineCore.Cascade.fPair L C.levels (m + 1) (t, s, a)
        = C.Acoef t (pairOf (C.levels (m + 1)).1 (C.levels (m + 1)).2 (t, s, a))
          + C.forcing (trunc C.levels (m + 1)) (m + 1) (t, s, a) := by
      rw [← hA t ht, hfa _ hx, hfc]
      rfl
    rw [ev]
    exact hd
  · have h := level_eq_zero_of_le_tin C hZ hθ hω C.levels hF (m + 1) hn x hx
    simp [AffineCore.Cascade.yPair, AffineCore.Cascade.lvV, AffineCore.Cascade.lvW, h.1, h.2]
  · rw [LevelFamilyAux.lf_yPair_eq_pairOf, show AffineCore.Cascade.lvV C.levels (m + 1)
      = (C.levels (m + 1)).1 from rfl, show AffineCore.Cascade.lvW C.levels (m + 1)
      = (C.levels (m + 1)).2 from rfl, level_succ_eq_duhamel C C.levels hF m]
    simp [pairOf, cutT_of_ge _ hx]

/-- The cascade levels form a level family `LevelFamilyOK` up to `J`, when level zero is
`PΘ(t) F(s) f(a / ℓ)` and `PΩ(t) F(s) f(a / ℓ)` and the sources are the builders of `L`. -/
theorem levelFamilyOK_levels (C : LevelData) (L : AffineCore.Cascade.LayerCoeffs)
    (ah bh PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ)
    (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta) (hpω : C.ParityLeafOmega)
    (hBθ : C.Stheta = Construction.Cascade.Stheta C.S (Decomp.fieldsOf L))
    (hBω : C.Stomega = Construction.Cascade.Stomega C.S (Decomp.fieldsOf L))
    (hagree : Decomp.CoeffsAgree C.D C.S L (Decomp.fieldsOf L)) (hreg : Decomp.CoeffsRegular C.D L)
    (hA : ∀ t ∈ C.D.cdom, C.Acoef t = AffineCore.Cascade.ampOp (ah t) (bh t))
    (hV0 : C.V0 = fun z ↦ PΘ z.1 * F z.2.1 * AffineCore.Cascade.gLift C.D.ell f z)
    (hW0 : C.W0 = fun z ↦ PΩ z.1 * F z.2.1 * AffineCore.Cascade.gLift C.D.ell f z)
    (J : ℕ) (hJ : 2 * J + 1 ≤ C.rstar) :
    AffineCore.Cascade.LevelFamilyOK C.D L PΘ PΩ F f ah bh J C.levels := by
  have hF := C.levels_isCascade
  refine ⟨⟨?_, ?_, fun n hn1 hn ↦ ?_⟩, fun n hn ↦ ?_⟩
  · change (C.levels 0).1 = _
    rw [hF.zero]
    exact hV0
  · change (C.levels 0).2 = _
    rw [hF.zero]
    exact hW0
  · exact prop_5_7_ii_levels_solvesForced C L ah bh hZ hθ hω hZp hpθ hpω hBθ hBω hagree hreg hA n
      hn1 (by omega)
  · have hl := C.levelOK_all hZ hθ hω hF n
    have hp := parityOK_level C hZp hpθ hpω C.levels hF n
    exact ⟨(hl.memV 0 (by omega)).smooth, (hl.memW 0 (by omega)).smooth, hp.pV, hp.pW⟩

end LevelStructureFacts
end AffineCore.Construction.Cascade
