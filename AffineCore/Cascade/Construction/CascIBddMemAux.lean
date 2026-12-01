/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.LevelDataAllOrders
import AffineCore.Cascade.Construction.AllOrderHypsOfAux
import AffineCore.Cascade.Framework.Operators
public import AffineCore.Cascade.Construction.CascIIIOmega2InAux
import AffineCore.Cascade.Construction.LevelStructureCascade

/-!
# Class bounds of every order for the levels

We supply the first input of `CascIBddAux.casc_i_bdd_of`: under the cascade lemma hypotheses every
level `j ≤ J` of the layer and its stream function lie in some class `YMem` with weight 1 at every
order `kk` (`casc_i_bdd_m_mem`). The proof takes the level data of a high enough order from
`LevelDataAllOrders.allOrders_datum'` and reads the bounds off the level invariants.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade
namespace casc_i_bdd_m_aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- A class bound for the unit weight scales is a class bound with weight 1 for the original frame.
-/
private theorem casc_i_bdd_m_ymem_frame (S : Scales) {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem (LevelDataAllOrders.ldoUnitWt S).toFrame (fun _ ↦ 1) A n φ) :
    YMem S.toFrame (fun _ ↦ 1) A n φ :=
  ⟨⟨h.smooth, h.periodic, h.bound⟩, h.suppA, h.vanish⟩

/-- For level data with unit weight and the level invariants at `j`, the temperature and vorticity
of level `j` lie in `YMem` with weight 1 at order `kk` when `kk + 2j + 1 ≤ rstar`. -/
private theorem casc_i_bdd_m_level_mem (C : LevelData) (Sc : AffineCore.CascadeClasses.Scales)
    (hS : C.S = LevelDataAllOrders.ldoUnitWt Sc) (Y : ℕ → Pair) (j kk : ℕ)
    (hOK : C.LevelOK Y j) (hkk : kk + 2 * j + 1 ≤ C.rstar) :
    (∃ A : ℝ, AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
        (AffineCore.Cascade.lvV Y j)) ∧
      ∃ A : ℝ, AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
        (AffineCore.Cascade.lvW Y j) := by
  have hV : YMem C.S.toFrame C.S.wt (C.ampV j kk) kk (Y j).1 := (hOK.memV kk hkk).toYMem
  have hW : YMem C.S.toFrame C.S.wt (C.ampV j kk) kk (Y j).2 := (hOK.memW kk hkk).toYMem
  rw [hS] at hV hW
  exact ⟨⟨_, (casc_i_bdd_m_ymem_frame Sc hV)⟩,
    ⟨_, (casc_i_bdd_m_ymem_frame Sc hW)⟩⟩

/-- The same for the stream function of level `j`, when `kinv` lies in the time class. -/
private theorem casc_i_bdd_m_psi_mem (C : LevelData) (Sc : AffineCore.CascadeClasses.Scales)
    (hS : C.S = LevelDataAllOrders.ldoUnitWt Sc) (L : AffineCore.Cascade.LayerCoeffs)
    (hN : L.N = C.S.N) (hσ : L.sigma = C.S.sigma) (Y : ℕ → Pair) (j kk : ℕ)
    (hOK : C.LevelOK Y j) (hkk : kk + 2 * j + 1 ≤ C.rstar) (kap : ℝ) (hkap : 0 ≤ kap)
    (hk : TMem C.D (fun _ ↦ 1) kap kk L.kinv) :
    ∃ A : ℝ, AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
      (AffineCore.Cascade.PsiLv L Y j) := by
  have hΨ : YMem C.S.toFrame C.S.wt (π / 2 * 2 ^ kk * kap * C.ampV j kk / (C.S.N * C.S.sigma)) kk
      (C.Psi L.kinv (Y j).2) := (C.psi_mem hk hkap (hOK.memW kk hkk)).toYMem
  rw [LevelStructureFacts.psiLv_eq C L hN hσ]
  revert hΨ
  rw [hS]
  exact fun hΨ ↦ ⟨_, (casc_i_bdd_m_ymem_frame Sc hΨ)⟩

/-- Under the cascade lemma hypotheses, every level `j ≤ J k m` and its stream function lie in
`YMem` with weight 1 at every order, with some amplitude. -/
theorem casc_i_bdd_m_mem (h52f : AffineCore.Cascade.ClassAlgebraStatement) :
    ∀ (W : StageWindows) (Lc : AffineCore.Cascade.CascadeLetters) (P : DesignParams)
      (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
      (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ)
      (LC : AffineCore.Cascade.LevelTableCoeffs) (rfrak : ℕ → ℝ)
      (L : AffineCore.Cascade.LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
      (Sc : AffineCore.CascadeClasses.Scales)
      (Y : ℕ → AffineCore.Cascade.LevelPair), W.Valid →
      AffineCore.Cascade.CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L
        Minv ah bh Sc Y →
      ∀ kk j : ℕ, j ≤ AffineCore.J k m →
        (∃ A : ℝ, AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
            (AffineCore.Cascade.lvV Y j)) ∧
          ∃ A : ℝ, AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk
            (AffineCore.Cascade.PsiLv L Y j) := by
  intro W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y hW h kk j hj
  obtain ⟨hbase, hSc, hpins, hY, hLS⟩ := casc_iii_o2in_aux.casc_iii_o2in_hyp_split h
  have H := LayerHypsOfAux.layerHyps_of hW hbase hSc hpins hY hLS
  obtain ⟨C, hS, hR, -, hOK, -, kap, Cbar, hm⟩ :=
    LevelDataAllOrders.allOrders_datum' h52f CRc H (AllOrderHypsOfAux.allOrderHyps_of hW hbase)
      (LayerHypsOfAux.levelEqs_h0 hLS) (LayerHypsOfAux.levelEqs_hsol hLS)
      (kk + 2 * AffineCore.J k m + 1) (by omega)
  have hkk : kk + 2 * j + 1 ≤ C.rstar := by rw [hR]; omega
  obtain ⟨-, -, -, -, -, -, hScN, hScσ, -⟩ := LayerHypsOfAux.scales_split hSc
  have hN : L.N = C.S.N := by rw [hS]; exact H.hN.trans hScN.symm
  have hσ : L.sigma = C.S.sigma := by rw [hS]; exact H.hsig.trans hScσ.symm
  exact ⟨(casc_i_bdd_m_level_mem C Sc hS Y j kk (hOK j hj) hkk).1,
    casc_i_bdd_m_psi_mem C Sc hS L hN hσ Y j kk (hOK j hj) hkk (kap kk) (hm.fl_kap kk)
      (hm.fl_kinv kk (by rw [hR]; omega))⟩

end casc_i_bdd_m_aux
end AffineCore.Construction.Cascade
