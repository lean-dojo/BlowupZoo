/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Induction
import AffineCore.Cascade.Framework.Operators
public import AffineCore.Cascade.Construction.ParityCalculus
import AffineCore.Cascade.Construction.LevelStructureParity
import AffineCore.Cascade.Construction.LevelStructureFlatCore
import AffineCore.Cascade.Construction.LevelStructureTrunc

/-!
# Proposition 5.7 (ii) for the framework cascade

We prove Proposition 5.7 (ii) for the levels of framework level data (`levelStructure_of_cascade`):
the parity leaves give the level parities of part A of Lemma 5.6, and the flatness at the planting
time follows from vanishing of all iterated derivatives before planting.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The statement's stream function of level `j` is the framework's `C.Psi kinv` of its vorticity,
when `N` and `σ` match. -/
theorem psiLv_eq (C : LevelData) (L : AffineCore.Cascade.LayerCoeffs)
    (hN : L.N = C.S.N) (hσ : L.sigma = C.S.sigma) (G : ℕ → Pair) (j : ℕ) :
    AffineCore.Cascade.PsiLv L G j = C.Psi L.kinv (G j).2 := by
  funext x
  simp only [AffineCore.Cascade.PsiLv, AffineCore.Cascade.Psi, AffineCore.Cascade.lvW,
    LevelGeom.Psi, hN, hσ]

/-- The cascade levels of level data with the parity leaves have the level parities `LevPar` at
every level. -/
private theorem levPar_of_isCascade (C : LevelData) (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta)
    (hpω : C.ParityLeafOmega) (Y : ℕ → Pair) (hF : C.IsCascade Y) (n : ℕ) :
    ParityCalculus.LevPar Y n := by
  intro j _
  have h := parityOK_level C hZp hpθ hpω Y hF j
  have hu := lsign_cases j
  exact ⟨⟨h.sV, h.aV, h.pV, ParityCalculus.unit_neg_56A hu, hu⟩,
    ⟨h.sW, h.aW, h.pW, ParityCalculus.unit_neg_56A hu, hu⟩⟩

/-- A function whose iterated derivatives all vanish up to the planting time is flat there. -/
private theorem flatAtTin_of_iter_eq_zero (C : LevelData) (φ : P3 → ℝ)
    (h : ∀ (w : List Ltr) (x : P3), x.1 ≤ C.D.tin → iter w φ x = 0) :
    AffineCore.Cascade.FlatAtTin C.D φ := by
  intro w x hx
  exact h _ x (le_of_eq hx)

/-- Proposition 5.7 (ii) for the truncated cascade of level data with the three leaves and parity
leaves, when `N`, `σ` match, `kinv` lies in the time class, `2(2J + 4) + 1 ≤ rstar` and the
statement's correction agrees with the framework's. -/
theorem levelStructure_of_cascade (C : LevelData) (L : AffineCore.Cascade.LayerCoeffs) (J : ℕ)
    (Y : ℕ → Pair) (hF : C.IsCascade Y)
    (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    (hZp : C.ParityLeafZ) (hpθ : C.ParityLeafTheta) (hpω : C.ParityLeafOmega)
    (hN : L.N = C.S.N) (hσ : L.sigma = C.S.sigma)
    (kap : ℝ) (hkap : 0 ≤ kap) (hk : TMem C.D (fun _ ↦ 1) kap 0 L.kinv)
    (hJ : 2 * (2 * J + 4) + 1 ≤ C.rstar)
    (hcZ : ∀ q : ℕ, AffineCore.Cascade.calZ L (AffineCore.Cascade.truncLv Y (J + 1)) q
      = C.calZ (trunc Y (J + 1)) q)
    (hSθ : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * J + 4 →
      EqOn (AffineCore.Cascade.Stheta L (AffineCore.Cascade.truncLv Y (J + 1)) n)
        (C.Stheta (trunc Y (J + 1)) n) C.D.slab)
    (hSω : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * J + 4 →
      EqOn (AffineCore.Cascade.Stomega L (AffineCore.Cascade.truncLv Y (J + 1)) n)
        (C.Stomega (trunc Y (J + 1)) n) C.D.slab)
    (hZq : ∀ q : ℕ, q ≤ J + 2 →
      AffineCore.Cascade.FlatAtTin C.D
        (AffineCore.Cascade.Zq L (AffineCore.Cascade.truncLv Y (J + 1)) q)) :
    AffineCore.Cascade.LevelStructure C.D L J (AffineCore.Cascade.truncLv Y (J + 1)) := by
  have hP : ∀ n, ParityCalculus.LevPar (AffineCore.Cascade.truncLv Y (J + 1)) n :=
    fun n ↦ ParityCalculus.levPar_trunc_56A (levPar_of_isCascade C hZp hpθ hpω Y hF (J + 1)) n
  have eY : ∀ j, j ≤ J → AffineCore.Cascade.truncLv Y (J + 1) j = Y j :=
    fun j hj ↦ trunc_of_lt (by omega)
  have eV : ∀ j, j ≤ J →
      AffineCore.Cascade.lvV (AffineCore.Cascade.truncLv Y (J + 1)) j = (Y j).1 :=
    fun j hj ↦ by simp only [AffineCore.Cascade.lvV, eY j hj]
  have eW : ∀ j, j ≤ J →
      AffineCore.Cascade.lvW (AffineCore.Cascade.truncLv Y (J + 1)) j = (Y j).2 :=
    fun j hj ↦ by simp only [AffineCore.Cascade.lvW, eY j hj]
  have eΨ : ∀ j, j ≤ J →
      AffineCore.Cascade.PsiLv L (AffineCore.Cascade.truncLv Y (J + 1)) j = C.Psi L.kinv (Y j).2 :=
    fun j hj ↦ by rw [psiLv_eq C L hN hσ, eY j hj]
  have hsl : ∀ x : P3, x.1 = C.D.tin → x ∈ C.D.slab := fun x hx ↦
    ⟨by rw [hx]; exact C.D.t0_lt_tin, by rw [hx]; exact C.D.tin_lt_Tstar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    exact ⟨ParityCalculus.toBi_56A (hP (j + 1) j (Nat.lt_succ_self j)).1,
      ParityCalculus.toBi_56A (hP (j + 1) j (Nat.lt_succ_self j)).2,
      ParityCalculus.toBi_56A (ParityCalculus.psiLv_par_56A L (hP (j + 1)) (Nat.lt_succ_self j))⟩
  · intro q _
    exact ParityCalculus.toBi_56A (ParityCalculus.zq_par_56A L (hP (q + 1)))
  · intro q hq1 _
    exact ParityCalculus.toBi_56A (ParityCalculus.calZ_par_56A L (hP q) hq1)
  · intro n hn1 _
    exact ⟨ParityCalculus.toBi_56A (ParityCalculus.stheta_par_56A L (hP n) hn1),
      ParityCalculus.toBi_56A (ParityCalculus.stomega_par_56A L (hP n) hn1)⟩
  · intro n hn1 _
    refine ⟨fun he x _ ↦ ?_, fun ho x _ ↦ ?_⟩
    · have p := ParityCalculus.stheta_par_56A L (hP n) hn1
      have hs := p.sPar
      rw [Cascade.epsSign, he.neg_one_pow] at hs
      exact sOdd_smean_eq_zero hs p.per x
    · have p := ParityCalculus.stomega_par_56A L (hP n) hn1
      have hs := p.sPar
      rw [Cascade.epsSign, ho.neg_one_pow] at hs
      exact sOdd_smean_eq_zero hs p.per x
  · intro j hj x hx
    rw [eV j hj, eW j hj, eΨ j hj]
    exact ⟨(smean_level_eq_zero C hZ hθ hω Y hF j (by omega) x hx).1,
      (smean_level_eq_zero C hZ hθ hω Y hF j (by omega) x hx).2,
      smean_psi_eq_zero C hZ hθ hω Y hF L.kinv kap 0 j hk hkap (by omega) x hx⟩
  · intro j hj
    rw [eV j hj, eW j hj, eΨ j hj]
    exact ⟨flatAtTin_of_iter_eq_zero C _
        (fun w x hx ↦ (iter_level_eq_zero_of_le_tin C hZ hθ hω Y hF j (by omega) w x hx).1),
      flatAtTin_of_iter_eq_zero C _
        (fun w x hx ↦ (iter_level_eq_zero_of_le_tin C hZ hθ hω Y hF j (by omega) w x hx).2),
      flatAtTin_of_iter_eq_zero C _
        (iter_psi_eq_zero_of_le_tin C hZ hθ hω Y hF L.kinv kap 0 j hk hkap (by omega))⟩
  · intro q hq
    refine ⟨hZq q hq, fun hq1 ↦ ?_⟩
    rw [hcZ q]
    exact flatAtTin_of_iter_eq_zero C _
      (iter_calZ_trunc_eq_zero_of_le_tin C hZ hθ hω Y hF (J + 1) q hq1 (by omega))
  · intro n hn1 hn
    refine ⟨fun w x hx ↦ ?_, fun w x hx ↦ ?_⟩
    · rw [ iter_congr C.D.isOpen_slab (hSθ n hn1 hn) _ (hsl x hx)]
      exact iter_Stheta_trunc_eq_zero_of_le_tin C hZ hθ hω Y hF (J + 1) n hn1 (by omega) _ x
        (le_of_eq hx)
    · rw [ iter_congr C.D.isOpen_slab (hSω n hn1 hn) _ (hsl x hx)]
      exact iter_Stomega_trunc_eq_zero_of_le_tin C hZ hθ hω Y hF (J + 1) n hn1 (by omega) _ x
        (le_of_eq hx)
  · intro j hj1 hj
    rw [eV j hj, eW j hj, eΨ j hj]
    exact ⟨(flatCore_level C hZ hθ hω Y hF j hj1 (by omega)).1,
      (flatCore_level C hZ hθ hω Y hF j hj1 (by omega)).2,
      flatCore_psi C hZ hθ hω Y hF L.kinv j hj1 (by omega)⟩
  · rw [eV 0 (Nat.zero_le J), eW 0 (Nat.zero_le J), eΨ 0 (Nat.zero_le J)]
    exact ⟨fun x hx y hy ht hs hxa hya ↦
        (innerIndep_level C hZ hθ hω Y hF 0 (by omega) x hx y ht hs hxa hya).1,
      fun x hx y hy ht hs hxa hya ↦
        (innerIndep_level C hZ hθ hω Y hF 0 (by omega) x hx y ht hs hxa hya).2,
      fun x hx y hy ht hs hxa hya ↦
        innerIndep_psi C hZ hθ hω Y hF L.kinv kap 0 0 hk hkap (by omega) x hx y ht
          hs hxa hya⟩
  · intro q hq1 hq
    rw [hcZ q]
    exact flatCore_calZ_trunc C hZ hθ hω Y hF (J + 1) q hq1 (by omega)
  · intro n hn1 hn
    exact ⟨fun x hs hx ↦ by
        rw [hSθ n hn1 hn hs]
        exact flatCore_Stheta_trunc C hZ hθ hω Y hF (J + 1) n hn1 (by omega) x hs hx,
      fun x hs hx ↦ by
        rw [hSω n hn1 hn hs]
        exact flatCore_Stomega_trunc C hZ hθ hω Y hF (J + 1) n hn1 (by omega) x hs hx⟩

end LevelStructureFacts
end AffineCore.Construction.Cascade
