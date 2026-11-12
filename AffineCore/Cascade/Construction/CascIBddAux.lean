/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Cascade.Construction.CascIBddUptoAux

/-!
# The boundedness part of the cascade lemma, assembled

`casc_i_bdd_of` proves `cascadeLemma_i_bdd_closed`, the finiteness of every space-time `C^k` norm of
the layer temperature and stream function, from two inputs: every level and its stream function lie
in some class `YMem` at every order, and lifts of class members have finite norms on the window
(Lemma 5.8 (b) for a hatted frame). A finite sum of class members is a class member
(`casc_i_bdd_sum_sharp_one`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal

namespace AffineCore.Construction.Cascade.CascIBddAux

open AffineCore AffineCore.Cascade AffineCore.Construction.Cascade.CascIBddUptoAux

/-- A finite sum of functions in `YMem` with weight 1 lies in `YMem` with some amplitude. -/
private theorem casc_i_bdd_sum_sharp_one {D : CascadeClasses.Frame} {n J : ℕ}
    {f : ℕ → CascadeClasses.P3 → ℝ} {A : ℕ → ℝ}
    (h : ∀ j, j ≤ J → CascadeClasses.YMem D (fun _ ↦ 1) (A j) n (f j)) :
    ∃ B : ℝ, 0 ≤ B ∧ CascadeClasses.YMem D (fun _ ↦ 1) B n
      (fun z ↦ ∑ j ∈ Finset.range (J + 1), f j z) := by
  have hA : ∀ j ∈ Finset.range (J + 1), 0 ≤ A j := fun j hj ↦
    (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).amp_nonneg D.weight_one
  have hs := AffineCore.CascadeClasses.YMem.sum (Finset.range (J + 1)) A f
    (fun _ _ ↦ zero_le_one) hA
    (fun j hj ↦ (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
  exact ⟨_, Finset.sum_nonneg hA, hs⟩

/-- The boundedness part of the cascade lemma, given class bounds of all orders for the levels and
their stream functions and finite norms of lifts through a hatted frame. -/
theorem casc_i_bdd_of
    (hMem : ∀ (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
      (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
      (Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ)
      (L : LayerCoeffs)
      (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair),
      W.Valid →
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y →
        ∀ kk j : ℕ, j ≤ J k m →
          (∃ A : ℝ, CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk (lvV Y j)) ∧
          (∃ A : ℝ, CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) A kk (PsiLv L Y j)))
    (hComp : ∀ (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
      (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
      (Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ)
      (L : LayerCoeffs)
      (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair),
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y →
        ∃ M Mi : ℝ → Mat2,
          HattedFrameAt P N1 k S m M Mi ∧
          ∀ (kk : ℕ) (Bg : ℝ) (G : CascadeClasses.P3 → ℝ), 0 ≤ Bg →
            CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) Bg kk G →
              ∃ c : ℝ, Planar.cnormST (S.Iwin m) kk (fun t x ↦ CascadeClasses.natural (N P N1 m)
                (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi G (t, x)) ≤ ENNReal.ofReal c) :
    cascadeLemma_i_bdd_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
  intro N1 k S hStd _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hhyp
  have hmem := hMem W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb _ _ L Minv ah bh Sc Y
    hStd.skel.valid hhyp
  obtain ⟨M, Mi, hHat, hcomp⟩ :=
    hComp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb _ _ L Minv ah bh Sc Y hhyp
  obtain ⟨-, -, -, -, -, htin, hagree⟩ := casc_i_bdd_data hhyp hHat
  intro kk
  classical
  choose Aθ hAθ using fun j (hj : j ≤ J k m) ↦ (hmem kk j hj).1
  choose Aψ hAψ using fun j (hj : j ≤ J k m) ↦ (hmem kk j hj).2
  obtain ⟨Bθ, hBθ, hsumθ⟩ := casc_i_bdd_sum_sharp_one (D := Sc.toFrame) (n := kk) (J := J k m)
    (A := fun j ↦ if h : j ≤ J k m then Aθ j h else 0) (f := lvV Y)
    (fun j hj ↦ by rw [dite_eq_left hj]; exact hAθ j hj)
  obtain ⟨Bψ, hBψ, hsumψ⟩ := casc_i_bdd_sum_sharp_one (D := Sc.toFrame) (n := kk) (J := J k m)
    (A := fun j ↦ if h : j ≤ J k m then Aψ j h else 0) (f := PsiLv L Y)
    (fun j hj ↦ by rw [dite_eq_left hj]; exact hAψ j hj)
  obtain ⟨cθ, bθ⟩ := hcomp kk Bθ _ hBθ hsumθ
  obtain ⟨cψ, bψ⟩ := hcomp kk Bψ _ hBψ hsumψ
  refine ⟨?_, ?_⟩
  · change Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m)
      (S.Minv m) (Fields.sumUpTo (J k m) (lvV Y)) (t, x)) < ⊤
    exact casc_i_bdd_finite htin hagree hsumθ bθ
  · change Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m)
      (S.Minv m) (Fields.sumUpTo (J k m) (PsiLv L Y)) (t, x)) < ⊤
    exact casc_i_bdd_finite htin hagree hsumψ bψ

end AffineCore.Construction.Cascade.CascIBddAux
