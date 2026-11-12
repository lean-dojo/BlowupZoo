/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

public import EulerBlowup.Evolution.RecipeRegR.Velocity

/-!
# Regularity of the swirl force

The four terms of the swirl force, the quadratic, Taylor, frozen and transport terms, stay in the
regularity package with size and Lipschitz bounds, and so does their sum (`reg_FtG_pkg`,
`reg_FtG_size`, `reg_FtG_lip`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution

/-- The approximate velocity minus its frozen part, `wMpres`, of a presentation in the regularity
package `PresPkg` is again in the package. -/
private theorem reg_wMpres_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ) (P : Analysis.Pres)
    (hP : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P)
    (m : Fin 2) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.wMpres g B.xc p.M D.X N (D.xi N) P m) := by
  unfold Layer.wMpres
  exact reg_add_pkg (reg_vMpres_pkg h N P hP m) (reg_neg_pkg (reg_uFrPres_pkg h.planar N P hP m))

/-- Size bound for `wMpres`: its coefficients have `C^n` size at most `C β` when the presentation
has size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_wMpres_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (P : Analysis.Pres) (β : ℝ), 0 ≤ β →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P →
      Evolution.PresSize (Icc B.tIn τ) (n + 2 * p.M + 1) β P →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n ((Layer.wMpres g B.xc p.M D.X N (D.xi N) P m).g l s t) ≤
          ENNReal.ofReal (C * β) := by
  obtain ⟨C1, hC1, h1⟩ := reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  obtain ⟨C2, hC2, h2⟩ := reg_uFrPres_size Pr p κc N T R γ c r₀ n
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun B D τ hT h P β hβ hP hPs m s t ht ↦ ?_⟩
  have hmono : ∀ f : R2 → ℝ, Analysis.cnorm n f ≤ Analysis.cnorm (n + 2 * p.M + 1) f := fun f ↦ by
    unfold Analysis.cnorm
    exact iSup_mono fun w ↦ iSup_le fun hw ↦ le_iSup_of_le (hw.trans (by omega)) le_rfl
  have hPs' : Evolution.PresSize (Icc B.tIn τ) n β P :=
    fun l' q s' hs' ↦ (hmono _).trans (hPs l' q s' hs')
  have hv := h1 B D τ hT h P β hβ hP hPs m s t ht
  have hu := h2 B.toBackground D τ hT h.planar P β hβ hP hPs' l m s t ht
  have hvP := reg_vMpres_pkg h N P hP m
  have huP := reg_uFrPres_pkg h.planar N P hP m
  change Analysis.cnorm n (fun x ↦ (Layer.vMpres g B.xc p.M D.X N P m).coef l s t x +
      (Analysis.Pres.neg (uFrPres (D.xi N) P m)).coef l s t x) ≤ _
  by_cases hl : l ≤ P.L
  · have e1 : ∀ x, (Layer.vMpres g B.xc p.M D.X N P m).coef l s t x =
        (Layer.vMpres g B.xc p.M D.X N P m).g l s t x :=
      fun x ↦ by simp [Analysis.Pres.coef, Layer.vMpres, hl]
    have e2 : ∀ x, (Analysis.Pres.neg (uFrPres (D.xi N) P m)).coef l s t x =
        -(uFrPres (D.xi N) P m).g l s t x :=
      fun x ↦ by simp [Analysis.Pres.coef, Analysis.Pres.neg, uFrPres, hl]
    simp only [e1, e2]
    rw [← Analysis.cnormOn_univ, add_mul]
    refine cnormOn_add_le isOpen_univ ((hvP.fam l s).smooth t ht) (((huP.fam l s).smooth t ht).neg)
      (mul_nonneg hC1 hβ) (mul_nonneg hC2 hβ) ?_ ?_
    · rw [Analysis.cnormOn_univ]; exact hv
    · rw [Analysis.cnormOn_univ, reg_neg_size_aux]; exact hu
  · have e : (fun x ↦ (Layer.vMpres g B.xc p.M D.X N P m).coef l s t x +
        (Analysis.Pres.neg (uFrPres (D.xi N) P m)).coef l s t x) = fun _ ↦ (0 : ℝ) := by
      funext x; simp [Analysis.Pres.coef, Analysis.Pres.neg, Layer.vMpres, uFrPres, hl]
    rw [e, ← Analysis.cnormOn_univ]
    exact (cnormOn_const_le _ _ _).trans (by simp)

/-- The quadratic swirl term `FtG_quad` of piece `j` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtG_quad_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtG_quad B κc D N Z j) := by
  have hs := reg_sumTo_pkg Z j (reg_aux_sumTo_hyp hZ le_rfl)
  have hs' := reg_sumTo_pkg Z (j - 1) (reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
  have hU : ∀ m : Fin 2, Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) :=
    fun m ↦ reg_vMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hV : ∀ m : Fin 2, Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (presGrad D.X N m (sumTo Z j).th) :=
    fun m ↦ reg_presGrad_pkg h.planar N m _ hs.1
  have hU' : ∀ m : Fin 2, Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N (sumTo Z (j - 1)).om m) :=
    fun m ↦ reg_vMpres_pkg h N _ hs'.2 m
  have hV' : ∀ m : Fin 2, Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (presGrad D.X N m (Z j).th) :=
    fun m ↦ reg_presGrad_pkg h.planar N m _ (hZ.th j le_rfl)
  exact reg_Ppos_pkg (reg_add_pkg (reg_dot_pkg hU hV) (reg_dot_pkg hU' hV'))

/-- Size bound for the quadratic swirl term `FtG_quad` of piece `j`: its coefficients have `C^n`
size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtG_quad_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtG_quad B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  have hu := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hg := fun l : ℕ ↦ reg_presGrad_size Pr p κc N T R γ c r₀ l n
  choose Cg hCg0 hCg using hg
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_size n Lmax
  have hβin : 0 ≤ (((j : ℝ) + 1) * β) := by positivity
  have hSU0 : 0 ≤ ∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCu0 l) hβin
  have hSG0 : 0 ≤ ∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCg0 l) hβin
  refine ⟨Cd * (∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) +
      Cd * (∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)),
    by positivity, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have le1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hsp := reg_sumTo_pkg Z j (reg_aux_sumTo_hyp hZ le_rfl)
  have hsp' := reg_sumTo_pkg Z (j - 1) (reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
  have hbs := reg_band_aux_sumTo hB j le_rfl
  have hbs' := reg_band_aux_sumTo hB (j - 1) (Nat.sub_le j 1)
  have wβ : β ≤ (((j : ℝ) + 1) * β) :=
    le_mul_of_one_le_left hβ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have wj : (j : ℝ) * β ≤ (((j : ℝ) + 1) * β) := mul_le_mul_of_nonneg_right (by linarith) hβ
  have wj' : ((j - 1 : ℕ) : ℝ) * β ≤ (((j : ℝ) + 1) * β) :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans (by linarith)) hβ
  have szZom : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z j).om :=
    reg_aux_presSize_le (hS.om j le_rfl) wβ
  have szZth : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z j).th :=
    reg_aux_presSize_le (hS.th j le_rfl) wβ
  have szS := reg_sumTo_size hβ Z j (reg_aux_sumTo_hyp hZ le_rfl) (reg_aux_sumTo_hypS hS le_rfl)
  have szS' := reg_sumTo_size hβ Z (j - 1) (reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hS (Nat.sub_le j 1))
  have szSth : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (sumTo Z j).th := reg_aux_presSize_le szS.1 wj
  have szS'om : PresSize (Icc B.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (sumTo Z (j - 1)).om :=
    reg_aux_presSize_le szS'.2 wj'
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) :=
    fun m ↦ reg_vMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hV : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (presGrad D.X N m (sumTo Z j).th) :=
    fun m ↦ reg_presGrad_pkg h.planar N m _ hsp.1
  have hU' : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N (sumTo Z (j - 1)).om m) :=
        fun m ↦ reg_vMpres_pkg h N _ hsp'.2 m
  have hV' : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (presGrad D.X N m (Z j).th) :=
    fun m ↦ reg_presGrad_pkg h.planar N m _ (hZ.th j le_rfl)
  have sU : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β))
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B D τ hT h (Z j).om (((j : ℝ) + 1) * β) hβin (hZ.om j le_rfl)
        (eo ▸ szZom) m q s hs)
  have sU' : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β))
      (Layer.vMpres g B.xc p.M D.X N (sumTo Z (j - 1)).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU' m) hbs'.2 _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B D τ hT h _ (((j : ℝ) + 1) * β) hβin hsp'.2 (eo ▸ szS'om) m q s hs)
  have sV : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β))
      (presGrad D.X N m (sumTo Z j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV m) hbs.1 _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B.toBackground D τ hT h.planar m _ (((j : ℝ) + 1) * β) hβin hsp.1
        (reg_aux_presSize_order le1 szSth) q s hs)
  have sV' : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β))
      (presGrad D.X N m (Z j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV' m) (hB.th j le_rfl) _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B.toBackground D τ hT h.planar m _ (((j : ℝ) + 1) * β) hβin
        (hZ.th j le_rfl) (reg_aux_presSize_order le1 szZth) q s hs)
  have d1 := hCd (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) (fun m ↦
      Layer.vMpres g B.xc p.M D.X N (Z j).om m)
    (fun m ↦ presGrad D.X N m (sumTo Z j).th) _ _ hSU0 hSG0 (fun m ↦ ⟨hB.om j le_rfl, hbs.1⟩)
    (fun m ↦ ⟨hU m, hV m⟩) (fun m ↦ ⟨sU m, sV m⟩)
  have d2 := hCd (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) (fun m ↦
      Layer.vMpres g B.xc p.M D.X N (sumTo Z (j - 1)).om m)
    (fun m ↦ presGrad D.X N m (Z j).th) _ _ hSU0 hSG0 (fun m ↦ ⟨hbs'.2, hB.th j le_rfl⟩)
    (fun m ↦ ⟨hU' m, hV' m⟩) (fun m ↦ ⟨sU' m, sV' m⟩)
  exact reg_Ppos_size (reg_add_size (by positivity) (by positivity) (reg_dot_pkg hU hV)
      (reg_dot_pkg hU' hV') d1 d2)

/-- Lipschitz bound for the quadratic swirl term `FtG_quad` of piece `j`: for `δ`-close ring data
and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtG_quad_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (βd : ℝ), 0 ≤ βd →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      Evolution.LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtG_quad B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtG_quad B₂ κc D₂ N Z₂ j) := by
  -- Size bounds `β` are also size bounds `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨Lc, hLc, h⟩ := H (max β 0) (le_max_right β 0)
    have hm (Z : ℕ → Layer.Pres2) (I : Set ℝ) (m : ℕ)
        (hS : Evolution.LevelsSize I m β Z j) : Evolution.LevelsSize I m (max β 0) Z j :=
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.om i hi) (le_max_left β 0)⟩
    exact ⟨Lc, hLc,
      fun B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hS₁ hS₂ ↦
        h B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb (hm _ _ _ hS₁)
          (hm _ _ _ hS₂)⟩
  have hu := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hg := fun l : ℕ ↦ reg_presGrad_size Pr p κc N T R γ c r₀ l n
  choose Cg hCg0 hCg using hg
  have hul := fun l : ℕ ↦ reg_vMpres_lip g Pr p κc N T R γ c r₀ l n
  choose Lu hLu0 hLu using hul
  have hgl := fun l : ℕ ↦ reg_presGrad_lip Pr p κc N T R γ c r₀ l n
  choose Lg hLg0 hLg using hgl
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_lip n Lmax
  have hβin : 0 ≤ (((j : ℝ) + 1) * β) := by positivity
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCu0 l) hβin
  have hSG0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCg0 l) hβin
  have hSLu0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) := Finset.sum_nonneg fun l _ ↦ hLu0 l
  have hSLg0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lg l) := Finset.sum_nonneg fun l _ ↦ hLg0 l
  refine ⟨2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lu l)) * (((j : ℝ) + 1) * (1 + β)), by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have le1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hβdin : 0 ≤ (((j : ℝ) + 1) * βd) := by positivity
  have hX0 : 0 ≤ ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := by positivity
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have hB₂ : LevelsBand Lmax Z₂ j := reg_aux_levelsBand_of_diff hB hD
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) β Z₂ j := by rw [← htIn]; exact hS₂
  have wβ : β ≤ (((j : ℝ) + 1) * β) :=
    le_mul_of_one_le_left hβ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have wj : (j : ℝ) * β ≤ (((j : ℝ) + 1) * β) := mul_le_mul_of_nonneg_right (by linarith) hβ
  have wj' : ((j - 1 : ℕ) : ℝ) * β ≤ (((j : ℝ) + 1) * β) :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans (by linarith)) hβ
  have wβd : βd ≤ (((j : ℝ) + 1) * βd) :=
    le_mul_of_one_le_left hβd (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have wjd : (j : ℝ) * βd ≤ (((j : ℝ) + 1) * βd) := mul_le_mul_of_nonneg_right (by linarith) hβd
  have wjd' : ((j - 1 : ℕ) : ℝ) * βd ≤ (((j : ℝ) + 1) * βd) :=
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans (by linarith)) hβd
  have hsp₁ := reg_sumTo_pkg Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)
  have hsp₁' := reg_sumTo_pkg Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
  have hsp₂ := reg_sumTo_pkg Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)
  have hsp₂' := reg_sumTo_pkg Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))
  have hsq₂ := reg_sumTo_pkg Z₂ j (reg_aux_sumTo_hyp hZ₂' le_rfl)
  have hsq₂' := reg_sumTo_pkg Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂' (Nat.sub_le j 1))
  have hbs := reg_band_aux_sumTo hB j le_rfl
  have hbs' := reg_band_aux_sumTo hB (j - 1) (Nat.sub_le j 1)
  have hbt := reg_band_aux_sumTo hB₂ j le_rfl
  have hbt' := reg_band_aux_sumTo hB₂ (j - 1) (Nat.sub_le j 1)
  have hU₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m) :=
    fun m ↦ reg_vMpres_pkg g₁ N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hV₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (presGrad D₁.X N m (sumTo Z₁ j).th) := fun m ↦ reg_presGrad_pkg g₁.planar N m _ hsp₁.1
  have hU₁' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Layer.vMpres g B₁.xc p.M D₁.X N (sumTo Z₁ (j - 1)).om m) :=
        fun m ↦ reg_vMpres_pkg g₁ N _ hsp₁'.2 m
  have hV₁' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (presGrad D₁.X N m (Z₁ j).th) :=
    fun m ↦ reg_presGrad_pkg g₁.planar N m _ (hZ₁.th j le_rfl)
  have hU₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_vMpres_pkg g₂ N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have hV₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (presGrad D₂.X N m (sumTo Z₂ j).th) :=
        fun m ↦ reg_aux_presPkg_era htIn (reg_presGrad_pkg g₂.planar N m _ hsq₂.1)
  have hU₂' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Layer.vMpres g B₂.xc p.M D₂.X N (sumTo Z₂ (j - 1)).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_vMpres_pkg g₂ N _ hsq₂'.2 m)
  have hV₂' : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (presGrad D₂.X N m (Z₂ j).th) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_presGrad_pkg g₂.planar N m _ (hZ₂'.th j le_rfl))
  have szS₁ := reg_sumTo_size hβ Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl) (reg_aux_sumTo_hypS hS₁ le_rfl)
  have szS₁' := reg_sumTo_size hβ Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
    (reg_aux_sumTo_hypS hS₁ (Nat.sub_le j 1))
  have szS₂ := reg_sumTo_size hβ Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl) (reg_aux_sumTo_hypS hS₂ le_rfl)
  have szS₂' := reg_sumTo_size hβ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))
    (reg_aux_sumTo_hypS hS₂ (Nat.sub_le j 1))
  have szT₂ := reg_sumTo_size hβ Z₂ j (reg_aux_sumTo_hyp hZ₂' le_rfl)
      (reg_aux_sumTo_hypS hS₂' le_rfl)
  have szT₂' := reg_sumTo_size hβ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂' (Nat.sub_le j 1))
    (reg_aux_sumTo_hypS hS₂' (Nat.sub_le j 1))
  have a₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₁ j).om :=
    reg_aux_presSize_le (hS₁.om j le_rfl) wβ
  have a₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).om :=
    reg_aux_presSize_le (hS₂.om j le_rfl) wβ
  have a₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).om :=
    reg_aux_presSize_le (hS₂'.om j le_rfl) wβ
  have b₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (sumTo Z₁ j).th :=
    reg_aux_presSize_le szS₁.1 wj
  have b₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (sumTo Z₂ j).th :=
    reg_aux_presSize_le szS₂.1 wj
  have b₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (sumTo Z₂ j).th := reg_aux_presSize_le szT₂.1 wj
  have c₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (sumTo Z₁ (j - 1)).om :=
    reg_aux_presSize_le szS₁'.2 wj'
  have c₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (sumTo Z₂ (j - 1)).om :=
    reg_aux_presSize_le szS₂'.2 wj'
  have c₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β)
      (sumTo Z₂ (j - 1)).om :=
    reg_aux_presSize_le szT₂'.2 wj'
  have d₁ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₁ j).th :=
    reg_aux_presSize_le (hS₁.th j le_rfl) wβ
  have d₂ : PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).th :=
    reg_aux_presSize_le (hS₂.th j le_rfl) wβ
  have d₂' : PresSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * β) (Z₂ j).th :=
    reg_aux_presSize_le (hS₂'.th j le_rfl) wβ
  have dfS := reg_sumTo_lip hβd Z₁ Z₂ j (reg_aux_sumTo_hyp hZ₁ le_rfl)
      (reg_aux_sumTo_hyp hZ₂ le_rfl)
    (reg_aux_sumTo_hypD hD le_rfl)
  have dfS' := reg_sumTo_lip hβd Z₁ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
    (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1)) (reg_aux_sumTo_hypD hD (Nat.sub_le j 1))
  have da : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd) (Z₁ j).om (Z₂ j).om :=
    reg_aux_presDiff_le (hD.om j le_rfl) wβd
  have db : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd) (sumTo Z₁ j).th
      (sumTo Z₂ j).th :=
    reg_aux_presDiff_le dfS.1 wjd
  have dc : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd)
      (sumTo Z₁ (j - 1)).om
      (sumTo Z₂ (j - 1)).om := reg_aux_presDiff_le dfS'.2 wjd'
  have dd : PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (((j : ℝ) + 1) * βd) (Z₁ j).th (Z₂ j).th :=
    reg_aux_presDiff_le (hD.th j le_rfl) wβd
  have sU₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₁ m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₁ D₁ τ hT g₁ (Z₁ j).om (((j : ℝ) + 1) * β) hβin
        (hZ₁.om j le_rfl) (eo ▸ a₁) m q s hs)
  have sU₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₂ m) (hB₂.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₂ D₂ τ hT₂ g₂ (Z₂ j).om (((j : ℝ) + 1) * β) hβin (hZ₂'.om j le_rfl)
        (eo ▸ a₂') m q s (htIn ▸ hs))
  have sU₁' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (Layer.vMpres g B₁.xc p.M D₁.X N (sumTo Z₁ (j - 1)).om m) :=
    fun m ↦ reg_aux_presSize_of_bands (hU₁' m) hbs'.2 _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₁ D₁ τ hT g₁ _ (((j : ℝ) + 1) * β) hβin hsp₁'.2 (eo ▸ c₁) m q s hs)
  have sU₂' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cu l * (((j : ℝ) + 1) * β)) (Layer.vMpres g B₂.xc p.M D₂.X N (sumTo Z₂ (j - 1)).om m) :=
    fun m ↦ reg_aux_presSize_of_bands (hU₂' m) hbt'.2 _ (fun l ↦ mul_nonneg (hCu0 l) hβin)
      (fun l _ q s hs ↦ hCu l B₂ D₂ τ hT₂ g₂ _ (((j : ℝ) + 1) * β) hβin hsq₂'.2
        (eo ▸ c₂') m q s (htIn ▸ hs))
  have sV₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₁.X N m (sumTo Z₁ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₁ m) hbs.1 _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₁.toBackground D₁ τ hT g₁.planar m _ (((j : ℝ) + 1) * β) hβin hsp₁.1
        (reg_aux_presSize_order le1 b₁) q s hs)
  have sV₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₂.X N m (sumTo Z₂ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₂ m) hbt.1 _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₂.toBackground D₂ τ hT₂ g₂.planar m _ (((j : ℝ) + 1) * β) hβin hsq₂.1
        (reg_aux_presSize_order le1 b₂') q s (htIn ▸ hs))
  have sV₁' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₁.X N m (Z₁ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₁' m) (hB.th j le_rfl) _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₁.toBackground D₁ τ hT g₁.planar m _ (((j : ℝ) + 1) * β) hβin
        (hZ₁.th j le_rfl) (reg_aux_presSize_order le1 d₁) q s hs)
  have sV₂' : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1),
      Cg l * (((j : ℝ) + 1) * β)) (presGrad D₂.X N m (Z₂ j).th) := fun m ↦
    reg_aux_presSize_of_bands (hV₂' m) (hB₂.th j le_rfl) _ (fun l ↦ mul_nonneg (hCg0 l) hβin)
      (fun l _ q s hs ↦ hCg l B₂.toBackground D₂ τ hT₂ g₂.planar m _ (((j : ℝ) + 1) * β) hβin
        (hZ₂'.th j le_rfl) (reg_aux_presSize_order le1 d₂')
        q s (htIn ▸ hs))
  have eU : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) (Layer.vMpres g B₁.xc p.M
        D₁.X N (Z₁ j).om m)
      (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hU₁ m) (hU₂ m) (hD.om j le_rfl).1
      (hB.om j le_rfl) _
      (fun l ↦ mul_nonneg (hLu0 l) hX0)
      (fun l _ q s hs ↦ hLu l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl (Z₁ j).om (Z₂ j).om
        (((j : ℝ) + 1) * β) (((j : ℝ) + 1) * βd) hβin hβdin
        (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (eo ▸ a₁) (eo ▸ a₂) (eo ▸ da) m q s hs))
          (Finset.sum_mul _ _ _).ge
  have eU' : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ))
      (Layer.vMpres g B₁.xc p.M D₁.X N (sumTo Z₁ (j - 1)).om m)
      (Layer.vMpres g B₂.xc p.M D₂.X N (sumTo Z₂ (j - 1)).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hU₁' m) (hU₂' m) dfS'.2.1 hbs'.2 _
      (fun l ↦ mul_nonneg (hLu0 l) hX0)
      (fun l _ q s hs ↦ hLu l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl _ _ (((j : ℝ) + 1) * β)
        (((j : ℝ) + 1) * βd) hβin hβdin
        hsp₁'.2 hsp₂'.2 (eo ▸ c₁) (eo ▸ c₂) (eo ▸ dc) m q s hs)) (Finset.sum_mul _ _ _).ge
  have eV : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lg l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) (presGrad D₁.X N m (sumTo Z₁ j).th)
      (presGrad D₂.X N m (sumTo Z₂ j).th) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hV₁ m) (hV₂ m) dfS.1.1 hbs.1 _
      (fun l ↦ mul_nonneg (hLg0 l) hX0)
      (fun l _ q s hs ↦ hLg l B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA g₁.planar g₂.planar
        δ hδ hcl.planar m _ _ (((j : ℝ) + 1) * β) (((j : ℝ) + 1) * βd) hβin hβdin
        hsp₁.1 hsp₂.1 (reg_aux_presSize_order le1 b₁) (reg_aux_presSize_order le1 b₂)
        (reg_aux_presDiff_order le1 db) q s hs)) (Finset.sum_mul _ _ _).ge
  have eV' : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n ((∑ l ∈ Finset.range (Lmax + 1), Lg l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) (presGrad D₁.X N m (Z₁ j).th)
      (presGrad D₂.X N m (Z₂ j).th) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hV₁' m) (hV₂' m) (hD.th j le_rfl).1
      (hB.th j le_rfl) _
      (fun l ↦ mul_nonneg (hLg0 l) hX0)
      (fun l _ q s hs ↦ hLg l B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA g₁.planar g₂.planar
        δ hδ hcl.planar m _ _ (((j : ℝ) + 1) * β) (((j : ℝ) + 1) * βd) hβin hβdin
        (hZ₁.th j le_rfl) (hZ₂.th j le_rfl) (reg_aux_presSize_order le1 d₁)
          (reg_aux_presSize_order le1 d₂)
        (reg_aux_presDiff_order le1 dd) q s hs)) (Finset.sum_mul _ _ _).ge
  have hSLuX : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := mul_nonneg hSLu0 hX0
  have hSLgX : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lg l) *
      ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := mul_nonneg hSLg0 hX0
  have t1 := hCd (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
    (fun m ↦ Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m) (fun m ↦
      presGrad D₁.X N m (sumTo Z₁ j).th)
    (fun m ↦ Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) (fun m ↦
      presGrad D₂.X N m (sumTo Z₂ j).th)
    _ _ _ _ hSU0 hSG0 hSLuX hSLgX (fun m ↦ ⟨hB.om j le_rfl, hbs.1⟩)
    (fun m ↦ ⟨hU₁ m, hV₁ m, hU₂ m, hV₂ m⟩) (fun m ↦ ⟨sU₁ m, sU₂ m, sV₁ m, sV₂ m⟩)
        (fun m ↦ ⟨eU m, eV m⟩)
  have t2 := hCd (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
    (fun m ↦ Layer.vMpres g B₁.xc p.M D₁.X N (sumTo Z₁ (j - 1)).om m) (fun m ↦
      presGrad D₁.X N m (Z₁ j).th)
    (fun m ↦ Layer.vMpres g B₂.xc p.M D₂.X N (sumTo Z₂ (j - 1)).om m) (fun m ↦
      presGrad D₂.X N m (Z₂ j).th)
    _ _ _ _ hSU0 hSG0 hSLuX hSLgX (fun m ↦ ⟨hbs'.2, hB.th j le_rfl⟩)
    (fun m ↦ ⟨hU₁' m, hV₁' m, hU₂' m, hV₂' m⟩) (fun m ↦ ⟨sU₁' m, sU₂' m, sV₁' m, sV₂' m⟩)
        (fun m ↦ ⟨eU' m, eV' m⟩)
  have hnn1 : 0 ≤ Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      ((∑ l ∈ Finset.range (Lmax + 1), Lg l) * ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) +
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
        ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ))) := by positivity
  have tot := reg_Ppos_lip (reg_add_lip hnn1 hnn1 (reg_dot_pkg hU₁ hV₁) (reg_dot_pkg hU₁' hV₁')
    (reg_dot_pkg hU₂ hV₂) (reg_dot_pkg hU₂' hV₂') t1 t2)
  refine reg_aux_presDiff_le tot ?_
  have hX : ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) ≤
      ((j : ℝ) + 1) * (1 + β) * (βd + δ) := by
    have e : ((j : ℝ) + 1) * (1 + β) * (βd + δ) - ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) =
        ((j : ℝ) + 1) * (δ + β * βd) := by ring
    have : 0 ≤ ((j : ℝ) + 1) * (δ + β * βd) := by positivity
    linarith
  have hK : 0 ≤ 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
      (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
      (∑ l ∈ Finset.range (Lmax + 1), Lu l)) := by positivity
  calc Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        ((∑ l ∈ Finset.range (Lmax + 1), Lg l) * ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
          ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ))) +
        Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
          ((∑ l ∈ Finset.range (Lmax + 1), Lg l) *
            ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)) +
          (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
          ((∑ l ∈ Finset.range (Lmax + 1), Lu l) *
            ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ)))
      = 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lu l)) *
        ((((j : ℝ) + 1) * βd) + (((j : ℝ) + 1) * β) * δ) := by ring
    _ ≤ 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lu l)) * (((j : ℝ) + 1) * (1 + β) * (βd + δ)) :=
        mul_le_mul_of_nonneg_left hX hK
    _ = 2 * Cd * ((∑ l ∈ Finset.range (Lmax + 1), Cu l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lg l) +
        (∑ l ∈ Finset.range (Lmax + 1), Cg l * (((j : ℝ) + 1) * β)) *
        (∑ l ∈ Finset.range (Lmax + 1), Lu l)) * (((j : ℝ) + 1) * (1 + β)) * (βd + δ) := by ring

/-- The Taylor swirl term `FtG_taylor` of piece `j` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtG_taylor_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtG_taylor B κc D N Z j) := by
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) :=
    fun m ↦ reg_vMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  exact reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam h.planar 0).1 (hU 0))
      (reg_smulFun_pkg (reg_bgScalars_fam h.planar 1).1 (hU 1))

/-- Size bound for the Taylor swirl term `FtG_taylor` of piece `j`: its coefficients have `C^n` size
at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtG_taylor_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtG_taylor B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ hT h Z _ _ _ ↦ absurd h.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κc T R γ c r₀ n
  have hu := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  refine ⟨Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) +
      Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β), by positivity,
      fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have hK := seedSupp_subset h.planar
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) :=
    fun m ↦ reg_vMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have sU : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B D τ hT h (Z j).om β hβ (hZ.om j le_rfl)
        (eo ▸ hS.om j le_rfl) m q s hs)
  have sm : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n
      (Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B.PMTh p.M t) x - pd m (B.PMTh 1 t) x)
        (Layer.vMpres g B.xc p.M D.X N (Z j).om m)) :=
    fun m ↦ hCs (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) _ _ Cb
      (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) hCb0 hSU0 hK (reg_bgScalars_fam h.planar m).1
      (fun t ht ↦ (hCb B.toBackground D τ hT h.planar m t ht).1) (hU m) (sU m)
  exact reg_add_size (by positivity) (by positivity)
      (reg_smulFun_pkg (reg_bgScalars_fam h.planar 0).1 (hU 0))
    (reg_smulFun_pkg (reg_bgScalars_fam h.planar 1).1 (hU 1)) (sm 0) (sm 1)

/-- Lipschitz bound for the Taylor swirl term `FtG_taylor` of piece `j`: for `δ`-close ring data and
pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtG_taylor_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (βd : ℝ), 0 ≤ βd →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      Evolution.LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtG_taylor B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtG_taylor B₂ κc D₂ N Z₂ j) := by
  -- Size bounds `β` are also size bounds `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨Lc, hLc, h⟩ := H (max β 0) (le_max_right β 0)
    have hm (Z : ℕ → Layer.Pres2) (I : Set ℝ) (m : ℕ)
        (hS : Evolution.LevelsSize I m β Z j) : Evolution.LevelsSize I m (max β 0) Z j :=
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.om i hi) (le_max_left β 0)⟩
    exact ⟨Lc, hLc,
      fun B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hS₁ hS₂ ↦
        h B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb (hm _ _ _ hS₁)
          (hm _ _ _ hS₂)⟩
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦
        absurd g₁.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κc T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgScalars_lip Pr p κc T R γ c r₀ n
  have hu := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hul := fun l : ℕ ↦ reg_vMpres_lip g Pr p κc N T R γ c r₀ l n
  choose Lu hLu0 hLu using hul
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  have hSLu0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) := Finset.sum_nonneg fun l _ ↦ hLu0 l
  refine ⟨2 * Cs * (Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (1 + β) +
      Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)), by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have hX0 : 0 ≤ (βd + β * δ) := by positivity
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have hB₂ : LevelsBand Lmax Z₂ j := reg_aux_levelsBand_of_diff hB hD
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) β Z₂ j := by rw [← htIn]; exact hS₂
  have hK₁ := seedSupp_subset g₁.planar
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset g₂.planar t (htIn ▸ ht)
  have hU₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m) :=
    fun m ↦ reg_vMpres_pkg g₁ N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hU₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_vMpres_pkg g₂ N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have sU₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₁ m) (hB.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B₁ D₁ τ hT g₁ (Z₁ j).om β hβ (hZ₁.om j le_rfl)
        (eo ▸ hS₁.om j le_rfl) m q s hs)
  have sU₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hU₂ m) (hB₂.om j le_rfl) _ (fun l ↦ mul_nonneg (hCu0 l) hβ)
      (fun l _ q s hs ↦ hCu l B₂ D₂ τ hT₂ g₂ (Z₂ j).om β hβ (hZ₂'.om j le_rfl)
        (eo ▸ hS₂'.om j le_rfl) m q s
        (htIn ▸ hs))
  have eU : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ))
      (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m)
      (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hU₁ m) (hU₂ m) (hD.om j le_rfl).1
      (hB.om j le_rfl) _
      (fun l ↦ mul_nonneg (hLu0 l) hX0)
      (fun l _ q s hs ↦ hLu l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl (Z₁ j).om
        (Z₂ j).om β βd hβ hβd
        (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (eo ▸ hS₁.om j le_rfl) (eo ▸ hS₂.om j le_rfl)
          (eo ▸ hD.om j le_rfl)
        m q s hs)) (Finset.sum_mul _ _ _).ge
  have fam₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦
      pd m (B₂.PMTh p.M t) x - pd m (B₂.PMTh 1 t) x) :=
    fun m ↦ by rw [htIn]; exact (reg_bgScalars_fam g₂.planar m).1
  have sm : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      (Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) +
        Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B₁.PMTh p.M t) x - pd m (B₁.PMTh 1 t) x)
        (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B₂.PMTh p.M t) x - pd m (B₂.PMTh 1 t) x)
        (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m)) :=
    fun m ↦ hCs (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) _ _ _ _ Cb (Cbl * δ)
      (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) hCb0 (mul_nonneg hCbl0 hδ) hSU0
        (mul_nonneg hSLu0 hX0) hK₁ hK₂ (reg_bgScalars_fam g₁.planar m).1
      (fam₂ m) (fun t ht ↦ (hCb B₁.toBackground D₁ τ hT g₁.planar m t ht).1) (fun t ht ↦
        (hCb B₂.toBackground D₂ τ hT₂ g₂.planar m t (htIn ▸ ht)).1)
      (fun t ht ↦
        (hCbl B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA g₁.planar g₂.planar δ
          hδ hcl.planar m t ht).1) (hU₁ m) (hU₂ m) (sU₁ m) (sU₂ m) (eU m)
  have hnn : 0 ≤ Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) +
      Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)) := by positivity
  have tot := reg_add_lip hnn hnn (reg_smulFun_pkg (reg_bgScalars_fam g₁.planar 0).1 (hU₁ 0))
    (reg_smulFun_pkg (reg_bgScalars_fam g₁.planar 1).1 (hU₁ 1)) (reg_smulFun_pkg (fam₂ 0) (hU₂ 0))
    (reg_smulFun_pkg (fam₂ 1) (hU₂ 1)) (sm 0) (sm 1)
  refine reg_aux_presDiff_le tot ?_
  have hX : (βd + β * δ) ≤ (1 + β) * (βd + δ) := by nlinarith [mul_nonneg hβ hβd]
  have h1 : Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) ≤
      Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (1 + β) * (βd + δ) := by
    have := mul_le_mul_of_nonneg_left hX (mul_nonneg hCb0 hSLu0)
    calc Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) =
          Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ) := by ring
      _ ≤ Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * ((1 + β) * (βd + δ)) := this
      _ = Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (1 + β) * (βd + δ) := by ring
  have h2 : Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) ≤
      Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) * (βd + δ) := by
    have : δ ≤ βd + δ := by linarith
    nlinarith [mul_nonneg hCbl0 hSU0]
  nlinarith [h1, h2, hCs0]

/-- The frozen swirl term `FtG_frozen` of piece `j` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtG_frozen_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtG_frozen B κc D N Z j) := by
  have hW : ∀ m : Fin 2, Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.wMpres g B.xc p.M D.X N (D.xi N) (Z j).om m) :=
    fun m ↦ reg_wMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hG : ∀ m : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.G t m) :=
    fun m ↦ smoothFam_const univ (reg_bgScalars_fam h.planar m).2.2.2
  exact reg_add_pkg (reg_smulFun_pkg (hG 0) (hW 0)) (reg_smulFun_pkg (hG 1) (hW 1))

/-- `wMpres` has the harmonic range of the presentation it is applied to. -/
private theorem reg_FtG_frozen_size_s_cyl_8_aux_wL (g : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ)
    (N : ℝ) (ξ : ℝ → R2)
    (P : Analysis.Pres) (m : Fin 2) : (Layer.wMpres g xc M X N ξ P m).L = P.L := by
  simp [Layer.wMpres, Layer.vMpres, Analysis.Pres.add, Analysis.Pres.neg, uFrPres]

/-- Size bound for the frozen swirl term `FtG_frozen` of piece `j`: its coefficients have `C^n` size
at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtG_frozen_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtG_frozen B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ hT h Z _ _ _ ↦ absurd h.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κc T R γ c r₀ n
  have hw := fun l : ℕ ↦ reg_wMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cw hCw0 hCw using hw
  have hSW0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCw0 l) hβ
  refine ⟨Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) +
      Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β),
    by positivity, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have hK := seedSupp_subset h.planar
  have hW : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.wMpres g B.xc p.M D.X N (D.xi N) (Z j).om m) :=
    fun m ↦ reg_wMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  have hG : ∀ m : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ B.G t m) :=
    fun m ↦ smoothFam_const univ (reg_bgScalars_fam h.planar m).2.2.2
  have hWL : ∀ m : Fin 2, (Layer.wMpres g B.xc p.M D.X N (D.xi N) (Z j).om m).L ≤ Lmax := fun m ↦ by
    rw [reg_FtG_frozen_size_s_cyl_8_aux_wL]; exact hB.om j le_rfl
  have sW : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)
      (Layer.wMpres g B.xc p.M D.X N (D.xi N) (Z j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hW m) (hWL m) _ (fun l ↦ mul_nonneg (hCw0 l) hβ)
      (fun l _ q s hs ↦ hCw l B D τ hT h (Z j).om β hβ (hZ.om j le_rfl)
        (eo ▸ hS.om j le_rfl) m q s hs)
  have hGb : ∀ m : Fin 2, ∀ t ∈ Icc B.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B.G t m) t) ≤
      ENNReal.ofReal Cb := fun m t ht ↦
    (cnormOn_const_le _ n (B.G t m)).trans
      (ENNReal.ofReal_le_ofReal (hCb B.toBackground D τ hT h.planar m t ht).2.2.2)
  have sm : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n
      (Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B.G t m)
        (Layer.wMpres g B.xc p.M D.X N (D.xi N) (Z j).om m)) :=
    fun m ↦ hCs (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) _ _ Cb
      (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) hCb0 hSW0 hK (hG m)
      (hGb m) (hW m) (sW m)
  exact reg_add_size (by positivity) (by positivity) (reg_smulFun_pkg (hG 0) (hW 0))
      (reg_smulFun_pkg (hG 1) (hW 1)) (sm 0) (sm 1)

/-- Lipschitz bound for the frozen swirl term `FtG_frozen` of piece `j`: for `δ`-close ring data and
pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtG_frozen_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (βd : ℝ), 0 ≤ βd →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      Evolution.LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtG_frozen B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtG_frozen B₂ κc D₂ N Z₂ j) := by
  -- Size bounds `β` are also size bounds `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨Lc, hLc, h⟩ := H (max β 0) (le_max_right β 0)
    have hm (Z : ℕ → Layer.Pres2) (I : Set ℝ) (m : ℕ)
        (hS : Evolution.LevelsSize I m β Z j) : Evolution.LevelsSize I m (max β 0) Z j :=
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.om i hi) (le_max_left β 0)⟩
    exact ⟨Lc, hLc,
      fun B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hS₁ hS₂ ↦
        h B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb (hm _ _ _ hS₁)
          (hm _ _ _ hS₂)⟩
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦
        absurd g₁.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κc T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgScalars_lip Pr p κc T R γ c r₀ n
  have hw := fun l : ℕ ↦ reg_wMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cw hCw0 hCw using hw
  have hwl := fun l : ℕ ↦ reg_wMpres_lip g Pr p κc N T R γ c r₀ l n
  choose Lw hLw0 hLw using hwl
  have hSW0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCw0 l) hβ
  have hSLw0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lw l) := Finset.sum_nonneg fun l _ ↦ hLw0 l
  refine ⟨2 * Cs * (Cb * (∑ l ∈ Finset.range (Lmax + 1), Lw l) * (1 + β) +
      Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)),
    by positivity,
      fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have hX0 : 0 ≤ (βd + β * δ) := by positivity
  have hZ₂' := reg_aux_levelsPkg_era (B₁ := B₁.toBackground) (B₂ := B₂.toBackground) htIn hZ₂
  have hB₂ : LevelsBand Lmax Z₂ j := reg_aux_levelsBand_of_diff hB hD
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) β Z₂ j := by rw [← htIn]; exact hS₂
  have hK₁ := seedSupp_subset g₁.planar
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset g₂.planar t (htIn ▸ ht)
  have hW₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) (Z₁ j).om m) :=
    fun m ↦ reg_wMpres_pkg g₁ N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hW₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era (B₁ := B₁.toBackground) (B₂ := B₂.toBackground) htIn
      (reg_wMpres_pkg g₂ N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have hG₁ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ B₁.G t m) :=
    fun m ↦ smoothFam_const univ (reg_bgScalars_fam g₁.planar m).2.2.2
  have hG₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ B₂.G t m) :=
    fun m ↦ by rw [htIn]; exact smoothFam_const univ (reg_bgScalars_fam g₂.planar m).2.2.2
  have hWL₁ : ∀ m : Fin 2, (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) (Z₁ j).om m).L ≤
      Lmax := fun m ↦ by
    rw [reg_FtG_frozen_size_s_cyl_8_aux_wL]; exact hB.om j le_rfl
  have hWL₂ : ∀ m : Fin 2, (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) (Z₂ j).om m).L ≤
      Lmax := fun m ↦ by
    rw [reg_FtG_frozen_size_s_cyl_8_aux_wL]; exact hB₂.om j le_rfl
  have hWLe : ∀ m : Fin 2, (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) (Z₁ j).om m).L =
      (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) (Z₂ j).om m).L := fun m ↦ by
    rw [reg_FtG_frozen_size_s_cyl_8_aux_wL, reg_FtG_frozen_size_s_cyl_8_aux_wL];
        exact (hD.om j le_rfl).1
  have sW₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)
      (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) (Z₁ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hW₁ m) (hWL₁ m) _ (fun l ↦ mul_nonneg (hCw0 l) hβ)
      (fun l _ q s hs ↦ hCw l B₁ D₁ τ hT g₁ (Z₁ j).om β hβ (hZ₁.om j le_rfl)
        (eo ▸ hS₁.om j le_rfl) m q s hs)
  have sW₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)
      (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) (Z₂ j).om m) := fun m ↦
    reg_aux_presSize_of_bands (hW₂ m) (hWL₂ m) _ (fun l ↦ mul_nonneg (hCw0 l) hβ)
      (fun l _ q s hs ↦ hCw l B₂ D₂ τ hT₂ g₂ (Z₂ j).om β hβ (hZ₂'.om j le_rfl)
        (eo ▸ hS₂'.om j le_rfl) m q s
        (htIn ▸ hs))
  have eW : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ))
      (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) (Z₁ j).om m)
        (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) (Z₂ j).om m) := fun m ↦
    reg_aux_presDiff_le (reg_aux_presDiff_of_bands (hW₁ m) (hW₂ m) (hWLe m) (hWL₁ m) _
      (fun l ↦ mul_nonneg (hLw0 l) hX0)
      (fun l _ q s hs ↦ hLw l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl (Z₁ j).om
        (Z₂ j).om β βd hβ hβd
        (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (eo ▸ hS₁.om j le_rfl) (eo ▸ hS₂.om j le_rfl)
          (eo ▸ hD.om j le_rfl)
        m q s hs)) (Finset.sum_mul _ _ _).ge
  have hGb₁ : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B₁.G t m) t) ≤
      ENNReal.ofReal Cb := fun m t ht ↦
    (cnormOn_const_le _ n (B₁.G t m)).trans
      (ENNReal.ofReal_le_ofReal (hCb B₁.toBackground D₁ τ hT g₁.planar m t ht).2.2.2)
  have hGb₂ : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B₂.G t m) t) ≤
      ENNReal.ofReal Cb := fun m t ht ↦
    (cnormOn_const_le _ n (B₂.G t m)).trans (ENNReal.ofReal_le_ofReal
      (hCb B₂.toBackground D₂ τ hT₂ g₂.planar m t (htIn ▸ ht)).2.2.2)
  have hGd : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ (fun t (_ : R2) ↦ B₁.G t m) t x - (fun t (_ : R2) ↦ B₂.G t m) t x) ≤
        ENNReal.ofReal (Cbl * δ) :=
    fun m t ht ↦ (cnormOn_const_le _ n (B₁.G t m - B₂.G t m)).trans
      (ENNReal.ofReal_le_ofReal
        (hCbl B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA g₁.planar g₂.planar δ hδ
        hcl.planar m t ht).2.2.2)
  have sm : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      (Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) +
        Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B₁.G t m)
        (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) (Z₁ j).om m))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B₂.G t m)
        (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) (Z₂ j).om m)) :=
    fun m ↦ hCs (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) _ _ _ _ Cb (Cbl * δ)
      (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)
        ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) hCb0 (mul_nonneg hCbl0 hδ)
      hSW0 (by positivity) hK₁ hK₂ (hG₁ m) (hG₂ m) (hGb₁ m) (hGb₂ m) (hGd m) (hW₁ m) (hW₂ m)
        (sW₁ m) (sW₂ m) (eW m)
  have hnn : 0 ≤ Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) +
      Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)) := by positivity
  have tot := reg_add_lip hnn hnn
    (reg_smulFun_pkg (hG₁ 0) (hW₁ 0)) (reg_smulFun_pkg (hG₁ 1) (hW₁ 1))
    (reg_smulFun_pkg (hG₂ 0) (hW₂ 0)) (reg_smulFun_pkg (hG₂ 1) (hW₂ 1)) (sm 0) (sm 1)
  refine reg_aux_presDiff_le tot ?_
  have hX : (βd + β * δ) ≤ (1 + β) * (βd + δ) := by nlinarith [mul_nonneg hβ hβd]
  have hδle : δ ≤ βd + δ := by linarith
  have h1 : Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) ≤
      Cb * (∑ l ∈ Finset.range (Lmax + 1), Lw l) * (1 + β) * (βd + δ) := by
    have := mul_le_mul_of_nonneg_left hX (mul_nonneg hCb0 hSLw0)
    calc Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) =
          Cb * (∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ) := by ring
      _ ≤ Cb * (∑ l ∈ Finset.range (Lmax + 1), Lw l) * ((1 + β) * (βd + δ)) := this
      _ = _ := by ring
  have h2 : Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) ≤
      Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) * (βd + δ) := by
    have := mul_le_mul_of_nonneg_left hδle (mul_nonneg hCbl0 hSW0)
    calc Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) =
          Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) * δ := by ring
      _ ≤ _ := this
  have hsum := add_le_add h1 h2
  calc Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) +
        Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)) +
        Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) +
          Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β))
      = 2 * Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lw l) * (βd + β * δ)) +
        Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)) := by ring
    _ ≤ 2 * Cs * (Cb * (∑ l ∈ Finset.range (Lmax + 1), Lw l) * (1 + β) * (βd + δ) +
        Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β) * (βd + δ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Cs * (Cb * (∑ l ∈ Finset.range (Lmax + 1), Lw l) * (1 + β) +
        Cbl * (∑ l ∈ Finset.range (Lmax + 1), Cw l * β)) * (βd + δ) := by ring

/-- The transport swirl term `FtG_transport` of piece `j` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtG_transport_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtG_transport B κc D N Z j) := by
  exact Evolution.reg_FtTh_transport_pkg h.planar hZ

/-- Size bound for the transport swirl term `FtG_transport` of piece `j`: its coefficients have
`C^n` size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtG_transport_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtG_transport B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C, hC0, hC⟩ := Evolution.reg_FtTh_transport_size Pr p κc T R γ c r₀ Lmax j n β hβ
  exact ⟨C, hC0, fun B D τ hT h Z hZ hB hS ↦ hC B.toBackground D τ hT h.planar Z hZ hB hS⟩

/-- Lipschitz bound for the transport swirl term `FtG_transport` of piece `j`: for `δ`-close ring
data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtG_transport_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (βd : ℝ), 0 ≤ βd →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      Evolution.LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtG_transport B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtG_transport B₂ κc D₂ N Z₂ j) := by
  -- Size bounds `β` are also size bounds `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨Lc, hLc, h⟩ := H (max β 0) (le_max_right β 0)
    have hm (Z : ℕ → Layer.Pres2) (I : Set ℝ) (m : ℕ)
        (hS : Evolution.LevelsSize I m β Z j) : Evolution.LevelsSize I m (max β 0) Z j :=
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.om i hi) (le_max_left β 0)⟩
    exact ⟨Lc, hLc,
      fun B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hS₁ hS₂ ↦
        h B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb (hm _ _ _ hS₁)
          (hm _ _ _ hS₂)⟩
  obtain ⟨Lc, hL0, hL⟩ := Evolution.reg_FtTh_transport_lip Pr p κc T R γ c r₀ Lmax j n β hβ
  exact ⟨Lc, hL0, fun B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦
    hL B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA h₁.planar h₂.planar δ hδ hcl.planar Z₁ Z₂
      βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD⟩

/-- The passed-on swirl error `FtG` of piece `j` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
theorem reg_FtG_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtG B κc D N Z j) := by
  exact Evolution.reg_add_pkg (Evolution.reg_add_pkg
      (Evolution.reg_add_pkg (reg_FtG_quad_pkg h N hZ) (reg_FtG_taylor_pkg h N hZ))
      (reg_FtG_frozen_pkg h N hZ)) (reg_FtG_transport_pkg h N hZ)

/-- Size bound for the passed-on swirl error `FtG` of piece `j`: its coefficients have `C^n` size at
most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtG_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtG B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C1, hC1, h1⟩ := reg_FtG_quad_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C2, hC2, h2⟩ := reg_FtG_taylor_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C3, hC3, h3⟩ := reg_FtG_frozen_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C4, hC4, h4⟩ := reg_FtG_transport_size g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨C1 + C2 + C3 + C4, by positivity, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have p1 := reg_FtG_quad_pkg h N hZ
  have p2 := reg_FtG_taylor_pkg h N hZ
  have p3 := reg_FtG_frozen_pkg h N hZ
  have p4 := reg_FtG_transport_pkg h N hZ
  have s1 := h1 B D τ hT h Z hZ hB hS
  have s2 := h2 B D τ hT h Z hZ hB hS
  have s3 := h3 B D τ hT h Z hZ hB hS
  have s4 := h4 B D τ hT h Z hZ hB hS
  exact Evolution.reg_add_size (by positivity) hC4
      (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4
      (Evolution.reg_add_size (by positivity) hC3 (Evolution.reg_add_pkg (p1) p2) p3
        (Evolution.reg_add_size (by positivity) hC2 (p1) p2 (s1) s2) s3) s4

/-- Lipschitz bound for the passed-on swirl error `FtG` of piece `j`: for `δ`-close ring data and
pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtG_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (βd : ℝ), 0 ≤ βd →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      Evolution.LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtG B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtG B₂ κc D₂ N Z₂ j) := by
  -- Size bounds `β` are also size bounds `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨Lc, hLc, h⟩ := H (max β 0) (le_max_right β 0)
    have hm (Z : ℕ → Layer.Pres2) (I : Set ℝ) (m : ℕ)
        (hS : Evolution.LevelsSize I m β Z j) : Evolution.LevelsSize I m (max β 0) Z j :=
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.om i hi) (le_max_left β 0)⟩
    exact ⟨Lc, hLc,
      fun B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hS₁ hS₂ ↦
        h B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb (hm _ _ _ hS₁)
          (hm _ _ _ hS₂)⟩
  obtain ⟨L1, hL1, h1⟩ := reg_FtG_quad_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L2, hL2, h2⟩ := reg_FtG_taylor_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L3, hL3, h3⟩ := reg_FtG_frozen_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L4, hL4, h4⟩ := reg_FtG_transport_lip g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨L1 + L2 + L3 + L4, by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hZ₂' := Evolution.reg_aux_levelsPkg_era htIn hZ₂
  have a1 := reg_FtG_quad_pkg g₁ N hZ₁
  have b1 := Evolution.reg_aux_presPkg_era htIn (reg_FtG_quad_pkg g₂ N hZ₂')
  have d1 := h1 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a2 := reg_FtG_taylor_pkg g₁ N hZ₁
  have b2 := Evolution.reg_aux_presPkg_era htIn (reg_FtG_taylor_pkg g₂ N hZ₂')
  have d2 := h2 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a3 := reg_FtG_frozen_pkg g₁ N hZ₁
  have b3 := Evolution.reg_aux_presPkg_era htIn (reg_FtG_frozen_pkg g₂ N hZ₂')
  have d3 := h3 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a4 := reg_FtG_transport_pkg g₁ N hZ₁
  have b4 := Evolution.reg_aux_presPkg_era htIn (reg_FtG_transport_pkg g₂ N hZ₂')
  have d4 := h4 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have e1 := mul_nonneg hL1 hnn
  have e2 := mul_nonneg hL2 hnn
  have e3 := mul_nonneg hL3 hnn
  have e4 := mul_nonneg hL4 hnn
  have hs := Evolution.reg_add_lip (add_nonneg (add_nonneg (e1) e2) e3) e4
      (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4
      (Evolution.reg_add_lip (add_nonneg (e1) e2) e3 (Evolution.reg_add_pkg (a1) a2) a3
        (Evolution.reg_add_pkg (b1) b2) b3
        (Evolution.reg_add_lip (e1) e2 (a1) a2 (b1) b2 (d1) d2) d3) d4
  exact Evolution.reg_aux_presDiff_le hs (le_of_eq (by ring))

end Evolution
end Ring
end EulerBlowup
