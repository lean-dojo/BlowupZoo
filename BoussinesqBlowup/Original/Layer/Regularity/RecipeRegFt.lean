/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.PacketOps

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegFt.Vorticity

/-!
# Regularity of the passed on error and the next piece

`reg_nextPiece_lip` makes the Duhamel piece `nextPiece` built from the passed on error `Ft`
Lipschitz in the data and the pieces. With `reg_nextPiece_size` it is the result used to bound the
pieces of a layer one after the other, as part of the regularity facts of
`BoussinesqBlowup.Layer.Regularity.RecipeReg`. The regularity of the temperature error is in
`BoussinesqBlowup.Layer.Regularity.RecipeRegFt.Temperature`, and that of the vorticity error, of
`Ft` and the size of `nextPiece` in `BoussinesqBlowup.Layer.Regularity.RecipeRegFt.Vorticity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
open Layer

/-- The next Duhamel piece `nextPiece` is Lipschitz. For `δ`-close data with `RegData` and pieces of
size `β` in `C^{n + 2M + 2}` that differ by `βd` in `C^{n + 2M + 1}`, the next Duhamel piece differs
by at most `L (βd + δ)` in `C^n`, in temperature and vorticity. -/
theorem reg_nextPiece_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).th
          (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).th ∧
        PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).om
          (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).om := by
  obtain ⟨C₁, hC₁, hsz⟩ := reg_Ft_size Pr p κ N T R γ c r₀ Lmax j (n + 1) β hβ
  obtain ⟨Lf, hLf, hlp⟩ := reg_Ft_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  have hd := fun l : ℕ ↦ reg_duhamel_lip Pr p κ N T R γ c r₀ l n
  choose Ld hLd0 hLd using hd
  have hS0 : 0 ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Ld l := Finset.sum_nonneg fun l _ ↦ hLd0 l
  refine ⟨(∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁),
      mul_nonneg hS0 (add_nonneg hLf hC₁),
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have eo : n + 1 + (2 * p.M + 1) = n + (2 * p.M + 2) := by ring
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have hB₂ : LevelsBand Lmax Z₂ j := reg_aux_levelsBand_of_diff hB hD
  have hS₁' : LevelsSize (Icc B₁.tIn τ) (n + 1 + (2 * p.M + 1)) β Z₁ j := by rw [eo]; exact hS₁
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + 1 + (2 * p.M + 1)) β Z₂ j := by
    rw [eo, ← htIn]; exact hS₂
  have hF₁ := reg_Ft_pkg g₁ N hZ₁
  have hF₂ := reg_Ft_pkg g₂ N hZ₂'
  have hF₂th := reg_aux_presPkg_era htIn hF₂.1
  have hF₂om := reg_aux_presPkg_era htIn hF₂.2
  have sz₁ := hsz B₁ D₁ τ hT g₁ Z₁ hZ₁ hB hS₁'
  have sz₂' := hsz B₂ D₂ τ hT₂ g₂ Z₂ hZ₂' hB₂ hS₂'
  have sz₂ : PresSize (Icc B₁.tIn τ) (n + 1) C₁ (Raw.Def46.Ft B₂ κ D₂ N Z₂ j).th ∧
      PresSize (Icc B₁.tIn τ) (n + 1) C₁ (Raw.Def46.Ft B₂ κ D₂ N Z₂ j).om := by
        rw [htIn]; exact sz₂'
  have le1 : n + (2 * p.M + 1) ≤ n + (2 * p.M + 2) := by omega
  have df := hlp B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB
    (reg_aux_levelsSize_order le1 hS₁) (reg_aux_levelsSize_order le1 hS₂) hD
  have hnp₁ := reg_nextPiece_pkg g₁ N hZ₁
  have hnp₂ := reg_nextPiece_pkg g₂ N hZ₂'
  have hnb₁ := reg_nextPiece_band κ B₁ D₁ N hB
  have hnb₂ := reg_nextPiece_band κ B₂ D₂ N hB₂
  have hbound : ∀ l : ℕ, l ≤ 2 * Lmax →
      Ld l * (Lf * (βd + δ) + C₁ * δ) ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) *
        (Lf + C₁) * (βd + δ) := by
    intro l hl
    have a1 : Lf * (βd + δ) + C₁ * δ ≤ (Lf + C₁) * (βd + δ) := by nlinarith [mul_nonneg hC₁ hβd]
    have a0 : 0 ≤ Lf * (βd + δ) + C₁ * δ := add_nonneg (mul_nonneg hLf hnn) (mul_nonneg hC₁ hδ)
    have a2 : Ld l ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Ld l :=
      Finset.single_le_sum (fun l _ ↦ hLd0 l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    calc Ld l * (Lf * (βd + δ) + C₁ * δ)
        ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * ((Lf + C₁) * (βd + δ)) :=
          mul_le_mul a2 a1 a0 hS0
      _ = (∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁) * (βd + δ) := by ring
  have key : ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc B₁.tIn τ,
      Analysis.cnorm n (fun x ↦ (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).th.g l q s x -
          (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).th.g l q s x) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁) * (βd + δ)) ∧
        Analysis.cnorm n (fun x ↦ (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).om.g l q s x -
          (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).om.g l q s x) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁) * (βd + δ)) := by
    intro l q s hs
    by_cases hl : l ≤ 2 * Lmax
    · have hb := hLd l B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl
          (Pres2.neg (Raw.Def46.Ft B₁ κ D₁ N Z₁ j))
        (Pres2.neg (Raw.Def46.Ft B₂ κ D₂ N Z₂ j)) C₁ (Lf * (βd + δ)) hC₁ (mul_nonneg hLf hnn)
        (reg_neg_pkg hF₁.1) (reg_neg_pkg hF₁.2) (reg_neg_pkg hF₂th) (reg_neg_pkg hF₂om)
        (reg_neg_size sz₁.1) (reg_neg_size sz₁.2) (reg_neg_size sz₂.1) (reg_neg_size sz₂.2)
        (reg_neg_lip df.1) (reg_neg_lip df.2) q s hs
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal (hbound l hl)),
          hb.2.trans (ENNReal.ofReal_le_ofReal (hbound l hl))⟩
    · push Not at hl
      have hs₂ : s ∈ Icc B₂.tIn τ := htIn ▸ hs
      have e1 : (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).th.g l q s = fun _ ↦ 0 :=
        funext (hnp₁.1.clean l (lt_of_le_of_lt hnb₁.1 hl) q s hs)
      have e2 : (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).om.g l q s = fun _ ↦ 0 :=
        funext (hnp₁.2.clean l (lt_of_le_of_lt hnb₁.2 hl) q s hs)
      have e3 : (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).th.g l q s = fun _ ↦ 0 :=
        funext (hnp₂.1.clean l (lt_of_le_of_lt hnb₂.1 hl) q s hs₂)
      have e4 : (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).om.g l q s = fun _ ↦ 0 :=
        funext (hnp₂.2.clean l (lt_of_le_of_lt hnb₂.2 hl) q s hs₂)
      have h0 := (reg_zero (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) n
        ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁) * (βd + δ))).2.1 0 0 s hs
      simp only [e1, e2, e3, e4, sub_zero]
      exact ⟨h0, h0⟩
  have eL : (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).th.L = (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).th.L ∧
      (Raw.Def46.nextPiece B₁ κ D₁ N Z₁ j).om.L = (Raw.Def46.nextPiece B₂ κ D₂ N Z₂ j).om.L := by
    simp only [Raw.Def46.nextPiece, Raw.duhamel, Pres2.neg, Analysis.Pres.neg]
    rw [df.1.1, df.2.1]
    exact ⟨rfl, rfl⟩
  exact ⟨⟨eL.1, fun l q s hs ↦ (key l q s hs).1⟩, ⟨eL.2, fun l q s hs ↦ (key l q s hs).2⟩⟩

end Evolution
end BoussinesqBlowup
