/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.SiteIntegrals
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import EulerBlowup.Evolution.RecipeRegR.VorticityForce.BackgroundJets

public import EulerBlowup.Evolution.RecipeRegR.Pieces.ForceTerms
public import EulerBlowup.Layer.Stage.Layer.Fields

/-!
# Regularity of the piece family and the layer

The next Duhamel piece is Lipschitz in the data (`reg_nextPiece_lip`), so on regular ring data
every piece of the raw ring layer is packaged, has a bounded number of harmonics and has size and
Lipschitz bounds (`reg_pieceFamR_pkg`, `reg_pieceFamR_size`, `reg_pieceFamR_lip`). The same holds
for the layer swirl and vorticity pieces (`reg_layerR_lip`), the mean correction coefficient, the
corrected layer vorticity (`reg_omLayerR`) and the dressing coefficients `adOf`, `bdOf`
(`reg_adbdOf`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution

/-- Lipschitz bound for the next Duhamel piece: for `δ`-close ring data and pieces within `βd`, the
two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_nextPiece_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) β Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) β Z₂ j →
      Evolution.LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).th
        (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).th ∧
        Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ))
          (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).om
          (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).om := by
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
  obtain ⟨C₁, hC₁, hsz⟩ := reg_Ft_size g Pr p κc N T R γ c r₀ Lmax j (n + 1) β
  obtain ⟨Lf, hLf, hlp⟩ := reg_Ft_lip g Pr p κc N T R γ c r₀ Lmax j n β
  have hd := fun l : ℕ ↦ Evolution.reg_duhamel_lip Pr p κc N T R γ c r₀ l n
  choose Ld hLd0 hLd using hd
  have hS0 : 0 ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Ld l := Finset.sum_nonneg fun l _ ↦ hLd0 l
  refine ⟨(∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁),
      mul_nonneg hS0 (add_nonneg hLf hC₁),
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have eo : n + 1 + (2 * p.M + 1) = n + (2 * p.M + 2) := by ring
  have hZ₂' := Evolution.reg_aux_levelsPkg_era htIn hZ₂
  have hB₂ : Evolution.LevelsBand Lmax Z₂ j := Evolution.reg_aux_levelsBand_of_diff hB hD
  have hS₁' : Evolution.LevelsSize (Icc B₁.tIn τ) (n + 1 + (2 * p.M + 1)) β Z₁ j := by
    rw [eo]; exact hS₁
  have hS₂' : Evolution.LevelsSize (Icc B₂.tIn τ) (n + 1 + (2 * p.M + 1)) β Z₂ j := by
    rw [eo, ← htIn]; exact hS₂
  have hF₁ := reg_Ft_pkg g₁ N hZ₁
  have hF₂ := reg_Ft_pkg g₂ N hZ₂'
  have hF₂th := Evolution.reg_aux_presPkg_era htIn hF₂.1
  have hF₂om := Evolution.reg_aux_presPkg_era htIn hF₂.2
  have sz₁ := hsz B₁ D₁ τ hT g₁ Z₁ hZ₁ hB hS₁'
  have sz₂' := hsz B₂ D₂ τ hT₂ g₂ Z₂ hZ₂' hB₂ hS₂'
  have sz₂ : Evolution.PresSize (Icc B₁.tIn τ) (n + 1) C₁ (Raw.Def46r.Ft B₂ κc D₂ N Z₂ j).th ∧
      Evolution.PresSize (Icc B₁.tIn τ) (n + 1) C₁ (Raw.Def46r.Ft B₂ κc D₂ N Z₂ j).om := by
        rw [htIn]; exact sz₂'
  have le1 : n + (2 * p.M + 1) ≤ n + (2 * p.M + 2) := by omega
  have df := hlp B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB
    (Evolution.reg_aux_levelsSize_order le1 hS₁) (Evolution.reg_aux_levelsSize_order le1 hS₂) hD
  have hnp₁ := reg_nextPiece_pkg g₁ N hZ₁
  have hnp₂ := reg_nextPiece_pkg g₂ N hZ₂'
  have hnb₁ := reg_nextPiece_band B₁ κc D₁ N hB
  have hnb₂ := reg_nextPiece_band B₂ κc D₂ N hB₂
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
      Analysis.cnorm n (fun x ↦ (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).th.g l q s x -
          (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).th.g l q s x) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁) * (βd + δ)) ∧
        Analysis.cnorm n (fun x ↦ (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).om.g l q s x -
          (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).om.g l q s x) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁) * (βd + δ)) := by
    intro l q s hs
    by_cases hl : l ≤ 2 * Lmax
    · have hb := hLd l B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA g₁.planar g₂.planar
          δ hδ hcl.planar
        (Layer.Pres2.neg (Raw.Def46r.Ft B₁ κc D₁ N Z₁ j))
          (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D₂ N Z₂ j)) C₁ (Lf * (βd + δ)) hC₁
        (mul_nonneg hLf hnn) (Evolution.reg_neg_pkg hF₁.1) (Evolution.reg_neg_pkg hF₁.2)
          (Evolution.reg_neg_pkg hF₂th)
          (Evolution.reg_neg_pkg hF₂om)
        (Evolution.reg_neg_size sz₁.1) (Evolution.reg_neg_size sz₁.2) (Evolution.reg_neg_size sz₂.1)
          (Evolution.reg_neg_size sz₂.2)
        (Evolution.reg_neg_lip df.1) (Evolution.reg_neg_lip df.2) q s hs
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal (hbound l hl)),
          hb.2.trans (ENNReal.ofReal_le_ofReal (hbound l hl))⟩
    · push Not at hl
      have hs₂ : s ∈ Icc B₂.tIn τ := htIn ▸ hs
      have e1 : (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).th.g l q s = fun _ ↦ 0 :=
        funext (hnp₁.1.clean l (lt_of_le_of_lt hnb₁.1 hl) q s hs)
      have e2 : (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).om.g l q s = fun _ ↦ 0 :=
        funext (hnp₁.2.clean l (lt_of_le_of_lt hnb₁.2 hl) q s hs)
      have e3 : (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).th.g l q s = fun _ ↦ 0 :=
        funext (hnp₂.1.clean l (lt_of_le_of_lt hnb₂.1 hl) q s hs₂)
      have e4 : (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).om.g l q s = fun _ ↦ 0 :=
        funext (hnp₂.2.clean l (lt_of_le_of_lt hnb₂.2 hl) q s hs₂)
      have h0 :=
        (Evolution.reg_zero (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) n
        ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * (Lf + C₁) * (βd + δ))).2.1 0 0 s hs
      simp only [e1, e2, e3, e4, sub_zero]
      exact ⟨h0, h0⟩
  have eL : (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).th.L =
      (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).th.L ∧
      (Raw.Def46r.nextPiece B₁ κc D₁ N Z₁ j).om.L =
        (Raw.Def46r.nextPiece B₂ κc D₂ N Z₂ j).om.L := by
    simp only [Raw.Def46r.nextPiece, Evolution.Raw.duhamel, Layer.Pres2.neg, Analysis.Pres.neg]
    rw [df.1.1, df.2.1]
    exact ⟨rfl, rfl⟩
  exact ⟨⟨eL.1, fun l q s hs ↦ (key l q s hs).1⟩, ⟨eL.2, fun l q s hs ↦ (key l q s hs).2⟩⟩

/-- On regular ring data every piece of the raw ring layer stays in the regularity package
`PresPkg`. -/
theorem reg_pieceFamR_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ} {g : RingGeom}
    {B : BgR g} {D : Evolution.KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (Nprev : ℝ) (j i : ℕ) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.pieceFam Pr p B κc D Nprev j i).th ∧
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.pieceFam Pr p B κc D Nprev j i).om := by
  induction j generalizing i with
  | zero =>
    have h0 :=
      (Evolution.reg_zero (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) 0 0).1
    exact ⟨h0, h0⟩
  | succ j ih =>
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ih i
    · exact Evolution.reg_mainPiece_pkg h.planar Nprev
    · exact reg_nextPiece_pkg h p.N ⟨fun i _ ↦ (ih i).1, fun i _ ↦ (ih i).2⟩
    · have h0 :=
        (Evolution.reg_zero (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) 0 0).1
      exact ⟨h0, h0⟩

/-- The main piece has one harmonic in its swirl and in its vorticity. -/
private theorem reg_pieceFamR_band_s_pot_6_aux_main (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {g : RingGeom}
    (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (Nprev : ℝ) :
    (Raw.mainPiece Pr p B κc D Nprev).th.L = 1 ∧ (Raw.mainPiece Pr p B κc D Nprev).om.L = 1 :=
  Evolution.reg_mainPiece_band Pr p B.toBackground κc D Nprev

/-- Every piece of the raw ring layer has a bounded number of harmonics. -/
theorem reg_pieceFamR_band (Pr : Layer.Profiles) (p : Layer.LayerParams) (j : ℕ) :
    ∃ Lb : ℕ, ∀ (g : RingGeom) (κc : ℝ) (B : BgR g) (D : Evolution.KinData p.M) (Nprev : ℝ) (i : ℕ),
      (Raw.pieceFam Pr p B κc D Nprev j i).th.L ≤ Lb ∧
      (Raw.pieceFam Pr p B κc D Nprev j i).om.L ≤ Lb := by
  induction j with
  | zero => exact ⟨0, fun g κc B D Nprev i ↦ by
    simp [Raw.pieceFam, Layer.Pres2.zero, Analysis.Pres.zero]⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := ih
    refine ⟨max Lb (max 1 (2 * Lb)), fun g κc B D Nprev i ↦ ?_⟩
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ⟨(hLb g κc B D Nprev i).1.trans (le_max_left _ _),
          (hLb g κc B D Nprev i).2.trans (le_max_left _ _)⟩
    · obtain ⟨e1, e2⟩ := reg_pieceFamR_band_s_pot_6_aux_main Pr p B κc D Nprev
      exact ⟨e1 ▸ (le_max_left _ _).trans (le_max_right _ _),
          e2 ▸ (le_max_left _ _).trans (le_max_right _ _)⟩
    · have hb := reg_nextPiece_band B κc D p.N (Lmax := Lb)
          (Z := Raw.pieceFam Pr p B κc D Nprev j) (j := j)
        ⟨fun i _ ↦ (hLb g κc B D Nprev i).1, fun i _ ↦ (hLb g κc B D Nprev i).2⟩
      exact ⟨hb.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
        hb.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · simp [Layer.Pres2.zero, Analysis.Pres.zero]

/-- On regular data all pieces of a raw ring layer are in the regularity package. -/
theorem reg_pieceFamR_size_s_pot_6_aux_levelsPkg {Pr : Layer.Profiles}
    {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (Nprev : ℝ) (j j' : ℕ) :
    Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.pieceFam Pr p B κc D Nprev j) j' :=
  ⟨fun i _ ↦ (reg_pieceFamR_pkg h Nprev j i).1, fun i _ ↦ (reg_pieceFamR_pkg h Nprev j i).2⟩

/-- Size bound: on regular ring data every piece of the raw ring layer has `C^n` size at most a
constant depending only on the parameters. -/
theorem reg_pieceFamR_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ i : ℕ, i ≤ j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.pieceFam Pr p B κc D Nprev j i).th ∧
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.pieceFam Pr p B κc D Nprev j i).om := by
  induction j generalizing n with
  | zero =>
    refine ⟨0, le_rfl, fun B D τ _ _ i _ ↦ ?_⟩
    have h0 :=
      (Evolution.reg_zero (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) n 0).2.1
    simp only [Raw.pieceFam]
    exact ⟨h0, h0⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := reg_pieceFamR_band Pr p j
    obtain ⟨C₀, hC₀, hC₀s⟩ := ih n
    obtain ⟨C₁, hC₁, hC₁s⟩ := ih (n + (2 * p.M + 1))
    obtain ⟨Cm, _, hCms⟩ := Evolution.reg_mainPiece_size Pr p κc Nprev T R γ c r₀ n
    obtain ⟨Cn, _, hCns⟩ := reg_nextPiece_size g Pr p κc p.N T R γ c r₀ Lb j n C₁
    refine ⟨max C₀ (max Cm Cn), le_max_of_le_left hC₀, fun B D τ hT h i _ ↦ ?_⟩
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ⟨reg_aux_presSize_le (hC₀s B D τ hT h i h1).1 (le_max_left _ _),
          reg_aux_presSize_le (hC₀s B D τ hT h i h1).2 (le_max_left _ _)⟩
    · exact ⟨reg_aux_presSize_le (hCms B.toBackground D τ hT h.planar).1
          ((le_max_left _ _).trans (le_max_right _ _)),
        reg_aux_presSize_le (hCms B.toBackground D τ hT h.planar).2
          ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hs := hCns B D τ hT h (Raw.pieceFam Pr p B κc D Nprev j)
          (reg_pieceFamR_size_s_pot_6_aux_levelsPkg h Nprev j j)
        ⟨fun i _ ↦ (hLb g κc B D Nprev i).1, fun i _ ↦ (hLb g κc B D Nprev i).2⟩
        ⟨fun i hi ↦ (hC₁s B D τ hT h i hi).1, fun i hi ↦ (hC₁s B D τ hT h i hi).2⟩
      exact ⟨reg_aux_presSize_le hs.1 ((le_max_right _ _).trans (le_max_right _ _)),
        reg_aux_presSize_le hs.2 ((le_max_right _ _).trans (le_max_right _ _))⟩
    · have h0 := (Evolution.reg_zero (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) n
          (max C₀ (max Cm Cn))).2.1
      exact ⟨h0, h0⟩

/-- Lipschitz bound: for `δ`-close regular ring data the pieces of the two raw layers differ in
`C^n` by at most `Lc δ`. -/
private theorem reg_pieceFamR_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (j n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ i : ℕ, i ≤ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * δ) (Raw.pieceFam Pr p B₁ κc D₁ Nprev j i).th
        (Raw.pieceFam Pr p B₂ κc D₂ Nprev j i).th ∧
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * δ) (Raw.pieceFam Pr p B₁ κc D₁ Nprev j i).om
        (Raw.pieceFam Pr p B₂ κc D₂ Nprev j i).om := by
  induction j generalizing n with
  | zero =>
    refine ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ _ _ _ _ _ δ _ _ i _ ↦ ?_⟩
    have h0 :=
      (Evolution.reg_zero (Icc B₁.tIn τ)
          (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) n (0 * δ)).2.2
    simp only [Raw.pieceFam]
    exact ⟨h0, h0⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := reg_pieceFamR_band Pr p j
    obtain ⟨L₀, hL₀, hL₀s⟩ := ih n
    obtain ⟨L₁, hL₁, hL₁s⟩ := ih (n + (2 * p.M + 1))
    obtain ⟨C₂, hC₂, hC₂s⟩ := reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j (n + (2 * p.M + 2))
    obtain ⟨Lm, _, hLms⟩ := Evolution.reg_mainPiece_lip Pr p κc Nprev T R γ c r₀ n
    obtain ⟨Ln, _, hLns⟩ := reg_nextPiece_lip g Pr p κc p.N T R γ c r₀ Lb j n C₂
    refine ⟨max L₀ (max Lm (Ln * (L₁ + 1))), le_max_of_le_left hL₀,
      fun B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i _ ↦ ?_⟩
    have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
    have eI : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [htIn]
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · have hd := hL₀s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i h1
      exact ⟨reg_aux_presDiff_le hd.1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ),
        reg_aux_presDiff_le hd.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)⟩
    · have hd := hLms B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA h₁.planar h₂.planar
          δ hδ hcl.planar
      exact ⟨reg_aux_presDiff_le hd.1
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ),
        reg_aux_presDiff_le hd.2 (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) hδ)⟩
    · have hpk₂ : Evolution.LevelsPkg (Icc B₁.tIn τ)
          (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
          (Raw.pieceFam Pr p B₂ κc D₂ Nprev j) j :=
        eI ▸ reg_pieceFamR_size_s_pot_6_aux_levelsPkg h₂ Nprev j j
      have hsz₂ : Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) C₂
          (Raw.pieceFam Pr p B₂ κc D₂ Nprev j) j :=
        eI ▸ ⟨fun i hi ↦ (hC₂s B₂ D₂ τ hT₂ h₂ i hi).1, fun i hi ↦ (hC₂s B₂ D₂ τ hT₂ h₂ i hi).2⟩
      have hd := hLns B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl (Raw.pieceFam Pr p B₁ κc D₁ Nprev j)
        (Raw.pieceFam Pr p B₂ κc D₂ Nprev j) (L₁ * δ) (mul_nonneg hL₁ hδ)
          (reg_pieceFamR_size_s_pot_6_aux_levelsPkg h₁ Nprev j j)
        hpk₂ ⟨fun i _ ↦ (hLb g κc B₁ D₁ Nprev i).1, fun i _ ↦ (hLb g κc B₁ D₁ Nprev i).2⟩
        ⟨fun i hi ↦ (hC₂s B₁ D₁ τ hT h₁ i hi).1, fun i hi ↦ (hC₂s B₁ D₁ τ hT h₁ i hi).2⟩ hsz₂
        ⟨fun i hi ↦ (hL₁s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i hi).1,
          fun i hi ↦ (hL₁s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i hi).2⟩
      have hle : Ln * (L₁ * δ + δ) ≤ max L₀ (max Lm (Ln * (L₁ + 1))) * δ := by
        have : Ln * (L₁ * δ + δ) = Ln * (L₁ + 1) * δ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ
      exact ⟨reg_aux_presDiff_le hd.1 hle, reg_aux_presDiff_le hd.2 hle⟩
    · have h0 :=
        (Evolution.reg_zero (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) n
        (max L₀ (max Lm (Ln * (L₁ + 1))) * δ)).2.2
      exact ⟨h0, h0⟩

/-- On regular ring data the layer swirl and the vorticity pieces are smooth families supported in
the disc of radius `γ ℓ`. -/
theorem reg_layerR_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (Nprev : ℝ) :
    Evolution.SmoothFam (Icc B.tIn τ) univ (Raw.GamLayer Pr p B κc D Nprev) ∧
    Evolution.SmoothFam (Icc B.tIn τ) univ (Raw.omPieces Pr p B κc D Nprev) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (Raw.GamLayer Pr p B κc D Nprev t) ⊆
        closedBall (0 : R2) (γ * p.ell) ∧
        tsupport (Raw.omPieces Pr p B κc D Nprev t) ⊆ closedBall (0 : R2) (γ * p.ell) := by
  have hpk := fun j ↦ reg_pieceFamR_pkg h Nprev j j
  have hT : ∀ j, Evolution.SmoothFam (Icc B.tIn τ) univ
      (Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j)) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t) ⊆
        closedBall (0 : R2) (γ * p.ell) :=
    fun j ↦ Evolution.reg_realTh_pkg h.planar p.N _ (hpk j).1
  have hO : ∀ j, Evolution.SmoothFam (Icc B.tIn τ) univ
      (Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j)) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t) ⊆
        closedBall (0 : R2) (γ * p.ell) :=
    fun j ↦ Evolution.reg_realOm_pkg h.planar p.N _ (hpk j).2
  refine ⟨?_, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · change Evolution.SmoothFam (Icc B.tIn τ) univ
      (fun t x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x)
    exact Evolution.smoothFam_sum isOpen_univ _ (fun j ↦
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j))
      fun j _ ↦ (hT j).1
  · change Evolution.SmoothFam (Icc B.tIn τ) univ
      (fun t x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x)
    exact Evolution.smoothFam_sum isOpen_univ _ (fun j ↦
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j))
      fun j _ ↦ (hO j).1
  · change tsupport
      (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) ⊆ _
    exact tsupport_finset_sum_subset _ (fun j ↦
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t) _
      fun j _ ↦ (hT j).2 t ht
  · change tsupport
      (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) ⊆ _
    exact tsupport_finset_sum_subset _ (fun j ↦
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t) _
      fun j _ ↦ (hO j).2 t ht

/-- Size bound for the raw ring layer swirl and vorticity pieces in `C^n`. -/
theorem reg_layerR_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n (Raw.GamLayer Pr p B κc D Nprev t) ≤ ENNReal.ofReal C ∧
        Analysis.cnorm n (Raw.omPieces Pr p B κc D Nprev t) ≤ ENNReal.ofReal C := by
  choose Cp hCp0 hCp using fun j ↦ reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j n
  choose Lb hLb using fun j ↦ reg_pieceFamR_band Pr p j
  choose Cr hCr0 hCr using fun j ↦ Evolution.reg_realTh_size Pr p κc p.N T R γ c r₀ (Lb j) n
  choose Co hCo0 hCo using fun j ↦ Evolution.reg_realOm_size Pr p κc p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), (Cr j + Co j) * Cp j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (add_nonneg (hCr0 j) (hCo0 j)) (hCp0 j), ?_⟩
  intro B D τ hT h t ht
  have hpk := fun j ↦ reg_pieceFamR_pkg h Nprev j j
  have hle1 : ∀ j, Cr j * Cp j ≤ (Cr j + Co j) * Cp j := fun j ↦
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hCo0 j)) (hCp0 j)
  have hle2 : ∀ j, Co j * Cp j ≤ (Cr j + Co j) * Cp j := fun j ↦
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hCr0 j)) (hCp0 j)
  constructor
  · change Analysis.cnorm n
      (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) ≤ _
    rw [← Analysis.cnormOn_univ]
    refine Evolution.cnormOn_sum_le isOpen_univ _ (fun j ↦
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t)
      (fun j _ ↦ (Evolution.reg_realTh_pkg h.planar p.N _ (hpk j).1).1.smooth t ht) _
      (fun j _ ↦ mul_nonneg (add_nonneg (hCr0 j) (hCo0 j)) (hCp0 j)) fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    exact (hCr j B.toBackground D τ hT h.planar _ (Cp j) (hCp0 j)
        (hLb j g κc B D Nprev j).1 (hpk j).1
      (hCp j B D τ hT h j le_rfl).1 t ht).trans (ENNReal.ofReal_le_ofReal (hle1 j))
  · change Analysis.cnorm n
      (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) ≤ _
    rw [← Analysis.cnormOn_univ]
    refine Evolution.cnormOn_sum_le isOpen_univ _ (fun j ↦
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t)
      (fun j _ ↦ (Evolution.reg_realOm_pkg h.planar p.N _ (hpk j).2).1.smooth t ht) _
      (fun j _ ↦ mul_nonneg (add_nonneg (hCr0 j) (hCo0 j)) (hCp0 j)) fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    exact (hCo j B.toBackground D τ hT h.planar _ (Cp j) (hCp0 j)
        (hLb j g κc B D Nprev j).2 (hpk j).2
      (hCp j B D τ hT h j le_rfl).2 t ht).trans (ENNReal.ofReal_le_ofReal (hle2 j))

/-- Lipschitz bound for the raw ring layer swirl and vorticity pieces under `δ`-close regular
data. -/
theorem reg_layerR_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ Raw.GamLayer Pr p B₁ κc D₁ Nprev t x -
          Raw.GamLayer Pr p B₂ κc D₂ Nprev t x) ≤
          ENNReal.ofReal (Lc * δ) ∧
        Analysis.cnorm n (fun x ↦ Raw.omPieces Pr p B₁ κc D₁ Nprev t x -
          Raw.omPieces Pr p B₂ κc D₂ Nprev t x) ≤
          ENNReal.ofReal (Lc * δ) := by
  choose Cp hCp0 hCp using fun j ↦ reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j n
  choose Lp hLp0 hLp using fun j ↦ reg_pieceFamR_lip g Pr p κc Nprev T R γ c r₀ j n
  choose Lb hLb using fun j ↦ reg_pieceFamR_band Pr p j
  choose Lr hLr0 hLr using fun j ↦ Evolution.reg_realTh_lip Pr p κc p.N T R γ c r₀ (Lb j) n
  choose Lo hLo0 hLo using fun j ↦ Evolution.reg_realOm_lip Pr p κc p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), (Lr j + Lo j) * (Lp j + Cp j),
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (add_nonneg (hLr0 j) (hLo0 j)) (add_nonneg (hLp0 j) (hCp0 j)), ?_⟩
  intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
  have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
  have hpk₁ := fun j ↦ reg_pieceFamR_pkg h₁ Nprev j j
  have hpk₂' := fun j ↦ reg_pieceFamR_pkg h₂ Nprev j j
  have hpkT₂ : ∀ j, Evolution.PresPkg (Icc B₁.tIn τ)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Raw.piece Pr p B₂ κc D₂ Nprev j).th := by
    intro j; rw [htIn]; exact (hpk₂' j).1
  have hpkO₂ : ∀ j, Evolution.PresPkg (Icc B₁.tIn τ)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Raw.piece Pr p B₂ κc D₂ Nprev j).om := by
    intro j; rw [htIn]; exact (hpk₂' j).2
  have hszT₂ : ∀ j, Evolution.PresSize (Icc B₁.tIn τ) n (Cp j)
      (Raw.piece Pr p B₂ κc D₂ Nprev j).th := by
    intro j; rw [htIn]; exact (hCp j B₂ D₂ τ (htIn ▸ hT) h₂ j le_rfl).1
  have hszO₂ : ∀ j, Evolution.PresSize (Icc B₁.tIn τ) n (Cp j)
      (Raw.piece Pr p B₂ κc D₂ Nprev j).om := by
    intro j; rw [htIn]; exact (hCp j B₂ D₂ τ (htIn ▸ hT) h₂ j le_rfl).2
  have hw : ∀ j, 0 ≤ (Lr j + Lo j) * (Lp j + Cp j) * δ := fun j ↦
    mul_nonneg (mul_nonneg (add_nonneg (hLr0 j) (hLo0 j)) (add_nonneg (hLp0 j) (hCp0 j))) hδ
  have hmono : ∀ j (Lx : ℝ), 0 ≤ Lx → Lx ≤ Lr j + Lo j →
      Lx * (Lp j * δ + Cp j * δ) ≤ (Lr j + Lo j) * (Lp j + Cp j) * δ := by
    intro j Lx _ hLx
    have e : (Lr j + Lo j) * (Lp j + Cp j) * δ = (Lr j + Lo j) * (Lp j * δ + Cp j * δ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hLx (by have := hLp0 j; have := hCp0 j; positivity)
  constructor
  · have heq : (fun x ↦ Raw.GamLayer Pr p B₁ κc D₁ Nprev t x -
        Raw.GamLayer Pr p B₂ κc D₂ Nprev t x) =
        fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
          (Layer.Pres2.realTh D₁.X p.N (Raw.piece Pr p B₁ κc D₁ Nprev j) t x -
          Layer.Pres2.realTh D₂.X p.N (Raw.piece Pr p B₂ κc D₂ Nprev j) t x) := by
      funext x; simp only [Raw.GamLayer, Finset.sum_sub_distrib]
    rw [heq, ← Analysis.cnormOn_univ, Finset.sum_mul]
    refine Evolution.cnormOn_sum_le isOpen_univ _
      (fun j x ↦ Layer.Pres2.realTh D₁.X p.N (Raw.piece Pr p B₁ κc D₁ Nprev j) t x -
        Layer.Pres2.realTh D₂.X p.N (Raw.piece Pr p B₂ κc D₂ Nprev j) t x)
      (fun j _ ↦ ((Evolution.reg_realTh_pkg h₁.planar p.N _ (hpk₁ j).1).1.smooth t ht).sub
        ((Evolution.reg_realTh_pkg h₂.planar p.N _ (hpk₂' j).1).1.smooth t ht₂)) _
      (fun j _ ↦ hw j) fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    have key := hLr j B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA h₁.planar h₂.planar δ hδ
        hclose.planar _ _ (Cp j)
      (Lp j * δ) (hCp0 j) (mul_nonneg (hLp0 j) hδ) (hLb j g κc B₁ D₁ Nprev j).1 (hpk₁ j).1 (hpkT₂ j)
      (hCp j B₁ D₁ τ hT h₁ j le_rfl).1 (hszT₂ j)
        (hLp j B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose j le_rfl).1 t ht
    exact key.trans (ENNReal.ofReal_le_ofReal
        (hmono j (Lr j) (hLr0 j) (le_add_of_nonneg_right (hLo0 j))))
  · have heq : (fun x ↦ Raw.omPieces Pr p B₁ κc D₁ Nprev t x -
        Raw.omPieces Pr p B₂ κc D₂ Nprev t x) =
        fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
          (Layer.Pres2.realOm D₁.X p.N (Raw.piece Pr p B₁ κc D₁ Nprev j) t x -
          Layer.Pres2.realOm D₂.X p.N (Raw.piece Pr p B₂ κc D₂ Nprev j) t x) := by
      funext x; simp only [Raw.omPieces, Finset.sum_sub_distrib]
    rw [heq, ← Analysis.cnormOn_univ, Finset.sum_mul]
    refine Evolution.cnormOn_sum_le isOpen_univ _
      (fun j x ↦ Layer.Pres2.realOm D₁.X p.N (Raw.piece Pr p B₁ κc D₁ Nprev j) t x -
        Layer.Pres2.realOm D₂.X p.N (Raw.piece Pr p B₂ κc D₂ Nprev j) t x)
      (fun j _ ↦ ((Evolution.reg_realOm_pkg h₁.planar p.N _ (hpk₁ j).2).1.smooth t ht).sub
        ((Evolution.reg_realOm_pkg h₂.planar p.N _ (hpk₂' j).2).1.smooth t ht₂)) _
      (fun j _ ↦ hw j) fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    have key := hLo j B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA h₁.planar h₂.planar δ hδ
        hclose.planar _ _ (Cp j)
      (Lp j * δ) (hCp0 j) (mul_nonneg (hLp0 j) hδ) (hLb j g κc B₁ D₁ Nprev j).2 (hpk₁ j).2 (hpkO₂ j)
      (hCp j B₁ D₁ τ hT h₁ j le_rfl).2 (hszO₂ j)
        (hLp j B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose j le_rfl).2 t ht
    exact key.trans (ENNReal.ofReal_le_ofReal
        (hmono j (Lo j) (hLo0 j) (le_add_of_nonneg_left (hLr0 j))))

/-- The mean correction coefficient is bounded and `Lc`-Lipschitz in the data. -/
private theorem reg_corrCoeffR (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) :
    ∃ C Lc : ℝ, 0 ≤ C ∧ 0 ≤ Lc ∧
      (∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
        RegDataR Pr p κc B D τ R γ c r₀ →
        ContinuousOn (Raw.corrCoeff Pr p B κc D Nprev) (Icc B.tIn τ) ∧
        ∀ t ∈ Icc B.tIn τ, |Raw.corrCoeff Pr p B κc D Nprev t| ≤ C) ∧
      (∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
        B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D₁ τ R γ c r₀ →
        RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
        ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
          |Raw.corrCoeff Pr p B₁ κc D₁ Nprev t -
              Raw.corrCoeff Pr p B₂ κc D₂ Nprev t| ≤ Lc * δ) := by
  obtain ⟨C0, hC0, hS⟩ := reg_layerR_size g Pr p κc Nprev T R γ c r₀ 0
  obtain ⟨L0, hL0, hLip⟩ := reg_layerR_lip g Pr p κc Nprev T R γ c r₀ 0
  set V : ℝ := (volume (Metric.closedBall (0 : R2) (γ * p.ell))).toReal
  refine ⟨V * C0, V * L0, mul_nonneg ENNReal.toReal_nonneg hC0,
      mul_nonneg ENNReal.toReal_nonneg hL0, ?_, ?_⟩
  · intro B D τ hT h
    obtain ⟨-, hfam, hsup⟩ := reg_layerR_pkg h Nprev
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change ContinuousOn (fun t ↦ -(∫ x, Raw.omPieces Pr p B κc D Nprev t x)) (Icc B.tIn τ)
      exact (Evolution.continuousOn_integral_fam (γ * p.ell) hfam
        (fun t ht ↦ Evolution.reg_corrCoeff_aux1 (hsup t ht).2)).neg
    · change |-(∫ x, Raw.omPieces Pr p B κc D Nprev t x)| ≤ V * C0
      rw [abs_neg]
      exact Evolution.abs_integral_le_of_support _ _ _ (Evolution.reg_corrCoeff_aux1 (hsup t ht).2)
        (fun x ↦ Evolution.reg_corrCoeff_aux3 hC0 (hS B D τ hT h t ht).2 x)
  · intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    obtain ⟨-, hfam₁, hsup₁⟩ := reg_layerR_pkg h₁ Nprev
    obtain ⟨-, hfam₂, hsup₂⟩ := reg_layerR_pkg h₂ Nprev
    have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
    have c₁ := Evolution.reg_corrCoeff_aux4 hfam₁ ht
    have c₂ := Evolution.reg_corrCoeff_aux4 hfam₂ ht₂
    change |-(∫ x, Raw.omPieces Pr p B₁ κc D₁ Nprev t x) -
        -(∫ x, Raw.omPieces Pr p B₂ κc D₂ Nprev t x)|
      ≤ V * L0 * δ
    rw [neg_sub_neg, ← integral_sub (Evolution.reg_corrCoeff_aux2 c₂ (hsup₂ t ht₂).2)
        (Evolution.reg_corrCoeff_aux2 c₁ (hsup₁ t ht).2),
      mul_assoc]
    refine Evolution.abs_integral_le_of_support _ _ _ (fun x hx ↦ ?_) (fun x ↦ ?_)
    · simp only [Evolution.reg_corrCoeff_aux1 (hsup₁ t ht).2 x hx,
          Evolution.reg_corrCoeff_aux1 (hsup₂ t ht₂).2 x hx, sub_zero]
    · rw [abs_sub_comm]
      exact Evolution.reg_corrCoeff_aux3 (mul_nonneg hL0 hδ)
          (hLip B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht).2 x

/-- A corrector bump has finite `C^n` norm. -/
theorem reg_omLayerR_s_lit3_1_aux2 {g : RingGeom} {χ : R2 → ℝ}
    (hχ : Layer.IsCorrectorBumpN g χ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ Analysis.cnormOn univ n χ ≤ ENNReal.ofReal K := by
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have h : Analysis.cnorm n χ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχ.smooth.of_le (by exact_mod_cast le_top)) hc).ne
  exact ⟨(Analysis.cnorm n χ).toReal, ENNReal.toReal_nonneg,
      by rw [Analysis.cnormOn_univ, ENNReal.ofReal_toReal h]⟩

/-- The corrected layer vorticity is bounded in `C^n` and `Lc`-Lipschitz in the data. -/
theorem reg_omLayerR (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (n : ℕ)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ C Lc : ℝ, 0 ≤ C ∧ 0 ≤ Lc ∧
      (∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
        RegDataR Pr p κc B D τ R γ c r₀ →
        Evolution.SmoothFam (Icc B.tIn τ) univ (Raw.omLayer Pr p χ₀ B κc D Nprev) ∧
        ∀ t ∈ Icc B.tIn τ, tsupport (Raw.omLayer Pr p χ₀ B κc D Nprev t) ⊆
            closedBall (0 : R2) (γ * p.ell) ∪ closedBall (0 : R2) (g.R₀ / 2) ∧
          Analysis.cnorm n (Raw.omLayer Pr p χ₀ B κc D Nprev t) ≤ ENNReal.ofReal C) ∧
      (∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
        B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D₁ τ R γ c r₀ →
        RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
        ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
          Analysis.cnorm n (fun x ↦ Raw.omLayer Pr p χ₀ B₁ κc D₁ Nprev t x -
            Raw.omLayer Pr p χ₀ B₂ κc D₂ Nprev t x) ≤
            ENNReal.ofReal (Lc * δ)) := by
  obtain ⟨Cp, hCp, hSp⟩ := reg_layerR_size g Pr p κc Nprev T R γ c r₀ n
  obtain ⟨Lp, hLp, hLipp⟩ := reg_layerR_lip g Pr p κc Nprev T R γ c r₀ n
  obtain ⟨Cc, Lc, hCc, hLc, hc1, hc2⟩ := reg_corrCoeffR g Pr p κc Nprev T R γ c r₀
  obtain ⟨K, hK, hχK⟩ := reg_omLayerR_s_lit3_1_aux2 hχ n
  have hχs : ContDiffOn ℝ ∞ χ₀ univ := hχ.smooth.contDiffOn
  have hχsupp : tsupport χ₀ ⊆ closedBall (0 : R2) (g.R₀ / 2) :=
    hχ.supp.trans Metric.ball_subset_closedBall
  refine ⟨Cp + Cc * K, Lp + Lc * K, by positivity, by positivity, ?_, ?_⟩
  · intro B D τ hT h
    obtain ⟨-, hfam, hsup⟩ := reg_layerR_pkg h Nprev
    obtain ⟨hcont, hcbd⟩ := hc1 B D τ hT h
    refine ⟨?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · change Evolution.SmoothFam (Icc B.tIn τ) univ
        (fun t x ↦ Raw.omPieces Pr p B κc D Nprev t x + Raw.corrCoeff Pr p B κc D Nprev t * χ₀ x)
      exact Evolution.smoothFam_add isOpen_univ hfam
        (Evolution.smoothFam_mul isOpen_univ (Evolution.smoothFam_const univ hcont)
          (Evolution.smoothFam_fixed _ _ hχ.smooth))
    · change tsupport (fun x ↦ Raw.omPieces Pr p B κc D Nprev t x +
          Raw.corrCoeff Pr p B κc D Nprev t * χ₀ x) ⊆ _
      exact (reg_thetaLayer_pkg_aux1 _ _).trans
        (union_subset_union (hsup t ht).2 (tsupport_mul_subset_right.trans hχsupp))
    · change Analysis.cnorm n (fun x ↦
          Raw.omPieces Pr p B κc D Nprev t x + Raw.corrCoeff Pr p B κc D Nprev t * χ₀ x) ≤ _
      rw [← Analysis.cnormOn_univ]
      have h1 : Analysis.cnormOn univ n (Raw.omPieces Pr p B κc D Nprev t) ≤ ENNReal.ofReal Cp := by
        rw [Analysis.cnormOn_univ]; exact (hSp B D τ hT h t ht).2
      have h2 := Evolution.cnormOn_const_mul_le (Raw.corrCoeff Pr p B κc D Nprev t) hχK
      refine (Evolution.cnormOn_add_le isOpen_univ (hfam.smooth t ht) (contDiffOn_const.mul hχs) hCp
        (mul_nonneg (abs_nonneg _) hK) h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [hcbd t ht]
  · intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    obtain ⟨-, hfam₁, -⟩ := reg_layerR_pkg h₁ Nprev
    obtain ⟨-, hfam₂, -⟩ := reg_layerR_pkg h₂ Nprev
    have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
    have heq : (fun x ↦ Raw.omLayer Pr p χ₀ B₁ κc D₁ Nprev t x -
        Raw.omLayer Pr p χ₀ B₂ κc D₂ Nprev t x) =
        fun x ↦ (Raw.omPieces Pr p B₁ κc D₁ Nprev t x - Raw.omPieces Pr p B₂ κc D₂ Nprev t x) +
          (Raw.corrCoeff Pr p B₁ κc D₁ Nprev t - Raw.corrCoeff Pr p B₂ κc D₂ Nprev t) * χ₀ x := by
      funext x; simp only [Raw.omLayer]; ring
    rw [heq, ← Analysis.cnormOn_univ]
    have h1 : Analysis.cnormOn univ n
        (fun x ↦ Raw.omPieces Pr p B₁ κc D₁ Nprev t x - Raw.omPieces Pr p B₂ κc D₂ Nprev t x) ≤
          ENNReal.ofReal (Lp * δ) := by
      rw [Analysis.cnormOn_univ]; exact (hLipp B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht).2
    have h2 := Evolution.cnormOn_const_mul_le
      (Raw.corrCoeff Pr p B₁ κc D₁ Nprev t - Raw.corrCoeff Pr p B₂ κc D₂ Nprev t) hχK
    refine (Evolution.cnormOn_add_le isOpen_univ ((hfam₁.smooth t ht).sub (hfam₂.smooth t ht₂))
      (contDiffOn_const.mul hχs) (mul_nonneg hLp hδ) (mul_nonneg (abs_nonneg _) hK) h1 h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := hc2 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    nlinarith

/-- The gradient `G` of a ring background is its first jet. -/
private theorem reg_adbdOf_s_lit3_1_aux_G {g : RingGeom} (B : BgR g) (t : ℝ) :
    B.G t 0 = B.toBackground.jTh 1 0 t ∧ B.G t 1 = B.toBackground.jTh 0 1 t :=
  Evolution.reg_bgScalars_fam_aux_G B.toBackground t

/-- The dressing coefficients `adOf`, `bdOf` are bounded and `Lc`-Lipschitz in the data. -/
theorem reg_adbdOf (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc T R γ c r₀ : ℝ) :
    ∃ C Lc : ℝ, 0 ≤ C ∧ 0 ≤ Lc ∧
      (∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
        RegDataR Pr p κc B D τ R γ c r₀ →
        ContinuousOn (Raw.adOf B D) (Icc B.tIn τ) ∧ ContinuousOn (Raw.bdOf B κc D) (Icc B.tIn τ) ∧
        ∀ t ∈ Icc B.tIn τ, |Raw.adOf B D t| ≤ C ∧ |Raw.bdOf B κc D t| ≤ C) ∧
      (∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
        B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D₁ τ R γ c r₀ →
        RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
        ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
          |Raw.adOf B₁ D₁ t - Raw.adOf B₂ D₂ t| ≤ Lc * δ ∧
              |Raw.bdOf B₁ κc D₁ t - Raw.bdOf B₂ κc D₂ t| ≤ Lc * δ) := by
  classical
  obtain ⟨Cκ, hCκ0, hκ⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ 0
  obtain ⟨Lκ, hLκ0, hκL⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ 0
  by_cases hc : 0 < c
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, fun B D τ _ h ↦ absurd h.planar.c_pos hc,
        fun B₁ B₂ D₁ D₂ τ _ _ _ h₁ ↦ absurd h₁.planar.c_pos hc⟩
  by_cases hκc : 0 < κc
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, fun B D τ _ h ↦ absurd h.planar.κ_pos hκc,
        fun B₁ B₂ D₁ D₂ τ _ _ _ h₁ ↦ absurd h₁.planar.κ_pos hκc⟩
  obtain ⟨La, hLa0, hLa⟩ := Evolution.aFun_lipschitz c (2 * |R|) hc
  refine ⟨La + 2 * |R| * Cκ / κc, La * 4 + (2 * Cκ + 2 * |R| * Lκ) / κc, by positivity,
      by positivity, ?_, ?_⟩
  · intro B D τ hT h
    have hP := h.planar
    have hM : 1 ≤ p.M := reg_solOp_size_aux_M p
    have hξc : ContinuousOn (fun t ↦ Layer.xiN D.Xt t) (Icc B.tIn τ) :=
      (Evolution.reg_uFrPres_pkg_aux_linVec_cont p.M).comp_continuousOn hP.Xt_cont
    have hGc : ContinuousOn (fun t ↦ B.G t) (Icc B.tIn τ) := by
      have h0 := (Evolution.reg_bgScalars_fam hP 0).2.2.2
      have h1 := (Evolution.reg_bgScalars_fam hP 1).2.2.2
      have : (fun t ↦ B.G t) = fun t ↦ (B.G t 0) • e 0 + (B.G t 1) • e 1 := by
        funext t; ext i; fin_cases i <;> simp [e]
      rw [this]
      exact (h0.smul continuousOn_const).add (h1.smul continuousOn_const)
    have hξ0 : ∀ t ∈ Icc B.tIn τ, Layer.xiN D.Xt t ≠ 0 := by
      intro t ht h0
      have := hP.xiN_bd t ht
      have e0 : Evolution.KinData.xiN D t = Layer.xiN D.Xt t := rfl
      rw [e0, h0, norm_zero] at this
      linarith
    have hA0 : B.Aflat ≠ 0 := by have := hP.Aflat; exact fun h0 ↦ by rw [h0] at this; linarith
    have hac : ContinuousOn (Raw.adOf B D) (Icc B.tIn τ) := by
      change ContinuousOn (fun t ↦ Layer.aCoef B.toBackground D.Xt t) (Icc B.tIn τ)
      have e1 : (fun t ↦ Layer.aCoef B.toBackground D.Xt t) = fun t ↦
          Evolution.aFun B.Aflat (Layer.xiN D.Xt t) (B.G t) := by
        rfl
      rw [e1]
      have h1 : ContinuousOn (fun q : R2 × R2 ↦ Evolution.aFun B.toBackground.Aflat q.1 q.2)
          {q | q.1 ≠ 0} :=
        Evolution.aFun_continuousOn B.toBackground.Aflat hA0
      have h2 : ContinuousOn (fun t ↦ (Layer.xiN D.Xt t, B.toBackground.G t)) (Icc B.tIn τ) :=
        hξc.prodMk hGc
      have hmaps : MapsTo (fun t ↦ (Layer.xiN D.Xt t, B.toBackground.G t)) (Icc B.tIn τ)
          {q : R2 × R2 | q.1 ≠ 0} :=
        fun t ht ↦ hξ0 t ht
      have hcomp : ContinuousOn ((fun q : R2 × R2 ↦ Evolution.aFun B.toBackground.Aflat q.1 q.2) ∘
          (fun t ↦ (Layer.xiN D.Xt t, B.toBackground.G t))) (Icc B.tIn τ) := h1.comp h2 hmaps
      exact hcomp
    have hrc : ContinuousOn B.rc (Icc B.tIn τ) := by
      change ContinuousOn (fun t ↦ g.rad (B.xc t)) (Icc B.tIn τ)
      have : Continuous (fun x : R2 ↦ g.rad x) := by
        unfold RingGeom.rad Ring3D.rr
        exact continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
      exact this.comp_continuousOn h.xc_cont
    have hrc0 : ∀ t ∈ Icc B.tIn τ, B.rc t ≠ 0 := by
      intro t ht
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h78⟩ := hκ B D τ hT h 0 t ht
      have hr : (0 : ℝ) < 7 * g.r₀ / 8 := by have := g.r₀_pos; linarith
      exact (lt_of_lt_of_le hr h78).ne'
    have hGamC : ContinuousOn B.GamC (Icc B.tIn τ) := by
      change ContinuousOn (fun t ↦ B.toBackground.jTh 0 0 t) (Icc B.tIn τ)
      exact hP.jTh_cont 0 0 (by omega)
    have hκC : ContinuousOn B.kappaC (Icc B.tIn τ) := by
      change ContinuousOn (fun t ↦ 2 * B.GamC t / B.rc t ^ 3) (Icc B.tIn τ)
      exact (continuousOn_const.mul hGamC).div (hrc.pow 3) fun t ht ↦ pow_ne_zero 3 (hrc0 t ht)
    have hbc : ContinuousOn (Raw.bdOf B κc D) (Icc B.tIn τ) := by
      change ContinuousOn (fun t ↦ Layer.bCoef D.Xt t * (B.kappaC t / κc)) (Icc B.tIn τ)
      have hb : ContinuousOn (fun t ↦ Layer.bCoef D.Xt t) (Icc B.tIn τ) := by
        change ContinuousOn (fun t ↦ Layer.xiN D.Xt t 0) (Icc B.tIn τ)
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp_continuousOn hξc
      exact hb.mul (hκC.div_const κc)
    refine ⟨hac, hbc, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have hξ := hP.xiN_bd t ht
      have e0 : Evolution.KinData.xiN D t = Layer.xiN D.Xt t := rfl
      rw [e0] at hξ
      have hξR : ‖Layer.xiN D.Xt t‖ ≤ 2 * |R| := by
        have := (Evolution.linVec_sub_le (D.Xt t) (D.Xt t)).2
        have hX := hP.Xt_bd t ht
        calc ‖Layer.xiN D.Xt t‖ = ‖Analysis.Poly.linVec (D.Xt t)‖ := rfl
          _ ≤ 2 * ‖D.Xt t‖ := this
          _ ≤ 2 * |R| := by nlinarith [le_abs_self R, norm_nonneg (D.Xt t)]
      have hGR : ‖B.G t‖ ≤ 2 * |R| := by
        obtain ⟨g0, g1⟩ := reg_adbdOf_s_lit3_1_aux_G B t
        have j1 := (hP.jets_bd t ht 1 0 (by omega)).1
        have j2 := (hP.jets_bd t ht 0 1 (by omega)).1
        calc ‖B.G t‖ ≤ |B.G t 0| + |B.G t 1| := BoussinesqBlowup.norm_le_abs_add_abs _
          _ ≤ R + R := by rw [g0, g1]; exact add_le_add j1 j2
          _ ≤ 2 * |R| := by linarith [le_abs_self R]
      have := (hLa B.Aflat hP.Aflat _ _ _ _ hξ hξR hξ hξR hGR hGR).1
      change |Layer.aCoef B.toBackground D.Xt t| ≤ _
      rw [(Evolution.aCoef_eq_aFun B.toBackground D.Xt t).1]
      have h2 : 0 ≤ 2 * |R| * Cκ / κc := by positivity
      linarith
    · have hξR : ‖Layer.xiN D.Xt t‖ ≤ 2 * |R| := by
        have := (Evolution.linVec_sub_le (D.Xt t) (D.Xt t)).2
        have hX := hP.Xt_bd t ht
        calc ‖Layer.xiN D.Xt t‖ = ‖Analysis.Poly.linVec (D.Xt t)‖ := rfl
          _ ≤ 2 * ‖D.Xt t‖ := this
          _ ≤ 2 * |R| := by nlinarith [le_abs_self R, norm_nonneg (D.Xt t)]
      have hb : |Layer.bCoef D.Xt t| ≤ 2 * |R| :=
        ((BoussinesqBlowup.Evolution.coord_sub_le (Layer.xiN D.Xt t)
          (Layer.xiN D.Xt t) 0).2).trans hξR
      have hk := (hκ B D τ hT h 0 t ht).2.2.2.2.2.2.2.2.2.2.1
      change |Layer.bCoef D.Xt t * (B.kappaC t / κc)| ≤ _
      rw [abs_mul, abs_div, abs_of_pos hκc]
      have : |Layer.bCoef D.Xt t| * (|B.kappaC t| / κc) ≤ 2 * |R| * (Cκ / κc) :=
        mul_le_mul hb (div_le_div_of_nonneg_right hk hκc.le) (by positivity) (by positivity)
      have h3 : 2 * |R| * (Cκ / κc) = 2 * |R| * Cκ / κc := by ring
      linarith [hLa0]
  · intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    have hP₁ := h₁.planar
    have hM : 1 ≤ p.M := reg_solOp_size_aux_M p
    have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
    have hcl := hclose.planar
    have hξR : ∀ {B : BgR g} {D : Evolution.KinData p.M}, RegDataR Pr p κc B D τ R γ c r₀ →
        ∀ t ∈ Icc B.tIn τ,
        c ≤ ‖Layer.xiN D.Xt t‖ ∧ ‖Layer.xiN D.Xt t‖ ≤ 2 * |R| ∧ ‖B.G t‖ ≤ 2 * |R| := by
      intro B D h t ht
      have hP := h.planar
      have hξ := hP.xiN_bd t ht
      have e0 : Evolution.KinData.xiN D t = Layer.xiN D.Xt t := rfl
      rw [e0] at hξ
      refine ⟨hξ, ?_, ?_⟩
      · have := (Evolution.linVec_sub_le (D.Xt t) (D.Xt t)).2
        have hX := hP.Xt_bd t ht
        calc ‖Layer.xiN D.Xt t‖ = ‖Analysis.Poly.linVec (D.Xt t)‖ := rfl
          _ ≤ 2 * ‖D.Xt t‖ := this
          _ ≤ 2 * |R| := by nlinarith [le_abs_self R, norm_nonneg (D.Xt t)]
      · obtain ⟨g0, g1⟩ := reg_adbdOf_s_lit3_1_aux_G B t
        have j1 := (hP.jets_bd t ht 1 0 (by omega)).1
        have j2 := (hP.jets_bd t ht 0 1 (by omega)).1
        calc ‖B.G t‖ ≤ |B.G t 0| + |B.G t 1| := BoussinesqBlowup.norm_le_abs_add_abs _
          _ ≤ R + R := by rw [g0, g1]; exact add_le_add j1 j2
          _ ≤ 2 * |R| := by linarith [le_abs_self R]
    obtain ⟨hξ₁c, hξ₁R, hG₁R⟩ := hξR h₁ t ht
    obtain ⟨hξ₂c, hξ₂R, hG₂R⟩ := hξR h₂ t ht₂
    have hdξ : ‖Layer.xiN D₁.Xt t - Layer.xiN D₂.Xt t‖ ≤ 2 * δ := by
      have := (Evolution.linVec_sub_le (D₁.Xt t) (D₂.Xt t)).1
      have hX := hcl.Xt t ht
      calc ‖Layer.xiN D₁.Xt t - Layer.xiN D₂.Xt t‖ = ‖Analysis.Poly.linVec (D₁.Xt t) -
            Analysis.Poly.linVec (D₂.Xt t)‖ := rfl
        _ ≤ 2 * ‖D₁.Xt t - D₂.Xt t‖ := this
        _ ≤ 2 * δ := by linarith
    have hdG : ‖B₁.G t - B₂.G t‖ ≤ 2 * δ := by
      obtain ⟨g0, g1⟩ := reg_adbdOf_s_lit3_1_aux_G B₁ t
      obtain ⟨g0', g1'⟩ := reg_adbdOf_s_lit3_1_aux_G B₂ t
      have j1 := hcl.jTh t ht 1 0 (by omega)
      have j2 := hcl.jTh t ht 0 1 (by omega)
      calc ‖B₁.G t - B₂.G t‖ ≤ |(B₁.G t - B₂.G t) 0| +
            |(B₁.G t - B₂.G t) 1| := BoussinesqBlowup.norm_le_abs_add_abs _
        _ = |B₁.G t 0 - B₂.G t 0| + |B₁.G t 1 - B₂.G t 1| := by simp only [PiLp.sub_apply]
        _ ≤ δ + δ := by rw [g0, g1, g0', g1']; exact add_le_add j1 j2
        _ = 2 * δ := by ring
    constructor
    · change |Layer.aCoef B₁.toBackground D₁.Xt t - Layer.aCoef B₂.toBackground D₂.Xt t| ≤ _
      rw [(Evolution.aCoef_eq_aFun B₁.toBackground D₁.Xt t).1,
          (Evolution.aCoef_eq_aFun B₂.toBackground D₂.Xt t).1]
      have hA' : B₂.Aflat = B₁.Aflat := hA.symm
      rw [show B₂.toBackground.Aflat = B₁.toBackground.Aflat from hA']
      have := (hLa B₁.Aflat hP₁.Aflat _ _ _ _ hξ₁c hξ₁R hξ₂c hξ₂R hG₁R hG₂R).2
      have h4 : La * (‖Layer.xiN D₁.Xt t - Layer.xiN D₂.Xt t‖ + ‖B₁.G t - B₂.G t‖) ≤
          La * 4 * δ := by nlinarith
      have h5 : 0 ≤ (2 * Cκ + 2 * |R| * Lκ) / κc * δ := by positivity
      linarith
    · change |Layer.bCoef D₁.Xt t * (B₁.kappaC t / κc) - Layer.bCoef D₂.Xt t *
          (B₂.kappaC t / κc)| ≤ _
      have hb₂ : |Layer.bCoef D₂.Xt t| ≤ 2 * |R| :=
        ((BoussinesqBlowup.Evolution.coord_sub_le (Layer.xiN D₂.Xt t)
          (Layer.xiN D₂.Xt t) 0).2).trans hξ₂R
      have hdb : |Layer.bCoef D₁.Xt t - Layer.bCoef D₂.Xt t| ≤ 2 * δ :=
        ((BoussinesqBlowup.Evolution.coord_sub_le (Layer.xiN D₁.Xt t)
          (Layer.xiN D₂.Xt t) 0).1).trans hdξ
      have hk₁ := (hκ B₁ D₁ τ hT h₁ 0 t ht).2.2.2.2.2.2.2.2.2.2.1
      have hk₂ := (hκ B₂ D₂ τ (by rw [← htIn]; exact hT) h₂ 0 t ht₂).2.2.2.2.2.2.2.2.2.2.1
      have hdk := (hκL B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose 0 t ht).2.2.2.2.2.2.2.2.2.2.1
      have e : Layer.bCoef D₁.Xt t * (B₁.kappaC t / κc) - Layer.bCoef D₂.Xt t * (B₂.kappaC t / κc) =
          ((Layer.bCoef D₁.Xt t - Layer.bCoef D₂.Xt t) * B₁.kappaC t +
            Layer.bCoef D₂.Xt t * (B₁.kappaC t - B₂.kappaC t)) / κc := by
        ring
      rw [e, abs_div, abs_of_pos hκc, div_le_iff₀ hκc]
      calc |(Layer.bCoef D₁.Xt t - Layer.bCoef D₂.Xt t) * B₁.kappaC t +
            Layer.bCoef D₂.Xt t * (B₁.kappaC t - B₂.kappaC t)|
          ≤ |Layer.bCoef D₁.Xt t - Layer.bCoef D₂.Xt t| * |B₁.kappaC t| + |Layer.bCoef D₂.Xt t| *
            |B₁.kappaC t - B₂.kappaC t| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ 2 * δ * Cκ + 2 * |R| * (Lκ * δ) :=
            add_le_add (mul_le_mul hdb hk₁ (abs_nonneg _) (by positivity))
              (mul_le_mul hb₂ hdk (abs_nonneg _) (by positivity))
        _ ≤ (La * 4 + (2 * Cκ + 2 * |R| * Lκ) / κc) * δ * κc := by
            have : (La * 4 + (2 * Cκ + 2 * |R| * Lκ) / κc) * δ * κc =
                La * 4 * δ * κc + (2 * Cκ + 2 * |R| * Lκ) * δ := by
              field_simp
            rw [this]
            have hx : 0 ≤ La * 4 * δ * κc := by positivity
            linarith

/-- Regular data on `[tIn, τ]` are regular on any shorter interval. -/
theorem reg_FtR_vlip_s_pot_7_aux_regMono {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ τ' R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀)
    (hτ' : B.tIn ≤ τ')
    (hle : τ' ≤ τ) :
    RegDataR Pr p κc B D τ' R γ c r₀ := by
  have hsub : Icc B.tIn τ' ⊆ Icc B.tIn τ := Icc_subset_Icc_right hle
  exact
    { planar := h.planar.mono hτ' hle
      node_ok := fun t ht ↦ h.node_ok t (hsub ht)
      xc_cont := h.xc_cont.mono hsub
      xcdot_cont := h.xcdot_cont.mono hsub
      xcdot_bd := fun t ht ↦ h.xcdot_bd t (hsub ht)
      smooth_bg := fun t ht ↦ h.smooth_bg t (hsub ht)
      r₀_le := h.r₀_le
      Rhat_id := fun s hs ↦ h.Rhat_id s (hsub hs)
      Rhat_cocycle := fun t ht s hs σ hσ ↦ h.Rhat_cocycle t (hsub ht) s (hsub hs) σ (hsub hσ)
      jTh_hi_cont := fun a b hab ↦ (h.jTh_hi_cont a b hab).mono hsub
      jTh_hi_bd := fun t ht ↦ h.jTh_hi_bd t (hsub ht) }

end Evolution
end Ring
end EulerBlowup
