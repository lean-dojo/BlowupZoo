/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Analysis.PolyFam
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.Velocities

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegFt.Temperature

/-!
# Regularity of the vorticity error passed on by a piece

Proves the Lipschitz bound `reg_FtOm_quad_lip` of the quadratic vorticity error and the four
regularity lemmas (`_pkg`, `_band`, `_size`, `_lip`) for the Taylor and transport vorticity errors
and for the two torques `FtOm_torqueCurv` and `FtOm_torqueEnv`. Summing them gives the same lemmas
for `FtOmTrig` and, with the temperature error, for the full passed on error `Ft` (`reg_Ft_size`,
`reg_Ft_lip`). The next Duhamel piece `nextPiece` inherits packaging, band and size
(`reg_nextPiece_pkg`, `reg_nextPiece_band`, `reg_nextPiece_size`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
open Layer PDE

/-- `reg_aux_presDiff_of_bands` with harmonic bounds of the product form `Lf l * b`. -/
theorem reg_FtOm_quad_lip_aux_bands {I : Set ℝ} {K₁ K₂ : ℝ → Set R2} {n Lb : ℕ}
    {P₁ P₂ : Analysis.Pres}
    (h₁ : PresPkg I K₁ P₁) (h₂ : PresPkg I K₂ P₂) (hL : P₁.L = P₂.L) (hLb : P₁.L ≤ Lb) (Lf : ℕ → ℝ)
    (hL0 : ∀ l, 0 ≤ Lf l) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ l : ℕ, l ≤ Lb → ∀ (q : Fin 2), ∀ s ∈ I,
      Analysis.cnorm n (fun x ↦ P₁.g l q s x - P₂.g l q s x) ≤ ENNReal.ofReal (Lf l * b)) :
    PresDiff I n ((∑ l ∈ Finset.range (Lb + 1), Lf l) * b) P₁ P₂ := by
  rw [Finset.sum_mul]
  exact reg_aux_presDiff_of_bands h₁ h₂ hL hLb (fun l ↦ Lf l * b) (fun l ↦
      mul_nonneg (hL0 l) hb0) hb

/-- The arithmetic step of `reg_FtOm_quad_lip`, which brings the bound to the form `K (βd + δ)`. -/
theorem reg_FtOm_quad_lip_aux_arith {Cd Cu Cgs Lu Lgs βI jr β βd δ : ℝ}
    (hCd : 0 ≤ Cd) (hCu : 0 ≤ Cu)
    (hCgs : 0 ≤ Cgs) (hLu : 0 ≤ Lu) (hLgs : 0 ≤ Lgs) (hβI : 0 ≤ βI) (hjr : 0 ≤ jr) (hβ : 0 ≤ β)
    (hβd : 0 ≤ βd) (hδ : 0 ≤ δ) :
    Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))) +
      Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))) ≤
      2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (jr * (1 + β)) * (βd + δ) +
        2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * βI * (βd + δ) := by
  have h1 : jr * βd ≤ jr * (1 + β) * (βd + δ) := by
    nlinarith [mul_nonneg hjr hβ, mul_nonneg (mul_nonneg hjr hβ) hβd, mul_nonneg hjr hδ,
        mul_nonneg (mul_nonneg hjr hβ) hδ]
  have h2 : βI * δ ≤ βI * (βd + δ) := by nlinarith [mul_nonneg hβI hβd]
  have hK : 0 ≤ 2 * Cd * (Cu * Lgs + Cgs * Lu) * βI := by positivity
  have e : Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))) +
      Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))) =
      2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (jr * βd) + 2 * Cd * (Cu * Lgs + Cgs * Lu) *
        βI * (βI * δ) := by
    linarith
  rw [e]
  calc 2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (jr * βd) +
        2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (βI * δ)
      ≤ 2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (jr * (1 + β) * (βd + δ)) +
        2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (βI * (βd + δ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hK) (mul_le_mul_of_nonneg_left h2 hK)
    _ = _ := by ring

/-- The quadratic vorticity error `FtOm_quad` is Lipschitz. For `δ`-close data with `RegData` and
pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the quadratic
vorticity error differs by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtOm_quad_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtOm_quad D₁ N Z₁ j)
        (Raw.Def46.FtOm_quad D₂ N Z₂ j) := by
  have hU := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  have hG := fun l : ℕ ↦ reg_presGrad_size Pr p κ N T R γ c r₀ l n
  choose Cg hCg0 hCg using hG
  have hUl := fun l : ℕ ↦ reg_uMpres_lip Pr p κ N T R γ c r₀ l n
  choose Lf hLf0 hLf using hUl
  have hGl := fun l : ℕ ↦ reg_presGrad_lip Pr p κ N T R γ c r₀ l n
  choose Lg hLg0 hLg using hGl
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_lip n Lmax
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l
  set Cgs : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cg l
  set Lu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Lf l
  set Lgs : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Lg l
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  have hCgs0 : 0 ≤ Cgs := Finset.sum_nonneg (fun l _ ↦ hCg0 l)
  have hLu0 : 0 ≤ Lu := Finset.sum_nonneg (fun l _ ↦ hLf0 l)
  have hLgs0 : 0 ≤ Lgs := Finset.sum_nonneg (fun l _ ↦ hLg0 l)
  set jr : ℝ := (j : ℝ) + 1
  have hjr0 : 0 ≤ jr := by positivity
  set βI : ℝ := jr * β
  have hβI0 : 0 ≤ βI := by positivity
  refine ⟨2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (jr * (1 + β)) +
      2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * βI,
    by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
  have hβdI0 : 0 ≤ jr * βd := by positivity
  have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
  have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
  have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have p0 : 0 ≤ jr * βd + βI * δ := by positivity
  have p1 : 0 ≤ Cu * βI := by positivity
  have p2 : 0 ≤ Cgs * βI := by positivity
  have p3 : 0 ≤ Lu * (jr * βd + βI * δ) := by positivity
  have p4 : 0 ≤ Lgs * (jr * βd + βI * δ) := by positivity
  have p5 : 0 ≤ Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) +
      Cgs * βI * (Lu * (jr * βd + βI * δ))) := by
    positivity
  have hjm : ((j - 1 : ℕ) : ℝ) ≤ jr := by
    have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    linarith
  have hjj : (j : ℝ) ≤ jr := by linarith
  have wβ : β ≤ βI := by nlinarith
  have wj : (j : ℝ) * β ≤ βI := mul_le_mul_of_nonneg_right hjj hβ
  have wj' : ((j - 1 : ℕ) : ℝ) * β ≤ βI := mul_le_mul_of_nonneg_right hjm hβ
  have wβd : βd ≤ jr * βd := by nlinarith
  have wjd : (j : ℝ) * βd ≤ jr * βd := mul_le_mul_of_nonneg_right hjj hβd
  have wjd' : ((j - 1 : ℕ) : ℝ) * βd ≤ jr * βd := mul_le_mul_of_nonneg_right hjm hβd
  have hCf₂ : ∀ (l : ℕ) (P : Analysis.Pres) (b : ℝ), 0 ≤ b →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) b P →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n ((uMpres p.M D₂.X N P m).g l s t) ≤ ENNReal.ofReal (Cf l * b) := by grind
  have hCg₂ : ∀ (l : ℕ) (i : Fin 2) (P : Analysis.Pres) (b : ℝ), 0 ≤ b →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P → PresSize (Icc B₁.tIn τ) (n + 1) b P →
      ∀ (s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n ((presGrad D₂.X N i P).g l s t) ≤ ENNReal.ofReal (Cg l * b) := by grind
  have hUfac : ∀ (P₁ P₂ : Analysis.Pres), PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂ →
      P₁.L ≤ Lmax → P₁.L = P₂.L →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI P₁ →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI P₂ →
      PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) P₁ P₂ →
      ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (uMpres p.M D₁.X N P₁ m) ∧
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (uMpres p.M D₂.X N P₂ m) ∧
        PresSize (Icc B₁.tIn τ) n (Cu * βI) (uMpres p.M D₁.X N P₁ m) ∧
        PresSize (Icc B₁.tIn τ) n (Cu * βI) (uMpres p.M D₂.X N P₂ m) ∧
        PresDiff (Icc B₁.tIn τ) n (Lu * (jr * βd + βI * δ)) (uMpres p.M D₁.X N P₁ m)
          (uMpres p.M D₂.X N P₂ m) := by
    intro P₁ P₂ hP₁ hP₂ hL hLe hs₁ hs₂ hd m
    have pk₁ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (uMpres p.M D₁.X N P₁ m) :=
      reg_uMpres_pkg h₁ N P₁ hP₁ m
    have pk₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (uMpres p.M D₂.X N P₂ m) :=
      reg_aux_presPkg_era htIn (reg_uMpres_pkg h₂ N P₂ (reg_aux_presPkg_era htIn.symm hP₂) m)
    refine ⟨pk₁, pk₂, ?_, ?_, ?_⟩
    · exact reg_FtOm_quad_size_aux_bands pk₁ hL Cf hCf0 βI hβI0
        (fun l _ q s hs ↦ hCf l B₁ D₁ τ hτ h₁ P₁ βI hβI0 hP₁ hs₁ m q s hs)
    · exact reg_FtOm_quad_size_aux_bands pk₂ (hLe ▸ hL) Cf hCf0 βI hβI0
        (fun l _ q s hs ↦ hCf₂ l P₂ βI hβI0 hP₂ hs₂ m q s hs)
    · exact reg_FtOm_quad_lip_aux_bands pk₁ pk₂ hLe hL Lf hLf0 (jr * βd + βI * δ) p0
        (fun l _ q s hs ↦ hLf l B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl P₁ P₂ βI
          (jr * βd) hβI0 hβdI0
          hP₁ hP₂ hs₁ hs₂ hd m q s hs)
  have hVfac : ∀ (P₁ P₂ : Analysis.Pres), PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂ →
      P₁.L ≤ Lmax → P₁.L = P₂.L →
      PresSize (Icc B₁.tIn τ) (n + 1) βI P₁ → PresSize (Icc B₁.tIn τ) (n + 1) βI P₂ →
      PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) P₁ P₂ →
      ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (presGrad D₁.X N m P₁) ∧
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (presGrad D₂.X N m P₂) ∧
        PresSize (Icc B₁.tIn τ) n (Cgs * βI) (presGrad D₁.X N m P₁) ∧
        PresSize (Icc B₁.tIn τ) n (Cgs * βI) (presGrad D₂.X N m P₂) ∧
        PresDiff (Icc B₁.tIn τ) n (Lgs * (jr * βd + βI * δ)) (presGrad D₁.X N m P₁)
          (presGrad D₂.X N m P₂) := by
    intro P₁ P₂ hP₁ hP₂ hL hLe hs₁ hs₂ hd m
    have pk₁ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (presGrad D₁.X N m P₁) :=
      reg_presGrad_pkg h₁ N m P₁ hP₁
    have pk₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (presGrad D₂.X N m P₂) :=
      reg_aux_presPkg_era htIn (reg_presGrad_pkg h₂ N m P₂ (reg_aux_presPkg_era htIn.symm hP₂))
    refine ⟨pk₁, pk₂, ?_, ?_, ?_⟩
    · exact reg_FtOm_quad_size_aux_bands pk₁ hL Cg hCg0 βI hβI0
        (fun l _ q s hs ↦ hCg l B₁ D₁ τ hτ h₁ m P₁ βI hβI0 hP₁ hs₁ q s hs)
    · exact reg_FtOm_quad_size_aux_bands pk₂ (hLe ▸ hL) Cg hCg0 βI hβI0
        (fun l _ q s hs ↦ hCg₂ l m P₂ βI hβI0 hP₂ hs₂ q s hs)
    · exact reg_FtOm_quad_lip_aux_bands pk₁ pk₂ hLe hL Lg hLg0 (jr * βd + βI * δ) p0
        (fun l _ q s hs ↦ hLg l B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl m P₁ P₂ βI
          (jr * βd) hβI0 hβdI0
          hP₁ hP₂ hs₁ hs₂ hd q s hs)
  have hA₁ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Z₁ j).om := hZ₁.om j le_rfl
  have hA₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (Z₂ j).om := hZ₂.om j le_rfl
  have hAL : (Z₁ j).om.L ≤ Lmax := hZb.om j le_rfl
  have hALe : (Z₁ j).om.L = (Z₂ j).om.L := (hZd.om j le_rfl).1
  have hAs₁ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Z₁ j).om :=
    eo ▸ reg_aux_presSize_le (hZs₁.om j le_rfl) wβ
  have hAs₂ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Z₂ j).om :=
    eo ▸ reg_aux_presSize_le (hZs₂.om j le_rfl) wβ
  have hAd : PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) (Z₁ j).om (Z₂ j).om :=
    eo ▸ reg_aux_presDiff_le (hZd.om j le_rfl) wβd
  have hSp₁ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Def46.sumTo Z₁ (j - 1)).om :=
    (reg_sumTo_pkg Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))).2
  have hSp₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (Def46.sumTo Z₂ (j - 1)).om :=
    (reg_sumTo_pkg Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))).2
  have hSL : (Def46.sumTo Z₁ (j - 1)).om.L ≤ Lmax :=
    (reg_band_aux_sumTo hZb (j - 1) (Nat.sub_le j 1)).2
  have hSlip := (reg_sumTo_lip hβd Z₁ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
    (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1)) (reg_aux_sumTo_hypD hZd (Nat.sub_le j 1))).2
  have hSLe : (Def46.sumTo Z₁ (j - 1)).om.L = (Def46.sumTo Z₂ (j - 1)).om.L := hSlip.1
  have hSs₁ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Def46.sumTo Z₁ (j - 1)).om :=
    eo ▸ reg_aux_presSize_le (reg_sumTo_size hβ Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hZs₁ (Nat.sub_le j 1))).2 wj'
  have hSs₂ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Def46.sumTo Z₂ (j - 1)).om :=
    eo ▸ reg_aux_presSize_le (reg_sumTo_size hβ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hZs₂ (Nat.sub_le j 1))).2 wj'
  have hSd : PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) (Def46.sumTo Z₁ (j - 1)).om
      (Def46.sumTo Z₂ (j - 1)).om :=
    eo ▸ reg_aux_presDiff_le hSlip wjd'
  have hTp₁ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (omToTrig (Def46.sumTo Z₁ j).om) :=
    reg_omToTrig_pkg (reg_sumTo_pkg Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)).2
  have hTp₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (omToTrig (Def46.sumTo Z₂ j).om) :=
    reg_omToTrig_pkg (reg_sumTo_pkg Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)).2
  have hTL : (omToTrig (Def46.sumTo Z₁ j).om).L ≤ Lmax := (reg_band_aux_sumTo hZb j le_rfl).2
  have hTlip :=
    (reg_sumTo_lip hβd Z₁ Z₂ j (reg_aux_sumTo_hyp hZ₁ le_rfl) (reg_aux_sumTo_hyp hZ₂ le_rfl)
    (reg_aux_sumTo_hypD hZd le_rfl)).2
  have hTLe : (omToTrig (Def46.sumTo Z₁ j).om).L = (omToTrig (Def46.sumTo Z₂ j).om).L := hTlip.1
  have hTs₁ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Def46.sumTo Z₁ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le
      (reg_sumTo_size hβ Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)
        (reg_aux_sumTo_hypS hZs₁ le_rfl)).2 wj))
  have hTs₂ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Def46.sumTo Z₂ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le
      (reg_sumTo_size hβ Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)
        (reg_aux_sumTo_hypS hZs₂ le_rfl)).2 wj))
  have hTd : PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) (omToTrig (Def46.sumTo Z₁ j).om)
      (omToTrig (Def46.sumTo Z₂ j).om) :=
    reg_omToTrig_lip (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le hTlip wjd))
  have hWp₁ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (omToTrig (Z₁ j).om) :=
    reg_omToTrig_pkg hA₁
  have hWp₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (omToTrig (Z₂ j).om) :=
    reg_omToTrig_pkg hA₂
  have hWL : (omToTrig (Z₁ j).om).L ≤ Lmax := hAL
  have hWLe : (omToTrig (Z₁ j).om).L = (omToTrig (Z₂ j).om).L := hALe
  have hWs₁ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Z₁ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs₁.om j le_rfl) wβ))
  have hWs₂ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Z₂ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs₂.om j le_rfl) wβ))
  have hWd : PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) (omToTrig (Z₁ j).om) (omToTrig (Z₂ j).om) :=
    reg_omToTrig_lip (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le (hZd.om j le_rfl) wβd))
  have F1 := hUfac _ _ hA₁ hA₂ hAL hALe hAs₁ hAs₂ hAd
  have G1 := hVfac _ _ hTp₁ hTp₂ hTL hTLe hTs₁ hTs₂ hTd
  have F2 := hUfac _ _ hSp₁ hSp₂ hSL hSLe hSs₁ hSs₂ hSd
  have G2 := hVfac _ _ hWp₁ hWp₂ hWL hWLe hWs₁ hWs₂ hWd
  have hdot1 : PresDiff (Icc B₁.tIn τ) n
      (Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))))
      (Analysis.Pres.dot (fun m ↦ uMpres p.M D₁.X N (Z₁ j).om m)
        (fun m ↦ presGrad D₁.X N m (omToTrig (Def46.sumTo Z₁ j).om)))
      (Analysis.Pres.dot (fun m ↦ uMpres p.M D₂.X N (Z₂ j).om m)
        (fun m ↦ presGrad D₂.X N m (omToTrig (Def46.sumTo Z₂ j).om))) :=
    hCd (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Raw.seedSupp Pr p B₂ D₂)
      (fun m ↦ uMpres p.M D₁.X N (Z₁ j).om m) (fun m ↦
        presGrad D₁.X N m (omToTrig (Def46.sumTo Z₁ j).om))
      (fun m ↦ uMpres p.M D₂.X N (Z₂ j).om m) (fun m ↦
        presGrad D₂.X N m (omToTrig (Def46.sumTo Z₂ j).om))
      (Cu * βI) (Cgs * βI) (Lu * (jr * βd + βI * δ)) (Lgs * (jr * βd + βI * δ))
      p1 p2 p3 p4
      (fun m ↦ ⟨hAL, hTL⟩) (fun m ↦ ⟨(F1 m).1, (G1 m).1, (F1 m).2.1, (G1 m).2.1⟩)
      (fun m ↦ ⟨(F1 m).2.2.1, (F1 m).2.2.2.1, (G1 m).2.2.1, (G1 m).2.2.2.1⟩)
      (fun m ↦ ⟨(F1 m).2.2.2.2, (G1 m).2.2.2.2⟩)
  have hdot2 : PresDiff (Icc B₁.tIn τ) n
      (Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))))
      (Analysis.Pres.dot (fun m ↦ uMpres p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m)
        (fun m ↦ presGrad D₁.X N m (omToTrig (Z₁ j).om)))
      (Analysis.Pres.dot (fun m ↦ uMpres p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m)
        (fun m ↦ presGrad D₂.X N m (omToTrig (Z₂ j).om))) :=
    hCd (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Raw.seedSupp Pr p B₂ D₂)
      (fun m ↦ uMpres p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m) (fun m ↦
        presGrad D₁.X N m (omToTrig (Z₁ j).om))
      (fun m ↦ uMpres p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m) (fun m ↦
        presGrad D₂.X N m (omToTrig (Z₂ j).om))
      (Cu * βI) (Cgs * βI) (Lu * (jr * βd + βI * δ)) (Lgs * (jr * βd + βI * δ))
      p1 p2 p3 p4
      (fun m ↦ ⟨hSL, hWL⟩) (fun m ↦ ⟨(F2 m).1, (G2 m).1, (F2 m).2.1, (G2 m).2.1⟩)
      (fun m ↦ ⟨(F2 m).2.2.1, (F2 m).2.2.2.1, (G2 m).2.2.1, (G2 m).2.2.2.1⟩)
      (fun m ↦ ⟨(F2 m).2.2.2.2, (G2 m).2.2.2.2⟩)
  have hsum := reg_add_lip p5 p5
    (reg_dot_pkg (fun m ↦ (F1 m).1) (fun m ↦ (G1 m).1))
    (reg_dot_pkg (fun m ↦ (F2 m).1) (fun m ↦ (G2 m).1))
    (reg_dot_pkg (fun m ↦ (F1 m).2.1) (fun m ↦ (G1 m).2.1))
    (reg_dot_pkg (fun m ↦ (F2 m).2.1) (fun m ↦ (G2 m).2.1)) hdot1 hdot2
  refine reg_aux_presDiff_le (reg_Ppos_lip hsum) ?_
  exact (reg_FtOm_quad_lip_aux_arith hCd0 hCu0 hCgs0 hLu0 hLgs0 hβI0 hjr0 hβ hβd hδ).trans_eq
    (add_mul _ _ _).symm

/-- The Taylor vorticity error `FtOm_taylor` of packaged pieces is packaged with the transported
seed support. -/
private theorem reg_FtOm_taylor_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtOm_taylor B D N Z j) := by
  have hom : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).om := hZ.om j le_rfl
  exact reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam h 0).2.2.1 (reg_uMpres_pkg h N _ hom 0))
    (reg_smulFun_pkg (reg_bgScalars_fam h 1).2.2.1 (reg_uMpres_pkg h N _ hom 1))

/-- The Taylor vorticity error `FtOm_taylor` has at most `2 Lmax` harmonics when the pieces have at
most `Lmax`. -/
private theorem reg_FtOm_taylor_band {p : LayerParams} (B : Background) (D : KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtOm_taylor B D N Z j).L ≤ 2 * Lmax := by
  have hj := hZ.om j le_rfl
  change max (Z j).om.L (Z j).om.L ≤ 2 * Lmax
  omega

/-- The Taylor vorticity error `FtOm_taylor` is bounded in `C^n` by a constant `C` when the pieces
are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over data
with `RegData` on intervals of length at most `T`. -/
private theorem reg_FtOm_taylor_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtOm_taylor B D N Z j) := by
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  have hU := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  have hCfle : ∀ l : ℕ, l ≤ Lmax → Cf l ≤ Cu := fun l hl ↦
    Finset.single_le_sum (fun l _ ↦ hCf0 l) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
    refine ⟨Cs * Cb * (Cu * β) + Cs * Cb * (Cu * β), by positivity, ?_⟩
    intro B D τ hτ h Z hZ hZb hZs
    have hom_pkg : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).om := hZ.om j le_rfl
    have hom_size : PresSize (Icc B.tIn τ) (n + 2 * p.M + 1) β (Z j).om := by
      have h1 := hZs.om j le_rfl
      rwa [← Nat.add_assoc] at h1
    have hUm : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (Cu * β) (uMpres p.M D.X N (Z j).om m) := by
      intro m l q t ht
      by_cases hl : l ≤ (Z j).om.L
      · have hlL : l ≤ Lmax := hl.trans (hZb.om j le_rfl)
        calc Analysis.cnorm n ((uMpres p.M D.X N (Z j).om m).g l q t)
            ≤ ENNReal.ofReal (Cf l * β) := hCf l B D τ hτ h _ β hβ hom_pkg hom_size m q t ht
          _ ≤ ENNReal.ofReal (Cu * β) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCfle l hlL) hβ)
      · have hcl := (reg_uMpres_pkg h N _ hom_pkg m).clean l (not_le.1 hl) q t ht
        have h0 : (uMpres p.M D.X N (Z j).om m).g l q t = fun _ ↦ 0 := funext hcl
        rw [h0, Analysis.cnorm_zero]; exact bot_le
    have hsub := seedSupp_subset h
    have hk : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (Cs * Cb * (Cu * β))
        (Analysis.Pres.smulFun (fun t x ↦ pd m (B.PMOm p.M t) x) (uMpres p.M D.X N (Z j).om m)) :=
      fun m ↦ hCs _ _ _ _ Cb (Cu * β) hCb0 (by positivity) hsub (reg_bgScalars_fam h m).2.2.1
        (fun t ht ↦ (hCb B D τ hτ h m t ht).2.2.1) (reg_uMpres_pkg h N _ hom_pkg m) (hUm m)
    exact reg_add_size (by positivity) (by positivity)
      (reg_smulFun_pkg (reg_bgScalars_fam h 0).2.2.1 (reg_uMpres_pkg h N _ hom_pkg 0))
      (reg_smulFun_pkg (reg_bgScalars_fam h 1).2.2.1 (reg_uMpres_pkg h N _ hom_pkg 1)) (hk 0) (hk 1)
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ _ h
    exact absurd h.radii hρr

/-- `A βd + B δ + C δ ≤ (A + B + C)(βd + δ)` for nonnegative numbers. -/
private theorem reg_FtOm_taylor_lip_aux_arith {A B C βd δ : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hβd : 0 ≤ βd) (hδ : 0 ≤ δ) : A * βd + B * δ + C * δ ≤ (A + B + C) * (βd + δ) := by nlinarith

/-- The Taylor vorticity error `FtOm_taylor` is Lipschitz. For `δ`-close data with `RegData` and
pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the Taylor vorticity
error differs by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtOm_taylor_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtOm_taylor B₁ D₁ N Z₁ j)
        (Raw.Def46.FtOm_taylor B₂ D₂ N Z₂ j) := by
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgScalars_lip Pr p κ T R γ c r₀ n
  have hU := fun l : ℕ ↦ reg_uMpres_size Pr p κ N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  have hUl := fun l : ℕ ↦ reg_uMpres_lip Pr p κ N T R γ c r₀ l n
  choose Lf hLf0 hLf using hUl
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l
  set Lu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Lf l
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  have hLu0 : 0 ≤ Lu := Finset.sum_nonneg (fun l _ ↦ hLf0 l)
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
    refine ⟨2 * Cs * (Cb * Lu + Cb * Lu * β + Cbl * Cu * β), by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
    have hsub₁ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₁ D₁ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
      seedSupp_subset h₁
    have hsub₂ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₂ D₂ t ⊆
        closedBall (0 : R2) (γ * p.ell) := by
      intro t ht; exact seedSupp_subset h₂ t (by rw [hI2]; exact ht)
    have hom₁_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Z₁ j).om := hZ₁.om j le_rfl
    have hom₂_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (Z₂ j).om := hZ₂.om j le_rfl
    have hom₂_pkg' : PresPkg (Icc B₂.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (Z₂ j).om :=
      reg_aux_presPkg_era htIn.symm hom₂_pkg
    have hom_L : (Z₁ j).om.L ≤ Lmax := hZb.om j le_rfl
    have hom_Leq : (Z₁ j).om.L = (Z₂ j).om.L := (hZd.om j le_rfl).1
    have hom₁_size : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β (Z₁ j).om := by
      have h1 := hZs₁.om j le_rfl
      rwa [← Nat.add_assoc] at h1
    have hom₂_size : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β (Z₂ j).om := by
      have h1 := hZs₂.om j le_rfl
      rwa [← Nat.add_assoc] at h1
    have hom_diff : PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) βd (Z₁ j).om (Z₂ j).om := by
      have h1 := hZd.om j le_rfl
      rwa [← Nat.add_assoc] at h1
    have hUpkg₁ : ∀ m : Fin 2,
        PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (uMpres p.M D₁.X N (Z₁ j).om m) :=
      fun m ↦ reg_uMpres_pkg h₁ N _ hom₁_pkg m
    have hUpkg₂ : ∀ m : Fin 2,
        PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (uMpres p.M D₂.X N (Z₂ j).om m) :=
      fun m ↦ reg_aux_presPkg_era htIn (reg_uMpres_pkg h₂ N _ hom₂_pkg' m)
    have hCf₂ : ∀ (l : ℕ) (P : Analysis.Pres) (b : ℝ), 0 ≤ b →
        PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P →
        PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) b P →
        ∀ (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
          Analysis.cnorm n ((uMpres p.M D₂.X N P m).g l s t) ≤ ENNReal.ofReal (Cf l * b) := by
      intro l
      have h1 := hCf l B₂ D₂ τ hτ2 h₂
      rw [hI2] at h1
      exact h1
    have hU₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (Cu * β) (uMpres p.M D₁.X N (Z₁ j).om m) :=
      fun m ↦ reg_FtOm_quad_size_aux_bands (hUpkg₁ m) hom_L Cf hCf0 β hβ
        (fun l _ q s hs ↦ hCf l B₁ D₁ τ hτ h₁ _ β hβ hom₁_pkg hom₁_size m q s hs)
    have hU₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (Cu * β) (uMpres p.M D₂.X N (Z₂ j).om m) :=
      fun m ↦ reg_FtOm_quad_size_aux_bands (hUpkg₂ m) (hom_Leq ▸ hom_L) Cf hCf0 β hβ
        (fun l _ q s hs ↦ hCf₂ l _ β hβ hom₂_pkg hom₂_size m q s hs)
    have hUd : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n (Lu * (βd + β * δ))
        (uMpres p.M D₁.X N (Z₁ j).om m) (uMpres p.M D₂.X N (Z₂ j).om m) :=
      fun m ↦ reg_FtOm_quad_lip_aux_bands (hUpkg₁ m) (hUpkg₂ m) hom_Leq hom_L Lf hLf0 (βd + β * δ)
        (by positivity)
        (fun l _ q s hs ↦ hLf l B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl _ _ β βd hβ hβd
          hom₁_pkg hom₂_pkg hom₁_size hom₂_size hom_diff m q s hs)
    have hfam₁ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ pd m (B₁.PMOm p.M t) x) :=
      fun m ↦ (reg_bgScalars_fam h₁ m).2.2.1
    have hfam₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ pd m (B₂.PMOm p.M t) x) := by
      intro m; have h1 := (reg_bgScalars_fam h₂ m).2.2.1; rw [hI2] at h1; exact h1
    have hk : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
        (Cs * (Cb * (Lu * (βd + β * δ)) + Cbl * δ * (Cu * β)))
        (Analysis.Pres.smulFun (fun t x ↦ pd m (B₁.PMOm p.M t) x) (uMpres p.M D₁.X N (Z₁ j).om m))
        (Analysis.Pres.smulFun (fun t x ↦ pd m (B₂.PMOm p.M t) x)
          (uMpres p.M D₂.X N (Z₂ j).om m)) := by
      intro m
      refine hCs _ _ _ _ _ _ _ Cb (Cbl * δ) (Cu * β) (Lu * (βd + β * δ)) hCb0 (by positivity)
        (by positivity) (by positivity) hsub₁ hsub₂ (hfam₁ m) (hfam₂ m) (fun t ht ↦ ?_)
          (fun t ht ↦ ?_)
        (fun t ht ↦ ?_) (hUpkg₁ m) (hUpkg₂ m) (hU₁ m) (hU₂ m) (hUd m)
      · exact (hCb B₁ D₁ τ hτ h₁ m t ht).2.2.1
      · exact (hCb B₂ D₂ τ hτ2 h₂ m t (by rw [hI2]; exact ht)).2.2.1
      · exact (hCbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl m t ht).2.2.1
    have hsum := reg_add_lip (by positivity) (by positivity)
      (reg_smulFun_pkg (hfam₁ 0) (hUpkg₁ 0)) (reg_smulFun_pkg (hfam₁ 1) (hUpkg₁ 1))
      (reg_smulFun_pkg (hfam₂ 0) (hUpkg₂ 0)) (reg_smulFun_pkg (hfam₂ 1) (hUpkg₂ 1)) (hk 0) (hk 1)
    refine reg_aux_presDiff_le hsum ?_
    have e1 : Cs * (Cb * (Lu * (βd + β * δ)) + Cbl * δ * (Cu * β)) +
        Cs * (Cb * (Lu * (βd + β * δ)) + Cbl * δ * (Cu * β)) =
        2 * Cs * ((Cb * Lu) * βd + (Cb * Lu * β) * δ + (Cbl * Cu * β) * δ) := by ring
    rw [e1, mul_assoc (2 * Cs)]
    exact mul_le_mul_of_nonneg_left
      (reg_FtOm_taylor_lip_aux_arith (by positivity) (by positivity) (by positivity) hβd hδ)
        (by positivity)
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ _ _ _ h₁
    exact absurd h₁.radii hρr

/-- The transport vorticity error `FtOm_transport` of packaged pieces is packaged with the
transported seed support. -/
theorem reg_FtOm_transport_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtOm_transport (M := p.M) B Z j) := by
  have hom : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (omToTrig (Z j).om) :=
    reg_omToTrig_pkg (hZ.om j le_rfl)
  exact reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam h 0).2.1 (reg_presGradCoeff_pkg hom 0))
    (reg_smulFun_pkg (reg_bgScalars_fam h 1).2.1 (reg_presGradCoeff_pkg hom 1))

/-- The transport vorticity error `FtOm_transport` has at most `2 Lmax` harmonics when the pieces
have at most `Lmax`. -/
theorem reg_FtOm_transport_band {p : LayerParams} (B : Background) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtOm_transport (M := p.M) B Z j).L ≤ 2 * Lmax := by
  have hj := hZ.om j le_rfl
  change max (Z j).om.L (Z j).om.L ≤ 2 * Lmax
  omega

/-- The transport vorticity error `FtOm_transport` is bounded in `C^n` by a constant `C` when the
pieces are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over
data with `RegData` on intervals of length at most `T`. -/
theorem reg_FtOm_transport_size (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtOm_transport (M := p.M) B Z j) := by
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
    refine ⟨Cs * Cb * β + Cs * Cb * β, by positivity, ?_⟩
    intro B D τ hτ h Z hZ _ hZs
    have hom_pkg : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (omToTrig (Z j).om) :=
      reg_omToTrig_pkg (hZ.om j le_rfl)
    have hom_size : PresSize (Icc B.tIn τ) (n + 1) β (omToTrig (Z j).om) :=
      reg_omToTrig_size (reg_aux_presSize_order (by omega) (hZs.om j le_rfl))
    have hsub := seedSupp_subset h
    have hk : ∀ m : Fin 2, PresSize (Icc B.tIn τ) n (Cs * Cb * β)
        (Analysis.Pres.smulFun (fun t x ↦ B.PMU p.M t x m - B.PMU 1 t x m)
          (presGradCoeff m (omToTrig (Z j).om))) :=
      fun m ↦ hCs _ _ _ _ Cb β hCb0 hβ hsub (reg_bgScalars_fam h m).2.1
        (fun t ht ↦ (hCb B D τ hτ h m t ht).2.1) (reg_presGradCoeff_pkg hom_pkg m)
        (reg_presGradCoeff_size hom_size m)
    exact reg_add_size (by positivity) (by positivity)
      (reg_smulFun_pkg (reg_bgScalars_fam h 0).2.1 (reg_presGradCoeff_pkg hom_pkg 0))
      (reg_smulFun_pkg (reg_bgScalars_fam h 1).2.1 (reg_presGradCoeff_pkg hom_pkg 1)) (hk 0) (hk 1)
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ _ h
    exact absurd h.radii hρr

/-- `A βd + B δ ≤ (A + B)(βd + δ)` for nonnegative numbers. -/
theorem reg_FtOm_transport_lip_aux_arith {A B βd δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hβd : 0 ≤ βd) (hδ : 0 ≤ δ) : A * βd + B * δ ≤ (A + B) * (βd + δ) := by nlinarith

/-- The transport vorticity error `FtOm_transport` is Lipschitz. For `δ`-close data with `RegData`
and pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the transport
vorticity error differs by at most `L (βd + δ)` in `C^n`. -/
theorem reg_FtOm_transport_lip (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtOm_transport (M := p.M) B₁ Z₁ j)
        (Raw.Def46.FtOm_transport (M := p.M) B₂ Z₂ j) := by
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgScalars_size Pr p κ T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgScalars_lip Pr p κ T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
    refine ⟨2 * Cs * (Cb + Cbl * β), by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ _ hZs₁ hZs₂ hZd
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
    have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
    have hsub₁ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₁ D₁ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
      seedSupp_subset h₁
    have hsub₂ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₂ D₂ t ⊆
        closedBall (0 : R2) (γ * p.ell) := by
      intro t ht; exact seedSupp_subset h₂ t (by rw [hI2]; exact ht)
    have hT₁_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (omToTrig (Z₁ j).om) :=
      reg_omToTrig_pkg (hZ₁.om j le_rfl)
    have hT₂_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (omToTrig (Z₂ j).om) :=
      reg_omToTrig_pkg (hZ₂.om j le_rfl)
    have hT₁_size : PresSize (Icc B₁.tIn τ) (n + 1) β (omToTrig (Z₁ j).om) :=
      reg_omToTrig_size (reg_aux_presSize_order hn1 (hZs₁.om j le_rfl))
    have hT₂_size : PresSize (Icc B₁.tIn τ) (n + 1) β (omToTrig (Z₂ j).om) :=
      reg_omToTrig_size (reg_aux_presSize_order hn1 (hZs₂.om j le_rfl))
    have hT_diff : PresDiff (Icc B₁.tIn τ) (n + 1) βd (omToTrig (Z₁ j).om) (omToTrig (Z₂ j).om) :=
      reg_omToTrig_lip (reg_aux_presDiff_order hn1 (hZd.om j le_rfl))
    have hG₁_pkg : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
        (presGradCoeff m (omToTrig (Z₁ j).om)) := fun m ↦ reg_presGradCoeff_pkg hT₁_pkg m
    have hG₂_pkg : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
        (presGradCoeff m (omToTrig (Z₂ j).om)) := fun m ↦ reg_presGradCoeff_pkg hT₂_pkg m
    have hG₁_size : ∀ m : Fin 2,
        PresSize (Icc B₁.tIn τ) n β (presGradCoeff m (omToTrig (Z₁ j).om)) :=
      fun m ↦ reg_presGradCoeff_size hT₁_size m
    have hG₂_size : ∀ m : Fin 2,
        PresSize (Icc B₁.tIn τ) n β (presGradCoeff m (omToTrig (Z₂ j).om)) :=
      fun m ↦ reg_presGradCoeff_size hT₂_size m
    have hG_diff : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n βd
        (presGradCoeff m (omToTrig (Z₁ j).om)) (presGradCoeff m (omToTrig (Z₂ j).om)) :=
      fun m ↦ reg_presGradCoeff_lip hT₁_pkg hT₂_pkg hT_diff m
    have hfam₁ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦
        B₁.PMU p.M t x m - B₁.PMU 1 t x m) :=
      fun m ↦ (reg_bgScalars_fam h₁ m).2.1
    have hfam₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦
        B₂.PMU p.M t x m - B₂.PMU 1 t x m) := by
      intro m; have h1 := (reg_bgScalars_fam h₂ m).2.1; rw [hI2] at h1; exact h1
    have hk : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n (Cs * (Cb * βd + Cbl * δ * β))
        (Analysis.Pres.smulFun (fun t x ↦ B₁.PMU p.M t x m - B₁.PMU 1 t x m)
          (presGradCoeff m (omToTrig (Z₁ j).om)))
        (Analysis.Pres.smulFun (fun t x ↦ B₂.PMU p.M t x m - B₂.PMU 1 t x m)
          (presGradCoeff m (omToTrig (Z₂ j).om))) := by
      intro m
      refine hCs _ _ _ _ _ _ _ Cb (Cbl * δ) β βd hCb0 (by positivity) hβ hβd hsub₁ hsub₂ (hfam₁ m)
        (hfam₂ m) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (hG₁_pkg m) (hG₂_pkg m)
        (hG₁_size m) (hG₂_size m) (hG_diff m)
      · exact (hCb B₁ D₁ τ hτ h₁ m t ht).2.1
      · exact (hCb B₂ D₂ τ hτ2 h₂ m t (by rw [hI2]; exact ht)).2.1
      · exact (hCbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl m t ht).2.1
    have hsum := reg_add_lip (by positivity) (by positivity)
      (reg_smulFun_pkg (hfam₁ 0) (hG₁_pkg 0)) (reg_smulFun_pkg (hfam₁ 1) (hG₁_pkg 1))
      (reg_smulFun_pkg (hfam₂ 0) (hG₂_pkg 0)) (reg_smulFun_pkg (hfam₂ 1) (hG₂_pkg 1)) (hk 0) (hk 1)
    refine reg_aux_presDiff_le hsum ?_
    have e1 : Cs * (Cb * βd + Cbl * δ * β) + Cs * (Cb * βd + Cbl * δ * β) =
        2 * Cs * (Cb * βd + (Cbl * β) * δ) := by ring
    rw [e1, mul_assoc (2 * Cs)]
    exact mul_le_mul_of_nonneg_left
      (reg_FtOm_transport_lip_aux_arith hCb0 (by positivity) hβd hδ) (by positivity)
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ _ _ _ h₁
    exact absurd h₁.radii hρr

/-- The zero presentation is packaged. -/
theorem reg_FtOm_torqueCurv_pkg_aux_zeroL (I : Set ℝ) (K : ℝ → Set R2) (L : ℕ) :
    PresPkg I K (⟨L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) := by
  refine ⟨fun _ _ ↦ ?_, fun l q s _ ↦ ?_, fun l _ q s _ x ↦ rfl⟩
  · exact smoothFam_const univ (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) I)
  · intro x hx
    exfalso
    rw [show (fun _ : R2 ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero] at hx
    exact hx

/-- The curvature torque coefficient `-κ g (N l (∂₀X(x) - ∂₀X(0)))` is a continuous family of smooth
functions when `g` is and the phase is continuous. -/
private theorem reg_FtOm_torqueCurv_pkg_aux_fam {M : ℕ} {I : Set ℝ} {D : KinData M}
    (hX : ContinuousOn D.Xt I)
    {g : ℝ → R2 → ℝ} (hg : SmoothFam I univ g) (κ N : ℝ) (l : ℕ) :
    SmoothFam I univ (fun t x ↦ -(κ * (g t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) := by
  have hXf : SmoothFam I univ (fun t x ↦ D.X t x) := smoothFam_polyEval I D.Xt hX
  have hdX : SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x) :=
    smoothFam_localOp_aux_pd isOpen_univ hXf 0
  have hdX0 : ContinuousOn (fun t ↦ pd 0 (D.X t) 0) I := hdX.continuousOn_eval [] (mem_univ 0)
  have h1 : SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x - pd 0 (D.X t) 0) :=
    smoothFam_sub isOpen_univ hdX (smoothFam_const univ hdX0)
  have h2 : SmoothFam I univ (fun (_ : ℝ) (_ : R2) ↦ -(κ * (N * l))) :=
    smoothFam_const univ continuousOn_const
  have h3 := smoothFam_mul isOpen_univ h2 (smoothFam_mul isOpen_univ hg h1)
  have he : (fun t x ↦ -(κ * (g t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) =
      fun t x ↦ -(κ * (N * l)) * (g t x * (pd 0 (D.X t) x - pd 0 (D.X t) 0)) := by grind
  rw [he]; exact h3

/-- The curvature torque `FtOm_torqueCurv` of packaged pieces is packaged with the transported seed
support. -/
private theorem reg_FtOm_torqueCurv_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtOm_torqueCurv κ D N Z j) := by
  have hth : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th := hZ.th j le_rfl
  set PB : Analysis.Pres := ⟨(Z j).th.L, fun l q t x ↦
    -(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))⟩
  have hB : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) PB := by
    refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
    · exact reg_FtOm_torqueCurv_pkg_aux_fam h.Xt_cont (hth.fam l q) κ N l
    · refine subset_trans ?_ (hth.supp l q s hs)
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
      by_contra hy
      apply hx
      have h0 : (Z j).th.g l q s x = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [PB, h0]
    · have h0 : (Z j).th.g l q s x = 0 := hth.clean l hl q s hs x
      simp [PB, h0]
  have hA := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th.L
  have key : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (requadPres (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB) :=
        reg_requadPres_pkg rfl hA hB
  exact key

/-- The curvature torque `FtOm_torqueCurv` has at most `2 Lmax` harmonics when the pieces have at
most `Lmax`. -/
private theorem reg_FtOm_torqueCurv_band {p : LayerParams} (κ : ℝ) (D : KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtOm_torqueCurv κ D N Z j).L ≤ 2 * Lmax := by
  have hj := hZ.th j le_rfl
  change (Z j).th.L ≤ 2 * Lmax
  omega

/-- The zero presentation is packaged and has size `0`. -/
theorem reg_FtOm_torqueCurv_size_aux_zeroL (I : Set ℝ) (K : ℝ → Set R2) (L n : ℕ) :
    PresPkg I K (⟨L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) ∧
    PresSize I n 0 (⟨L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) := by
  refine ⟨reg_FtOm_torqueCurv_pkg_aux_zeroL I K L, fun l q s _ ↦ ?_⟩
  change Analysis.cnorm n (fun _ ↦ (0 : ℝ)) ≤ _
  rw [Analysis.cnorm_zero]; exact bot_le

/-- On a ball, `∂₀X` is smooth, and its `C^n` norm and its value at the origin are at most `C Rb`
for phases with `‖Xt‖ ≤ Rb`. -/
theorem reg_FtOm_torqueCurv_size_aux_dX (M n : ℕ) (r₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D : KinData M) (t Rb : ℝ), ‖D.Xt t‖ ≤ Rb → 0 < r₀ →
      ContDiff ℝ ∞ (fun x ↦ pd 0 (D.X t) x) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ pd 0 (D.X t) x) ≤ ENNReal.ofReal (C * Rb) ∧
      |pd 0 (D.X t) 0| ≤ C * Rb := by
  obtain ⟨C, hC0, hC⟩ := cnormOn_polyEval_le M (n + 1) r₀
  refine ⟨C, hC0, fun D t Rb hRb hr₀ ↦ ?_⟩
  have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans hRb
  have he : (fun x ↦ pd 0 (D.X t) x) = ∂[0] (Analysis.Poly.eval (D.Xt t)) := rfl
  have h1 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ pd 0 (D.X t) x) ≤
      ENNReal.ofReal (C * Rb) := by
    rw [he]
    exact (cnormOn_partialDeriv_le n _ 0).trans ((hC (D.Xt t)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRb hC0)))
  refine ⟨?_, h1, ?_⟩
  · rw [he]; exact contDiff_top_iteratedPartialDeriv (Analysis.D3_2_equiv_aux2 (D.Xt t)) [0]
  · have h2 := abs_iterPartial_le_of_cnormOn (mul_nonneg hC0 hRb0) h1 [] (Nat.zero_le _) 0
      (mem_ball_self hr₀)
    exact h2

/-- The multiplier `-κ N l (∂₀X(x) - ∂₀X(0))` of the curvature torque has `C^n` norm on a ball at
most `α Rb` for phases bounded by `Rb` and harmonics `l ≤ Lmax`. -/
private theorem reg_FtOm_torqueCurv_size_aux_scalar (M n : ℕ) (r₀ κ N : ℝ) (Lmax : ℕ) :
    ∃ α : ℝ, 0 ≤ α ∧
    ∀ (I : Set ℝ) (D : KinData M) (Rb : ℝ), ContinuousOn D.Xt I →
    (∀ t ∈ I, ‖D.Xt t‖ ≤ Rb) → 0 < r₀ →
      ∀ l : ℕ, l ≤ Lmax →
      SmoothFam I univ (fun t x ↦ -(κ * (N * l)) * (pd 0 (D.X t) x - pd 0 (D.X t) 0)) ∧
      ∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r₀) n
        (fun x ↦ -(κ * (N * l)) * (pd 0 (D.X t) x - pd 0 (D.X t) 0)) ≤ ENNReal.ofReal (α * Rb) := by
  obtain ⟨C, hC0, hC⟩ := reg_FtOm_torqueCurv_size_aux_dX M n r₀
  refine ⟨|κ| * |N| * Lmax * (C + C), by positivity,
      fun I D Rb hXc hXb hr₀ l hl ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · have hXf : SmoothFam I univ (fun t x ↦ D.X t x) := smoothFam_polyEval I D.Xt hXc
    have hdX : SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x) :=
      smoothFam_localOp_aux_pd isOpen_univ hXf 0
    have hdX0 : ContinuousOn (fun t ↦ pd 0 (D.X t) 0) I := hdX.continuousOn_eval [] (mem_univ 0)
    have h1 : SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x - pd 0 (D.X t) 0) :=
      smoothFam_sub isOpen_univ hdX (smoothFam_const univ hdX0)
    have h2 : SmoothFam I univ (fun (_ : ℝ) (_ : R2) ↦ -(κ * (N * l))) :=
      smoothFam_const univ continuousOn_const
    exact smoothFam_mul isOpen_univ h2 h1
  · obtain ⟨hsm, hsz, habs⟩ := hC D t Rb (hXb t ht) hr₀
    have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hXb t ht)
    have hsub : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ pd 0 (D.X t) x - pd 0 (D.X t) 0) ≤
        ENNReal.ofReal (C * Rb + C * Rb) :=
      cnormOn_sub_le isOpen_ball hsm.contDiffOn contDiffOn_const (by positivity) (by positivity) hsz
        ((cnormOn_const_le _ n _).trans (ENNReal.ofReal_le_ofReal habs))
    refine (cnormOn_const_mul_le _ hsub).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl' : (l : ℝ) ≤ Lmax := by exact_mod_cast hl
    rw [abs_neg, abs_mul, abs_mul, Nat.abs_cast]
    have : |κ| * (|N| * l) * (C * Rb + C * Rb) ≤ |κ| * (|N| * Lmax) * (C * Rb + C * Rb) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl' (abs_nonneg _)) (abs_nonneg _)
    nlinarith [this]

/-- The curvature torque `FtOm_torqueCurv` is bounded in `C^n` by a constant `C` when the pieces are
packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over data with
`RegData` on intervals of length at most `T`. -/
private theorem reg_FtOm_torqueCurv_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtOm_torqueCurv κ D N Z j) := by
  obtain ⟨α, hα0, hα⟩ := reg_FtOm_torqueCurv_size_aux_scalar p.M n r₀ κ N Lmax
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
    refine ⟨0 + Cs * (α * max R 0) * β, by positivity, ?_⟩
    intro B D τ _ h Z hZ hZb hZs
    have hell : 0 < p.ell := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hr₀ : 0 < r₀ := lt_of_le_of_lt (mul_pos (by linarith [h.γ_one]) hell).le h.radii
    have hth_pkg : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th := hZ.th j le_rfl
    have hth_size : PresSize (Icc B.tIn τ) n β (Z j).th :=
      reg_aux_presSize_order (by omega) (hZs.th j le_rfl)
    have hsub := seedSupp_subset h
    have hXb : ∀ t ∈ Icc B.tIn τ, ‖D.Xt t‖ ≤ max R 0 :=
      fun t ht ↦ (h.Xt_bd t ht).trans (le_max_left _ _)
    set PB : Analysis.Pres := ⟨(Z j).th.L, fun l q t x ↦
      -(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))⟩
    have hBpkg : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) PB := by
      refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
      · exact reg_FtOm_torqueCurv_pkg_aux_fam h.Xt_cont (hth_pkg.fam l q) κ N l
      · refine subset_trans ?_ (hth_pkg.supp l q s hs)
        refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
        by_contra hy
        apply hx
        have h0 : (Z j).th.g l q s x = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [PB, h0]
      · have h0 : (Z j).th.g l q s x = 0 := hth_pkg.clean l hl q s hs x
        simp [PB, h0]
    have hBsize : PresSize (Icc B.tIn τ) n (Cs * (α * max R 0) * β) PB := by
      intro l q t ht
      by_cases hl : l ≤ (Z j).th.L
      · have hlL : l ≤ Lmax := hl.trans (hZb.th j le_rfl)
        obtain ⟨hfam, hsz⟩ := hα (Icc B.tIn τ) D (max R 0) h.Xt_cont hXb hr₀ l hlL
        have hS := hCs _ _ _ (Z j).th (α * max R 0) β (by positivity) hβ hsub hfam hsz
            hth_pkg hth_size
          l q t ht
        have he : PB.g l q t = (Analysis.Pres.smulFun
            (fun t x ↦ -(κ * (N * l)) * (pd 0 (D.X t) x - pd 0 (D.X t) 0)) (Z j).th).g l q t := by
          funext x; simp only [PB, Analysis.Pres.smulFun]; ring
        rw [he]; exact hS
      · have h0 : PB.g l q t = fun _ ↦ 0 := by
          funext x
          have hz : (Z j).th.g l q t x = 0 := hth_pkg.clean l (not_le.1 hl) q t ht x
          simp [PB, hz]
        rw [h0, Analysis.cnorm_zero]; exact bot_le
    obtain ⟨hApkg, hAsize⟩ :=
      reg_FtOm_torqueCurv_size_aux_zeroL (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th.L n
    have key : PresSize (Icc B.tIn τ) n (0 + Cs * (α * max R 0) * β)
        (requadPres (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB) :=
      reg_requadPres_size le_rfl (by positivity) hApkg hBpkg hAsize hBsize
    exact key
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ _ h
    exact absurd h.radii hρr

/-- Two zero presentations with the same top index are packaged and differ by `0`. -/
theorem reg_FtOm_torqueCurv_lip_aux_zeroL (I : Set ℝ) (K₁ K₂ : ℝ → Set R2) (L₁ L₂ n : ℕ)
    (hL : L₁ = L₂) :
    PresPkg I K₁ (⟨L₁, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) ∧
    PresPkg I K₂ (⟨L₂, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) ∧
    PresDiff I n 0 (⟨L₁, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)
      (⟨L₂, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) := by
  refine ⟨reg_FtOm_torqueCurv_pkg_aux_zeroL I K₁ L₁, reg_FtOm_torqueCurv_pkg_aux_zeroL I K₂ L₂, hL,
    fun l q s _ ↦ ?_⟩
  change Analysis.cnorm n (fun _ ↦ (0 : ℝ) - 0) ≤ _
  rw [sub_zero, Analysis.cnorm_zero]; exact bot_le

/-- The difference of `∂₀X` for two phases is `∂₀` of the phase difference. -/
theorem reg_FtOm_torqueCurv_lip_aux_pd_sub {M : ℕ} (D₁ D₂ : KinData M) (t : ℝ) (y : R2) :
    pd 0 (D₁.X t) y - pd 0 (D₂.X t) y =
      pd 0 ((⟨fun s ↦ D₁.Xt s - D₂.Xt s, D₁.Phi, D₁.Rhat⟩ : KinData M).X t) y := by
  have h1 : ((⟨fun s ↦ D₁.Xt s - D₂.Xt s, D₁.Phi, D₁.Rhat⟩ : KinData M).X t) =
      fun x ↦ D₁.X t x - D₂.X t x := by
    funext x
    change Analysis.Poly.eval (D₁.Xt t - D₂.Xt t) x = Analysis.Poly.eval (D₁.Xt t) x -
        Analysis.Poly.eval (D₂.Xt t) x
    rw [polyEval_sub]
  rw [h1]
  have hd₁ : DifferentiableAt ℝ (D₁.X t) y :=
    ((Analysis.D3_2_equiv_aux2 (D₁.Xt t)).differentiable (by simp)).differentiableAt
  have hd₂ : DifferentiableAt ℝ (D₂.X t) y :=
    ((Analysis.D3_2_equiv_aux2 (D₂.Xt t)).differentiable (by simp)).differentiableAt
  unfold pd
  rw [show (fun x ↦ D₁.X t x - D₂.X t x) = (D₁.X t) - (D₂.X t) from rfl, fderiv_sub hd₁ hd₂]
  rfl

/-- The curvature torque `FtOm_torqueCurv` is Lipschitz. For `δ`-close data with `RegData` and
pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the curvature torque
differs by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtOm_torqueCurv_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtOm_torqueCurv κ D₁ N Z₁ j)
        (Raw.Def46.FtOm_torqueCurv κ D₂ N Z₂ j) := by
  obtain ⟨α, hα0, hα⟩ := reg_FtOm_torqueCurv_size_aux_scalar p.M n r₀ κ N Lmax
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
    refine ⟨Cs * (α * max R 0 + α * β), by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hn0 : n ≤ n + (2 * p.M + 1) := by omega
    have hell : 0 < p.ell := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hr₀ : 0 < r₀ := lt_of_le_of_lt (mul_pos (by linarith [h₁.γ_one]) hell).le h₁.radii
    have hsub₁ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₁ D₁ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
      seedSupp_subset h₁
    have hsub₂ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₂ D₂ t ⊆
        closedBall (0 : R2) (γ * p.ell) := by
      intro t ht; exact seedSupp_subset h₂ t (by rw [hI2]; exact ht)
    have hth₁_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Z₁ j).th := hZ₁.th j le_rfl
    have hth₂_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (Z₂ j).th := hZ₂.th j le_rfl
    have hth₁_size : PresSize (Icc B₁.tIn τ) n β (Z₁ j).th :=
      reg_aux_presSize_order hn0 (hZs₁.th j le_rfl)
    have hth₂_size : PresSize (Icc B₁.tIn τ) n β (Z₂ j).th :=
      reg_aux_presSize_order hn0 (hZs₂.th j le_rfl)
    have hth_diff : PresDiff (Icc B₁.tIn τ) n βd (Z₁ j).th (Z₂ j).th :=
      reg_aux_presDiff_order hn0 (hZd.th j le_rfl)
    have hLeq : (Z₁ j).th.L = (Z₂ j).th.L := hth_diff.1
    have hX₁b : ∀ t ∈ Icc B₁.tIn τ, ‖D₁.Xt t‖ ≤ max R 0 :=
      fun t ht ↦ (h₁.Xt_bd t ht).trans (le_max_left _ _)
    have hX₂c : ContinuousOn D₂.Xt (Icc B₁.tIn τ) := by
      have h1 := h₂.Xt_cont; rw [hI2] at h1; exact h1
    have hX₂b : ∀ t ∈ Icc B₁.tIn τ, ‖D₂.Xt t‖ ≤ max R 0 := by
      intro t ht; exact (h₂.Xt_bd t (by rw [hI2]; exact ht)).trans (le_max_left _ _)
    set D₁₂ : KinData p.M := ⟨fun s ↦ D₁.Xt s - D₂.Xt s, D₁.Phi, D₁.Rhat⟩ with hD₁₂
    have hX₁₂c : ContinuousOn D₁₂.Xt (Icc B₁.tIn τ) := h₁.Xt_cont.sub hX₂c
    have hX₁₂b : ∀ t ∈ Icc B₁.tIn τ, ‖D₁₂.Xt t‖ ≤ δ := fun t ht ↦ hcl.Xt t ht
    set PB₁ : Analysis.Pres := ⟨(Z₁ j).th.L, fun l q t x ↦
      -(κ * ((Z₁ j).th.g l q t x * (N * l * (pd 0 (D₁.X t) x - pd 0 (D₁.X t) 0))))⟩
    set PB₂ : Analysis.Pres := ⟨(Z₂ j).th.L, fun l q t x ↦
      -(κ * ((Z₂ j).th.g l q t x * (N * l * (pd 0 (D₂.X t) x - pd 0 (D₂.X t) 0))))⟩
    have hBpkg : ∀ (D : KinData p.M) (Q : Analysis.Pres) (K : ℝ → Set R2),
        ContinuousOn D.Xt (Icc B₁.tIn τ) →
        PresPkg (Icc B₁.tIn τ) K Q →
        PresPkg (Icc B₁.tIn τ) K (⟨Q.L, fun l q t x ↦
          -(κ * (Q.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))⟩ : Analysis.Pres) := by
      intro D Q K hXc hQ
      refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
      · exact reg_FtOm_torqueCurv_pkg_aux_fam hXc (hQ.fam l q) κ N l
      · refine subset_trans ?_ (hQ.supp l q s hs)
        refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
        by_contra hy
        apply hx
        have h0 : Q.g l q s x = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [h0]
      · have h0 : Q.g l q s x = 0 := hQ.clean l hl q s hs x
        simp [h0]
    have hB₁pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) PB₁ :=
      hBpkg D₁ (Z₁ j).th _ h₁.Xt_cont hth₁_pkg
    have hB₂pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) PB₂ :=
      hBpkg D₂ (Z₂ j).th _ hX₂c hth₂_pkg
    have hBdiff : PresDiff (Icc B₁.tIn τ) n (Cs * (α * max R 0 * βd + α * δ * β)) PB₁ PB₂ := by
      refine ⟨hLeq, fun l q t ht ↦ ?_⟩
      by_cases hl : l ≤ (Z₁ j).th.L
      · have hlL : l ≤ Lmax := hl.trans (hZb.th j le_rfl)
        obtain ⟨hfam₁, hsz₁⟩ := hα (Icc B₁.tIn τ) D₁ (max R 0) h₁.Xt_cont hX₁b hr₀ l hlL
        obtain ⟨hfam₂, hsz₂⟩ := hα (Icc B₁.tIn τ) D₂ (max R 0) hX₂c hX₂b hr₀ l hlL
        obtain ⟨-, hszd⟩ := hα (Icc B₁.tIn τ) D₁₂ δ hX₁₂c hX₁₂b hr₀ l hlL
        have hS := hCs _ _ _ _ _ (Z₁ j).th (Z₂ j).th (α * max R 0) (α * δ) β βd (by positivity)
          (by positivity) hβ hβd hsub₁ hsub₂ hfam₁ hfam₂ hsz₁ hsz₂ (fun s hs ↦ ?_) hth₁_pkg hth₂_pkg
          hth₁_size hth₂_size hth_diff
        · have he : (fun x ↦ PB₁.g l q t x - PB₂.g l q t x) = fun x ↦
              (Analysis.Pres.smulFun (fun t x ↦
                -(κ * (N * l)) * (pd 0 (D₁.X t) x - pd 0 (D₁.X t) 0))
                (Z₁ j).th).g l q t x -
              (Analysis.Pres.smulFun (fun t x ↦
                -(κ * (N * l)) * (pd 0 (D₂.X t) x - pd 0 (D₂.X t) 0))
                (Z₂ j).th).g l q t x := by
            funext x; simp only [PB₁, PB₂, Analysis.Pres.smulFun]; ring
          rw [he]; exact hS.2 l q t ht
        · have he : EqOn (fun x ↦ -(κ * (N * l)) * (pd 0 (D₁.X s) x - pd 0 (D₁.X s) 0) -
                -(κ * (N * l)) * (pd 0 (D₂.X s) x - pd 0 (D₂.X s) 0))
              (fun x ↦ -(κ * (N * l)) * (pd 0 (D₁₂.X s) x - pd 0 (D₁₂.X s) 0))
                (ball (0 : R2) r₀) := by
            intro x _
            simp only [hD₁₂, ← reg_FtOm_torqueCurv_lip_aux_pd_sub D₁ D₂ s]
            ring
          rw [cnormOn_congr isOpen_ball he n]
          exact hszd s hs
      · have hz₁ : ∀ x, (Z₁ j).th.g l q t x = 0 := fun x ↦ hth₁_pkg.clean l (not_le.1 hl) q t ht x
        have hz₂ : ∀ x, (Z₂ j).th.g l q t x = 0 := fun x ↦
          hth₂_pkg.clean l (hLeq ▸ not_le.1 hl) q t ht x
        have h0 : (fun x ↦ PB₁.g l q t x - PB₂.g l q t x) = fun _ ↦ 0 := by
          funext x; simp [PB₁, PB₂, hz₁ x, hz₂ x]
        rw [h0, Analysis.cnorm_zero]; exact bot_le
    obtain ⟨hA₁, hA₂, hAd⟩ :=
      reg_FtOm_torqueCurv_lip_aux_zeroL (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁)
      (Raw.seedSupp Pr p B₂ D₂) (Z₁ j).th.L (Z₂ j).th.L n hLeq
    have key : PresDiff (Icc B₁.tIn τ) n (0 + Cs * (α * max R 0 * βd + α * δ * β))
        (requadPres (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₁)
        (requadPres (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₂) :=
      reg_requadPres_lip le_rfl (by positivity) hA₁ hB₁pkg hA₂ hB₂pkg hAd hBdiff
    have hle : 0 + Cs * (α * max R 0 * βd + α * δ * β) ≤ Cs * (α * max R 0 + α * β) * (βd + δ) := by
      rw [zero_add, mul_assoc Cs, show α * δ * β = (α * β) * δ by ring]
      exact mul_le_mul_of_nonneg_left
        (reg_FtOm_transport_lip_aux_arith (by positivity) (by positivity) hβd hδ) hCs0
    have key2 : PresDiff (Icc B₁.tIn τ) n (Cs * (α * max R 0 + α * β) * (βd + δ))
        (requadPres (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₁)
        (requadPres (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₂) :=
          reg_aux_presDiff_le key hle
    exact key2
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ _ _ _ h₁
    exact absurd h₁.radii hρr

/-- The envelope torque `FtOm_torqueEnv` of packaged pieces is packaged with the transported seed
support. -/
private theorem reg_FtOm_torqueEnv_pkg {Pr : Profiles} {p : LayerParams} {B : Background}
    {D : KinData p.M} {τ : ℝ} (κ : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtOm_torqueEnv κ Z j) := by
  have hth : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th := hZ.th j le_rfl
  have hA : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (Analysis.Pres.neg (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z j).th))) :=
    reg_neg_pkg (reg_smulFun_pkg
      (smoothFam_const univ (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ κ) (Icc B.tIn τ)))
      (reg_presGradCoeff_pkg hth 0))
  have hB := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th.L
  have key : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
      (requadPres (Analysis.Pres.neg
        (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z j).th)))
        (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)) := reg_requadPres_pkg rfl hA hB
  exact key

/-- The envelope torque `FtOm_torqueEnv` has at most `2 Lmax` harmonics when the pieces have at most
`Lmax`. -/
private theorem reg_FtOm_torqueEnv_band (κ : ℝ) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtOm_torqueEnv κ Z j).L ≤ 2 * Lmax := by
  have hj := hZ.th j le_rfl
  change (Z j).th.L ≤ 2 * Lmax
  omega

/-- The envelope torque `FtOm_torqueEnv` is bounded in `C^n` by a constant `C` when the pieces are
packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly over data with
`RegData` on intervals of length at most `T`. -/
private theorem reg_FtOm_torqueEnv_size (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtOm_torqueEnv κ Z j) := by
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
    refine ⟨Cs * |κ| * β + 0, by positivity, ?_⟩
    intro B D τ _ h Z hZ _ hZs
    have hth_pkg : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th := hZ.th j le_rfl
    have hth_size : PresSize (Icc B.tIn τ) (n + 1) β (Z j).th :=
      reg_aux_presSize_order (by omega) (hZs.th j le_rfl)
    have hsub := seedSupp_subset h
    have hκ : SmoothFam (Icc B.tIn τ) univ (fun (_ : ℝ) (_ : R2) ↦ κ) :=
      smoothFam_const univ (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ κ) (Icc B.tIn τ))
    have hApkg : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D)
        (Analysis.Pres.neg (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z j).th))) :=
      reg_neg_pkg (reg_smulFun_pkg hκ (reg_presGradCoeff_pkg hth_pkg 0))
    have hAsize : PresSize (Icc B.tIn τ) n (Cs * |κ| * β)
        (Analysis.Pres.neg (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z j).th))) :=
      reg_neg_size (hCs _ _ _ _ |κ| β (abs_nonneg κ) hβ hsub hκ
        (fun t _ ↦ cnormOn_const_le _ n κ) (reg_presGradCoeff_pkg hth_pkg 0)
        (reg_presGradCoeff_size hth_size 0))
    obtain ⟨hBpkg, hBsize⟩ :=
      reg_FtOm_torqueCurv_size_aux_zeroL (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Z j).th.L n
    have key : PresSize (Icc B.tIn τ) n (Cs * |κ| * β + 0)
        (requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z j).th)))
          (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)) :=
      reg_requadPres_size (by positivity) le_rfl hApkg hBpkg hAsize hBsize
    exact key
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ _ h
    exact absurd h.radii hρr

/-- The envelope torque `FtOm_torqueEnv` is Lipschitz. For `δ`-close data with `RegData` and pieces
of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the envelope torque differs
by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtOm_torqueEnv_lip (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtOm_torqueEnv κ Z₁ j)
        (Raw.Def46.FtOm_torqueEnv κ Z₂ j) := by
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
    refine ⟨Cs * |κ|, by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ _ Z₁ Z₂ βd hβd hZ₁ hZ₂ _ hZs₁ hZs₂ hZd
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
    have hsub₁ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₁ D₁ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
      seedSupp_subset h₁
    have hsub₂ : ∀ t ∈ Icc B₁.tIn τ, Raw.seedSupp Pr p B₂ D₂ t ⊆
        closedBall (0 : R2) (γ * p.ell) := by
      intro t ht; exact seedSupp_subset h₂ t (by rw [hI2]; exact ht)
    have hth₁_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) (Z₁ j).th := hZ₁.th j le_rfl
    have hth₂_pkg : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) (Z₂ j).th := hZ₂.th j le_rfl
    have hG₁_pkg := reg_presGradCoeff_pkg hth₁_pkg 0
    have hG₂_pkg := reg_presGradCoeff_pkg hth₂_pkg 0
    have hG₁_size : PresSize (Icc B₁.tIn τ) n β (presGradCoeff 0 (Z₁ j).th) :=
      reg_presGradCoeff_size (reg_aux_presSize_order hn1 (hZs₁.th j le_rfl)) 0
    have hG₂_size : PresSize (Icc B₁.tIn τ) n β (presGradCoeff 0 (Z₂ j).th) :=
      reg_presGradCoeff_size (reg_aux_presSize_order hn1 (hZs₂.th j le_rfl)) 0
    have hG_diff : PresDiff (Icc B₁.tIn τ) n βd (presGradCoeff 0 (Z₁ j).th)
        (presGradCoeff 0 (Z₂ j).th) :=
      reg_presGradCoeff_lip hth₁_pkg hth₂_pkg (reg_aux_presDiff_order hn1 (hZd.th j le_rfl)) 0
    have hκ : SmoothFam (Icc B₁.tIn τ) univ (fun (_ : ℝ) (_ : R2) ↦ κ) :=
      smoothFam_const univ (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ κ) (Icc B₁.tIn τ))
    have hk : PresDiff (Icc B₁.tIn τ) n (Cs * (|κ| * βd + 0 * β))
        (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z₁ j).th))
        (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z₂ j).th)) := by
      refine hCs _ _ _ _ _ _ _ |κ| 0 β βd (abs_nonneg κ) le_rfl hβ hβd hsub₁ hsub₂ hκ hκ
        (fun t _ ↦ cnormOn_const_le _ n κ) (fun t _ ↦ cnormOn_const_le _ n κ) (fun t _ ↦ ?_)
        hG₁_pkg hG₂_pkg hG₁_size hG₂_size hG_diff
      have h0 := cnormOn_const_le (ball (0 : R2) r₀) n (0 : ℝ)
      simp only [abs_zero] at h0
      simpa only [sub_self] using h0
    have hA := reg_neg_lip hk
    obtain ⟨hB₁, hB₂, hB⟩ := reg_FtOm_torqueCurv_lip_aux_zeroL (Icc B₁.tIn τ)
        (Raw.seedSupp Pr p B₁ D₁)
      (Raw.seedSupp Pr p B₂ D₂) (Z₁ j).th.L (Z₂ j).th.L n (hZd.th j le_rfl).1
    have key : PresDiff (Icc B₁.tIn τ) n (Cs * (|κ| * βd + 0 * β) + 0)
        (requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z₁ j).th)))
          (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres))
        (requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z₂ j).th)))
          (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)) :=
      reg_requadPres_lip (by positivity) le_rfl (reg_neg_pkg (reg_smulFun_pkg hκ hG₁_pkg)) hB₁
        (reg_neg_pkg (reg_smulFun_pkg hκ hG₂_pkg)) hB₂ hA hB
    have hle : Cs * (|κ| * βd + 0 * β) + 0 ≤ Cs * |κ| * (βd + δ) := by
      have e1 : Cs * (|κ| * βd + 0 * β) + 0 = Cs * |κ| * βd := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have key2 : PresDiff (Icc B₁.tIn τ) n (Cs * |κ| * (βd + δ))
        (requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z₁ j).th)))
          (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres))
        (requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun _ _ ↦ κ) (presGradCoeff 0 (Z₂ j).th)))
          (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)) := reg_aux_presDiff_le key hle
    exact key2
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ _ _ _ h₁
    exact absurd h₁.radii hρr

/-- The vorticity error `FtOmTrig` passed on by piece `j` of packaged pieces is packaged with the
transported seed support. -/
private theorem reg_FtOmTrig_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.FtOmTrig B κ D N Z j) := by
  exact reg_add_pkg (reg_add_pkg
      (reg_add_pkg (reg_add_pkg (reg_FtOm_quad_pkg h N hZ) (reg_FtOm_taylor_pkg h N hZ))
    (reg_FtOm_transport_pkg h hZ)) (reg_FtOm_torqueCurv_pkg h N hZ)) (reg_FtOm_torqueEnv_pkg κ hZ)

/-- The vorticity error `FtOmTrig` passed on by piece `j` has at most `2 Lmax` harmonics when the
pieces have at most `Lmax`. -/
private theorem reg_FtOmTrig_band {p : LayerParams} (κ : ℝ) (B : Background) (D : KinData p.M)
    (N : ℝ) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.FtOmTrig B κ D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_FtOm_quad_band D N hZ
  have h2 := reg_FtOm_taylor_band B D N hZ
  have h3 := reg_FtOm_transport_band (p := p) B hZ
  have h4 := reg_FtOm_torqueCurv_band κ D N hZ
  have h5 := reg_FtOm_torqueEnv_band κ hZ
  simp only [Raw.Def46.FtOmTrig, Analysis.Pres.add] at *
  omega

/-- The vorticity error `FtOmTrig` passed on by piece `j` is bounded in `C^n` by a constant `C` when
the pieces are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`, uniformly
over data with `RegData` on intervals of length at most `T`. -/
private theorem reg_FtOmTrig_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.FtOmTrig B κ D N Z j) := by
  obtain ⟨C₁, hC₁, h₁⟩ := reg_FtOm_quad_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₂, hC₂, h₂⟩ := reg_FtOm_taylor_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₃, hC₃, h₃⟩ := reg_FtOm_transport_size Pr p κ T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₄, hC₄, h₄⟩ := reg_FtOm_torqueCurv_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₅, hC₅, h₅⟩ := reg_FtOm_torqueEnv_size Pr p κ T R γ c r₀ Lmax j n β hβ
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅, by positivity, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have q := reg_FtOm_quad_pkg h N hZ
  have ta := reg_FtOm_taylor_pkg h N hZ
  have tr := reg_FtOm_transport_pkg h hZ
  have cu := reg_FtOm_torqueCurv_pkg h N hZ
  have en := reg_FtOm_torqueEnv_pkg κ hZ
  exact reg_add_size (by positivity) hC₅ (reg_add_pkg (reg_add_pkg (reg_add_pkg q ta) tr) cu) en
    (reg_add_size (by positivity) hC₄ (reg_add_pkg (reg_add_pkg q ta) tr) cu
      (reg_add_size (by positivity) hC₃ (reg_add_pkg q ta) tr
        (reg_add_size hC₁ hC₂ q ta (h₁ B D τ hT h Z hZ hB hS) (h₂ B D τ hT h Z hZ hB hS))
        (h₃ B D τ hT h Z hZ hB hS))
      (h₄ B D τ hT h Z hZ hB hS))
    (h₅ B D τ hT h Z hZ hB hS)

/-- The vorticity error `FtOmTrig` passed on by piece `j` is Lipschitz. For `δ`-close data with
`RegData` and pieces of size `β` in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the
vorticity error differs by at most `L (βd + δ)` in `C^n`. -/
private theorem reg_FtOmTrig_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.FtOmTrig B₁ κ D₁ N Z₁ j)
        (Raw.Def46.FtOmTrig B₂ κ D₂ N Z₂ j) := by
  obtain ⟨L₁, hL₁, h₁⟩ := reg_FtOm_quad_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₂, hL₂, h₂⟩ := reg_FtOm_taylor_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₃, hL₃, h₃⟩ := reg_FtOm_transport_lip Pr p κ T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₄, hL₄, h₄⟩ := reg_FtOm_torqueCurv_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₅, hL₅, h₅⟩ := reg_FtOm_torqueEnv_lip Pr p κ T R γ c r₀ Lmax j n β hβ
  refine ⟨L₁ + L₂ + L₃ + L₄ + L₅, by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have q₁ := reg_FtOm_quad_pkg g₁ N hZ₁
  have ta₁ := reg_FtOm_taylor_pkg g₁ N hZ₁
  have tr₁ := reg_FtOm_transport_pkg g₁ hZ₁
  have cu₁ := reg_FtOm_torqueCurv_pkg g₁ N hZ₁
  have en₁ := reg_FtOm_torqueEnv_pkg κ hZ₁
  have q₂ := reg_aux_presPkg_era htIn (reg_FtOm_quad_pkg g₂ N hZ₂')
  have ta₂ := reg_aux_presPkg_era htIn (reg_FtOm_taylor_pkg g₂ N hZ₂')
  have tr₂ := reg_aux_presPkg_era htIn (reg_FtOm_transport_pkg g₂ hZ₂')
  have cu₂ := reg_aux_presPkg_era htIn (reg_FtOm_torqueCurv_pkg g₂ N hZ₂')
  have en₂ := reg_aux_presPkg_era htIn (reg_FtOm_torqueEnv_pkg κ hZ₂')
  have d₁ := h₁ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₂ := h₂ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₃ := h₃ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₄ := h₄ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₅ := h₅ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have e₁ := mul_nonneg hL₁ hnn
  have e₂ := mul_nonneg hL₂ hnn
  have e₃ := mul_nonneg hL₃ hnn
  have e₄ := mul_nonneg hL₄ hnn
  have e₅ := mul_nonneg hL₅ hnn
  have hs := reg_add_lip (add_nonneg (add_nonneg (add_nonneg e₁ e₂) e₃) e₄) e₅
    (reg_add_pkg (reg_add_pkg (reg_add_pkg q₁ ta₁) tr₁) cu₁) en₁
    (reg_add_pkg (reg_add_pkg (reg_add_pkg q₂ ta₂) tr₂) cu₂) en₂
    (reg_add_lip (add_nonneg (add_nonneg e₁ e₂) e₃) e₄ (reg_add_pkg (reg_add_pkg q₁ ta₁) tr₁) cu₁
      (reg_add_pkg (reg_add_pkg q₂ ta₂) tr₂) cu₂
      (reg_add_lip (add_nonneg e₁ e₂) e₃ (reg_add_pkg q₁ ta₁) tr₁ (reg_add_pkg q₂ ta₂) tr₂
        (reg_add_lip e₁ e₂ q₁ ta₁ q₂ ta₂ d₁ d₂) d₃) d₄) d₅
  exact reg_aux_presDiff_le hs (le_of_eq (by ring))

/-- The passed on error `Ft` of packaged pieces is packaged with the transported seed support, in
temperature and vorticity. -/
theorem reg_Ft_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.Ft B κ D N Z j).th ∧
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.Ft B κ D N Z j).om := by
  exact ⟨reg_FtTh_pkg h N hZ, reg_trigToOm_pkg (reg_FtOmTrig_pkg h N hZ)⟩

/-- The passed on error `Ft` has at most `2 Lmax` harmonics in temperature and vorticity when the
pieces have at most `Lmax`. -/
theorem reg_Ft_band {p : LayerParams} (κ : ℝ) (B : Background) (D : KinData p.M) (N : ℝ) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.Ft B κ D N Z j).th.L ≤ 2 * Lmax ∧ (Raw.Def46.Ft B κ D N Z j).om.L ≤ 2 * Lmax := by
  have h1 := reg_FtTh_band B D N hZ
  have h2 := reg_FtOmTrig_band κ B D N hZ
  simp only [Raw.Def46.Ft, trigToOm] at *
  exact ⟨h1, h2⟩

/-- The passed on error `Ft` is bounded in `C^n` by a constant `C`, in temperature and vorticity,
when the pieces are packaged, have at most `Lmax` harmonics and size `β` in `C^{n + 2M + 1}`,
uniformly over data with `RegData` on intervals of length at most `T`. -/
theorem reg_Ft_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.Ft B κ D N Z j).th ∧
        PresSize (Icc B.tIn τ) n C (Raw.Def46.Ft B κ D N Z j).om := by
  obtain ⟨C₁, hC₁, h₁⟩ := reg_FtTh_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨C₂, _, h₂⟩ := reg_FtOmTrig_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  exact ⟨reg_aux_presSize_le (h₁ B D τ hT h Z hZ hB hS) (le_max_left _ _),
    reg_aux_presSize_le (reg_trigToOm_size (h₂ B D τ hT h Z hZ hB hS)) (le_max_right _ _)⟩

/-- The passed on error `Ft` is Lipschitz. For `δ`-close data with `RegData` and pieces of size `β`
in `C^{n + 2M + 1}` that differ by `βd` in `C^{n + 2M + 1}`, the passed on error differs by at most
`L (βd + δ)` in `C^n`, in temperature and vorticity. -/
theorem reg_Ft_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Pres2) (βd : ℝ), 0 ≤ βd →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Z₁ j →
      LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Z₂ j → LevelsBand Lmax Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.Ft B₁ κ D₁ N Z₁ j).th
        (Raw.Def46.Ft B₂ κ D₂ N Z₂ j).th ∧
        PresDiff (Icc B₁.tIn τ) n (L * (βd + δ)) (Raw.Def46.Ft B₁ κ D₁ N Z₁ j).om
          (Raw.Def46.Ft B₂ κ D₂ N Z₂ j).om := by
  obtain ⟨L₁, hL₁, h₁⟩ := reg_FtTh_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  obtain ⟨L₂, _, h₂⟩ := reg_FtOmTrig_lip Pr p κ N T R γ c r₀ Lmax j n β hβ
  refine ⟨max L₁ L₂, le_max_of_le_left hL₁,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have d₁ := h₁ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₂ := h₂ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  exact ⟨reg_aux_presDiff_le d₁ (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn),
    reg_aux_presDiff_le (reg_trigToOm_lip d₂) (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)⟩

/-- The next Duhamel piece `nextPiece` of packaged pieces is packaged with the transported seed
support, in temperature and vorticity. -/
theorem reg_nextPiece_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (hZ : LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.nextPiece B κ D N Z j).th ∧
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Def46.nextPiece B κ D N Z j).om := by
  have hF := reg_Ft_pkg h N hZ
  exact reg_duhamel_pkg h N (Pres2.neg (Raw.Def46.Ft B κ D N Z j)) (reg_neg_pkg hF.1)
      (reg_neg_pkg hF.2)

/-- The next Duhamel piece `nextPiece` has at most `2 Lmax` harmonics in temperature and vorticity
when the pieces have at most `Lmax`. -/
theorem reg_nextPiece_band {p : LayerParams} (κ : ℝ) (B : Background) (D : KinData p.M)
    (N : ℝ) {Lmax : ℕ}
    {Z : ℕ → Pres2} {j : ℕ} (hZ : LevelsBand Lmax Z j) :
    (Raw.Def46.nextPiece B κ D N Z j).th.L ≤ 2 * Lmax ∧
    (Raw.Def46.nextPiece B κ D N Z j).om.L ≤ 2 * Lmax := by
  have h := reg_Ft_band κ B D N hZ
  simp only [Raw.Def46.nextPiece, Raw.duhamel, Pres2.neg, Analysis.Pres.neg]
  exact ⟨max_le h.1 h.2, max_le h.1 h.2⟩

/-- The next Duhamel piece `nextPiece` is bounded in `C^n` by a constant `C`, in temperature and
vorticity, when the pieces are packaged, have at most `Lmax` harmonics and size `β` in
`C^{n + 2M + 1}`, uniformly over data with `RegData` on intervals of length at most `T`. -/
theorem reg_nextPiece_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ)
    (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Z : ℕ → Pres2),
      LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Z j → LevelsBand Lmax Z j →
      LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      PresSize (Icc B.tIn τ) n C (Raw.Def46.nextPiece B κ D N Z j).th ∧
        PresSize (Icc B.tIn τ) n C (Raw.Def46.nextPiece B κ D N Z j).om := by
  obtain ⟨C₁, hC₁, h₁⟩ := reg_Ft_size Pr p κ N T R γ c r₀ Lmax j n β hβ
  have hd := fun l : ℕ ↦ reg_duhamel_size Pr p κ N T R γ c r₀ l n
  choose Cd hCd0 hCd using hd
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Cd l := Finset.sum_nonneg fun l _ ↦ hCd0 l
  refine ⟨(∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁, mul_nonneg hsum0 hC₁,
      fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have hF := reg_Ft_pkg h N hZ
  have hFs := h₁ B D τ hT h Z hZ hB hS
  have hnp := reg_nextPiece_pkg h N hZ
  have hnb := reg_nextPiece_band κ B D N hB
  have key : ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc B.tIn τ,
      Analysis.cnorm n ((Raw.Def46.nextPiece B κ D N Z j).th.g l q s) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁) ∧
        Analysis.cnorm n ((Raw.Def46.nextPiece B κ D N Z j).om.g l q s) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁) := by
    intro l q s hs
    by_cases hl : l ≤ 2 * Lmax
    · have hle : Cd l * C₁ ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun l _ ↦ hCd0 l)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))) hC₁
      have hb := hCd l B D τ hT h (Pres2.neg (Raw.Def46.Ft B κ D N Z j)) C₁ hC₁ (reg_neg_pkg hF.1)
          (reg_neg_pkg hF.2)
        (reg_neg_size hFs.1) (reg_neg_size hFs.2) q s hs
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
    · push Not at hl
      have e1 : (Raw.Def46.nextPiece B κ D N Z j).th.g l q s = fun _ ↦ 0 :=
        funext (hnp.1.clean l (lt_of_le_of_lt hnb.1 hl) q s hs)
      have e2 : (Raw.Def46.nextPiece B κ D N Z j).om.g l q s = fun _ ↦ 0 :=
        funext (hnp.2.clean l (lt_of_le_of_lt hnb.2 hl) q s hs)
      have h0 := (reg_zero (Icc B.tIn τ) (Raw.seedSupp Pr p B D) n
        ((∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁)).2.1 0 0 s hs
      rw [e1, e2]
      exact ⟨h0, h0⟩
  exact ⟨fun l q s hs ↦ (key l q s hs).1, fun l q s hs ↦ (key l q s hs).2⟩

end Evolution
end BoussinesqBlowup
