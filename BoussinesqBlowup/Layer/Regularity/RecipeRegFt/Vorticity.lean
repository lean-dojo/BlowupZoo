/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PolyFam
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities

public import BoussinesqBlowup.Layer.Regularity.RecipeRegFt.Temperature

/-!
# Regularity of the vorticity error passed on by a piece

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `reg_FtOm_quad_lip_aux_bands`: `reg_aux_presDiff_of_bands` with harmonic bounds of the product
  form `Lf l * b`.
* `reg_FtOm_quad_lip_aux_arith`: The arithmetic step of the Lipschitz bound of the quadratic
  vorticity error, which brings the bound to the form `K (βd + δ)`.
* `reg_FtOm_transport_pkg`: The transport vorticity error `FtOm_transport` of packaged pieces is
  packaged with the transported seed support.
* `reg_FtOm_transport_band`: The transport vorticity error `FtOm_transport` has at most `2 Lmax`
  harmonics when the pieces have at most `Lmax`.
* `reg_FtOm_transport_size`: The transport vorticity error `FtOm_transport` is bounded in `C^n` by a
  constant `C` when the pieces are packaged, have at most `Lmax` harmonics and size `β` in
  `C^{n + 2M + 1}`, uniformly over data with `RegData` on intervals of length at most `T`.
* `reg_FtOm_transport_lip_aux_arith`: `A βd + B δ ≤ (A + B)(βd + δ)` for nonnegative numbers.
* `reg_FtOm_transport_lip`: The transport vorticity error `FtOm_transport` is Lipschitz.
* `reg_FtOm_torqueCurv_pkg_aux_zeroL`: The zero presentation is packaged.
* `reg_FtOm_torqueCurv_size_aux_zeroL`: The zero presentation is packaged and has size `0`.
* `reg_FtOm_torqueCurv_size_aux_dX`: On a ball, `∂₀X` is smooth, and its `C^n` norm and its value at
  the origin are at most `C Rb` for phases with `‖Xt‖ ≤ Rb`.
* `reg_FtOm_torqueCurv_lip_aux_zeroL`: Two zero presentations with the same top index are packaged
  and differ by `0`.
* `reg_FtOm_torqueCurv_lip_aux_pd_sub`: The difference of `∂₀X` for two phases is `∂₀` of the phase
  difference.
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

/-- The arithmetic step of the Lipschitz bound of the quadratic vorticity error, which brings the
bound to the form `K (βd + δ)`. -/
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

end Evolution
end BoussinesqBlowup
