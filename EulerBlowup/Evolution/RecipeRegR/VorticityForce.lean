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

public import EulerBlowup.Evolution.RecipeRegR.VorticityForce.TransportTorque

/-!
# Regularity of the vertical gradient and bilinear terms of the vorticity force

The last terms of the vorticity force of a piece have size and Lipschitz bounds: the envelope
torque (`reg_FtO_torqueEnv_lip`), the nodal and Taylor vertical gradient terms
(`reg_FtO_gzNodal_size`, `reg_FtO_gzNodal_lip`, `reg_FtO_gzTaylor_size`, `reg_FtO_gzTaylor_lip`)
and the bilinear torque (`reg_FtO_bilinear_lip`). The regularity of the background jets
`reg_bgJetsR_fam` is in `EulerBlowup.Evolution.RecipeRegR.VorticityForce.BackgroundJets`, and
the transport, stretching and torque terms are in
`EulerBlowup.Evolution.RecipeRegR.VorticityForce.TransportTorque`.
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

/-- Lipschitz bound for the envelope torque `FtO_torqueEnv` of piece `j`: for `δ`-close ring data
and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_torqueEnv_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_torqueEnv B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_torqueEnv B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨Cbg, hCbg0, hbg⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hbl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := Evolution.reg_smulFun_lip n (γ * p.ell) r₀ hρr
    refine ⟨Cs * (Cbg + Cbl * β), by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
    have hp₁ := h₁.planar
    have hp₂ := h₂.planar
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
    have hsub₁ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₁.toBackground D₁ t ⊆
        closedBall (0 : R2) (γ * p.ell) :=
      Evolution.seedSupp_subset hp₁
    have hsub₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
        closedBall (0 : R2) (γ * p.ell) := by
      intro t ht; exact Evolution.seedSupp_subset hp₂ t
          (by rw [show B₂.toBackground.tIn = B₂.tIn from rfl, hI2]; exact ht)
    have hth₁_pkg : Evolution.PresPkg (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) (Z₁ j).th :=
      hZ₁.th j le_rfl
    have hth₂_pkg : Evolution.PresPkg (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₂ j).th :=
      hZ₂.th j le_rfl
    have hG₁_pkg := Evolution.reg_presGradCoeff_pkg hth₁_pkg 0
    have hG₂_pkg := Evolution.reg_presGradCoeff_pkg hth₂_pkg 0
    have hG₁_size : Evolution.PresSize (Icc B₁.tIn τ) n β (Layer.presGradCoeff 0 (Z₁ j).th) :=
      Evolution.reg_presGradCoeff_size (Evolution.reg_aux_presSize_order hn1 (hZs₁.th j le_rfl)) 0
    have hG₂_size : Evolution.PresSize (Icc B₁.tIn τ) n β (Layer.presGradCoeff 0 (Z₂ j).th) :=
      Evolution.reg_presGradCoeff_size (Evolution.reg_aux_presSize_order hn1 (hZs₂.th j le_rfl)) 0
    have hG_diff : Evolution.PresDiff (Icc B₁.tIn τ) n βd (Layer.presGradCoeff 0 (Z₁ j).th)
        (Layer.presGradCoeff 0 (Z₂ j).th) :=
      Evolution.reg_presGradCoeff_lip hth₁_pkg hth₂_pkg
        (reg_aux_presDiff_order hn1 (hZd.th j le_rfl)) 0
    obtain ⟨-, -, -, hκ₁, -⟩ := reg_bgJetsR_fam h₁ 0
    obtain ⟨-, -, -, hκ₂', -⟩ := reg_bgJetsR_fam h₂ 0
    have hκ₂ : Evolution.SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ B₂.PMkappa p.M t x) := by
      rw [← hI2]; exact hκ₂'
    have hκb₁ : ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₁.PMkappa p.M t x) ≤
        ENNReal.ofReal Cbg :=
      fun t ht ↦ (hbg B₁ D₁ τ hτ h₁ 0 t ht).2.2.2.1
    have hκb₂ : ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B₂.PMkappa p.M t x) ≤
        ENNReal.ofReal Cbg :=
      fun t ht ↦ (hbg B₂ D₂ τ (by rw [← htIn]; exact hτ) h₂ 0 t (by rw [hI2]; exact ht)).2.2.2.1
    have hκd : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
        (fun x ↦ B₁.PMkappa p.M t x - B₂.PMkappa p.M t x) ≤ ENNReal.ofReal (Cbl * δ) :=
      fun t ht ↦ (hbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).2.2.2.1
    have hk : Evolution.PresDiff (Icc B₁.tIn τ) n (Cs * (Cbg * βd + (Cbl * δ) * β))
        (Analysis.Pres.smulFun (fun t x ↦ B₁.PMkappa p.M t x) (Layer.presGradCoeff 0 (Z₁ j).th))
        (Analysis.Pres.smulFun (fun t x ↦ B₂.PMkappa p.M t x) (Layer.presGradCoeff 0 (Z₂ j).th)) :=
      hCs _ _ _ _ _ _ _ Cbg (Cbl * δ) β βd hCbg0 (by positivity) hβ hβd hsub₁ hsub₂ hκ₁ hκ₂
        hκb₁ hκb₂ hκd hG₁_pkg hG₂_pkg hG₁_size hG₂_size hG_diff
    have hAd := Evolution.reg_neg_lip hk
    obtain ⟨hB₁, hB₂, hB⟩ := reg_FtOm_torqueCurv_lip_aux_zeroL (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₁ j).th.L (Z₂ j).th.L n (hZd.th j le_rfl).1
    have key : Evolution.PresDiff (Icc B₁.tIn τ) n (Cs * (Cbg * βd + (Cbl * δ) * β) + 0)
        (Evolution.requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun t x ↦ B₁.PMkappa p.M t x) (Layer.presGradCoeff 0 (Z₁ j).th)))
          (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres))
        (Evolution.requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun t x ↦ B₂.PMkappa p.M t x) (Layer.presGradCoeff 0 (Z₂ j).th)))
          (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)) :=
      Evolution.reg_requadPres_lip (by positivity) le_rfl
        (Evolution.reg_neg_pkg (Evolution.reg_smulFun_pkg hκ₁ hG₁_pkg)) hB₁
        (Evolution.reg_neg_pkg (Evolution.reg_smulFun_pkg hκ₂ hG₂_pkg)) hB₂ hAd hB
    have hle : Cs * (Cbg * βd + (Cbl * δ) * β) + 0 ≤ Cs * (Cbg + Cbl * β) * (βd + δ) := by
      rw [add_zero, mul_assoc Cs, show (Cbl * δ) * β = (Cbl * β) * δ by ring]
      exact mul_le_mul_of_nonneg_left
        (Evolution.reg_FtOm_transport_lip_aux_arith hCbg0 (by positivity) hβd hδ) hCs0
    exact Evolution.reg_aux_presDiff_le key hle
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁
    exact absurd h₁.planar.radii hρr

/-- Size bound for the nodal vertical-gradient term `FtO_gzNodal` of piece `j`: its coefficients
have `C^n` size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_gzNodal_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_gzNodal B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ hτ h ↦ absurd h.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  refine ⟨Cs * Cb * β, by positivity, ?_⟩
  intro B D τ hτ h Z hZ hZb hZs
  have hn0 : n ≤ n + (2 * p.M + 1) := by omega
  have hth_pkg := hZ.th j le_rfl
  have hth_size : PresSize (Icc B.tIn τ) n β (Z j).th :=
    reg_aux_presSize_order hn0 (hZs.th j le_rfl)
  obtain ⟨_, _, _, _, _, -, _, _, _, hgz, _, _, _⟩ := reg_bgJetsR_fam h 0
  have ha : SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ -B.gz t) := smoothFam_const univ hgz
  have haα : ∀ t ∈ Icc B.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ -B.gz t) t) ≤
      ENNReal.ofReal Cb := by
    intro t ht
    have hb := (hCb B D τ hτ h 0 t ht).2.2.2.2.2.2.2.2.2.1
    refine (cnormOn_const_le _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]; exact hb
  exact hCs _ _ _ _ Cb β hCb0 hβ (seedSupp_subset h.planar) ha haα hth_pkg hth_size

/-- Lipschitz bound for the nodal vertical-gradient term `FtO_gzNodal` of piece `j`: for `δ`-close
ring data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_gzNodal_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_gzNodal B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_gzNodal B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ ↦ absurd h₁.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  refine ⟨Cs * (Cb + Cbl * β), by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
  have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
  have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
  have hn0 : n ≤ n + (2 * p.M + 1) := by omega
  have p₁ := hZ₁.th j le_rfl
  have p₂ := hZ₂.th j le_rfl
  have s₁ : PresSize (Icc B₁.tIn τ) n β (Z₁ j).th := reg_aux_presSize_order hn0 (hZs₁.th j le_rfl)
  have s₂ : PresSize (Icc B₁.tIn τ) n β (Z₂ j).th := reg_aux_presSize_order hn0 (hZs₂.th j le_rfl)
  have d : PresDiff (Icc B₁.tIn τ) n βd (Z₁ j).th (Z₂ j).th :=
    reg_aux_presDiff_order hn0 (hZd.th j le_rfl)
  obtain ⟨_, _, _, _, _, -, _, _, _, hgz₁, _, _, _⟩ := reg_bgJetsR_fam h₁ 0
  have ha₁ : SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ -B₁.gz t) := smoothFam_const univ hgz₁
  obtain ⟨_, _, _, _, _, -, _, _, _, hgz₂, _, _, _⟩ := reg_bgJetsR_fam h₂ 0
  have ha₂ : SmoothFam (Icc B₂.tIn τ) univ (fun t (_ : R2) ↦ -B₂.gz t) := smoothFam_const univ hgz₂
  have ha₂' : SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ -B₂.gz t) := by rw [← hI2]; exact ha₂
  have ha₁α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ -B₁.gz t) t) ≤
        ENNReal.ofReal Cb := by
    intro t ht
    have hb := (hCb B₁ D₁ τ hτ h₁ 0 t ht).2.2.2.2.2.2.2.2.2.1
    refine (cnormOn_const_le _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]; exact hb
  have ha₂α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ -B₂.gz t) t) ≤
        ENNReal.ofReal Cb := by
    intro t ht
    have ht' : t ∈ Icc B₂.tIn τ := by rw [hI2]; exact ht
    have hb := (hCb B₂ D₂ τ hτ2 h₂ 0 t ht').2.2.2.2.2.2.2.2.2.1
    refine (cnormOn_const_le _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]; exact hb
  have had : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ (fun t (_ : R2) ↦ -B₁.gz t) t x - (fun t (_ : R2) ↦ -B₂.gz t) t x) ≤
        ENNReal.ofReal (Cbl * δ) := by
    intro t ht
    have hb := (hCbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).2.2.2.2.2.2.2.2.2.1
    refine (cnormOn_const_le _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -B₁.gz t - -B₂.gz t = -(B₁.gz t - B₂.gz t) by ring, abs_neg]; exact hb
  have hsm := hCs (Icc B₁.tIn τ) _ _ (fun t (_ : R2) ↦ -B₁.gz t) (fun t (_ : R2) ↦ -B₂.gz t)
      (Z₁ j).th (Z₂ j).th Cb (Cbl * δ) β βd
    hCb0 (by positivity) hβ hβd (seedSupp_subset h₁.planar)
    (fun t ht ↦ seedSupp_subset h₂.planar t (by rw [hI2]; exact ht)) ha₁ ha₂' ha₁α ha₂α
      had p₁ p₂ s₁ s₂ d
  refine reg_aux_presDiff_le hsm ?_
  have e : Cs * (Cb + Cbl * β) * (βd + δ) = Cs * (Cb * βd + Cbl * δ * β) +
      Cs * (Cb * δ + Cbl * β * βd) := by ring
  rw [e]
  have : 0 ≤ Cs * (Cb * δ + Cbl * β * βd) := by positivity
  linarith

/-- Size bound for the Taylor vertical-gradient term `FtO_gzTaylor` of piece `j`: its coefficients
have `C^n` size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_gzTaylor_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_gzTaylor B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ hτ h ↦ absurd h.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  refine ⟨Cs * Cb * β, by positivity, ?_⟩
  intro B D τ hτ h Z hZ hZb hZs
  have hn0 : n ≤ n + (2 * p.M + 1) := by omega
  have hth_pkg := hZ.th j le_rfl
  have hth_size : PresSize (Icc B.tIn τ) n β (Z j).th :=
    reg_aux_presSize_order hn0 (hZs.th j le_rfl)
  obtain ⟨_, _, _, _, _, ha, _, _, _, -, _, _, _⟩ := reg_bgJetsR_fam h 0
  have haα : ∀ t ∈ Icc B.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t x ↦ -(B.PMgz p.M t x - B.gz t)) t) ≤
      ENNReal.ofReal Cb := by
    intro t ht
    exact (hCb B D τ hτ h 0 t ht).2.2.2.2.2.1
  exact hCs _ _ _ _ Cb β hCb0 hβ (seedSupp_subset h.planar) ha haα hth_pkg hth_size

/-- Lipschitz bound for the Taylor vertical-gradient term `FtO_gzTaylor` of piece `j`: for `δ`-close
ring data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_gzTaylor_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_gzTaylor B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_gzTaylor B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ ↦ absurd h₁.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  refine ⟨Cs * (Cb + Cbl * β), by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
  have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
  have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
  have hn0 : n ≤ n + (2 * p.M + 1) := by omega
  have p₁ := hZ₁.th j le_rfl
  have p₂ := hZ₂.th j le_rfl
  have s₁ : PresSize (Icc B₁.tIn τ) n β (Z₁ j).th := reg_aux_presSize_order hn0 (hZs₁.th j le_rfl)
  have s₂ : PresSize (Icc B₁.tIn τ) n β (Z₂ j).th := reg_aux_presSize_order hn0 (hZs₂.th j le_rfl)
  have d : PresDiff (Icc B₁.tIn τ) n βd (Z₁ j).th (Z₂ j).th :=
    reg_aux_presDiff_order hn0 (hZd.th j le_rfl)
  obtain ⟨_, _, _, _, _, ha₁, _, _, _, -, _, _, _⟩ := reg_bgJetsR_fam h₁ 0
  obtain ⟨_, _, _, _, _, ha₂, _, _, _, -, _, _, _⟩ := reg_bgJetsR_fam h₂ 0
  have ha₂' : SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ -(B₂.PMgz p.M t x - B₂.gz t)) := by
    rw [← hI2]; exact ha₂
  have ha₁α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t x ↦ -(B₁.PMgz p.M t x - B₁.gz t)) t) ≤
      ENNReal.ofReal Cb := by
    intro t ht
    exact (hCb B₁ D₁ τ hτ h₁ 0 t ht).2.2.2.2.2.1
  have ha₂α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t x ↦ -(B₂.PMgz p.M t x - B₂.gz t)) t) ≤
      ENNReal.ofReal Cb := by
    intro t ht
    have ht' : t ∈ Icc B₂.tIn τ := by rw [hI2]; exact ht
    exact (hCb B₂ D₂ τ hτ2 h₂ 0 t ht').2.2.2.2.2.1
  have had : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ (fun t x ↦ -(B₁.PMgz p.M t x - B₁.gz t)) t x -
        (fun t x ↦ -(B₂.PMgz p.M t x - B₂.gz t)) t x) ≤ ENNReal.ofReal (Cbl * δ) := by
    intro t ht
    have hb := (hCbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).2.2.2.2.2.1
    have e : (fun x ↦ (fun t x ↦ -(B₁.PMgz p.M t x - B₁.gz t)) t x -
        (fun t x ↦ -(B₂.PMgz p.M t x - B₂.gz t)) t x) =
        fun x ↦ (-1 : ℝ) * ((B₁.PMgz p.M t x - B₁.gz t) - (B₂.PMgz p.M t x - B₂.gz t)) := by
      funext x; ring
    rw [e]
    simpa using cnormOn_const_mul_le (-1 : ℝ) hb
  have hsm := hCs (Icc B₁.tIn τ) _ _ (fun t x ↦ -(B₁.PMgz p.M t x - B₁.gz t)) (fun t x ↦
      -(B₂.PMgz p.M t x - B₂.gz t)) (Z₁ j).th (Z₂ j).th Cb (Cbl * δ) β βd
    hCb0 (by positivity) hβ hβd (seedSupp_subset h₁.planar)
    (fun t ht ↦ seedSupp_subset h₂.planar t (by rw [hI2]; exact ht)) ha₁ ha₂' ha₁α ha₂α
      had p₁ p₂ s₁ s₂ d
  refine reg_aux_presDiff_le hsm ?_
  have e : Cs * (Cb + Cbl * β) * (βd + δ) = Cs * (Cb * βd + Cbl * δ * β) +
      Cs * (Cb * δ + Cbl * β * βd) := by ring
  rw [e]
  have : 0 ≤ Cs * (Cb * δ + Cbl * β * βd) := by positivity
  linarith

/-- Lipschitz bound for the bilinear torque `FtO_bilinear` of piece `j`: for `δ`-close ring data and
pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_bilinear_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_bilinear B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_bilinear B₂ κc D₂ N Z₂ j) := by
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
  have hG := fun l : ℕ ↦ reg_presGrad_size Pr p κc N T R γ c r₀ l n
  choose Cg hCg0 hCg using hG
  have hGl := fun l : ℕ ↦ reg_presGrad_lip Pr p κc N T R γ c r₀ l n
  choose Lg hLg0 hLg using hGl
  obtain ⟨Cm, hCm0, hCm⟩ := reg_mul_size (n + 1) Lmax
  obtain ⟨Cml, hCml0, hCml⟩ := reg_mul_lip (n + 1) Lmax
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  set Cgs : ℝ := ∑ l ∈ Finset.range (2 * Lmax + 1), Cg l with hCgs
  set Lgs : ℝ := ∑ l ∈ Finset.range (2 * Lmax + 1), Lg l with hLgs
  have hCgs0 : 0 ≤ Cgs := Finset.sum_nonneg (fun l _ ↦ hCg0 l)
  have hLgs0 : 0 ≤ Lgs := Finset.sum_nonneg (fun l _ ↦ hLg0 l)
  set jr : ℝ := (j : ℝ) + 1 with hjr
  have hjr0 : 0 ≤ jr := by positivity
  have hjr1 : 1 ≤ jr := by linarith
  set βI : ℝ := jr * β with hβI
  have hβI0 : 0 ≤ βI := by positivity
  set βm : ℝ := Cm * β * (βI + βI) with hβm
  have hβm0 : 0 ≤ βm := mul_nonneg (mul_nonneg hCm0 hβ) (add_nonneg hβI0 hβI0)
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ ↦ absurd h₁.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  set Acoef : ℝ := Cs * Cb * (Lgs * (Cml * (β * (jr + jr) + (βI + βI)))) with hAcoef
  set Bcoef : ℝ := Cs * Cb * (Lgs * βm) + Cs * Cbl * (Cgs * βm) with hBcoef
  have hA0 : 0 ≤ Acoef := by positivity
  have hB0 : 0 ≤ Bcoef := by positivity
  refine ⟨Acoef + Bcoef, by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
  have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
  have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
  have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hjm : ((j - 1 : ℕ) : ℝ) ≤ jr := by
    have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    linarith
  have hjj : (j : ℝ) ≤ jr := by linarith
  have wj : (j : ℝ) * β ≤ βI := mul_le_mul_of_nonneg_right hjj hβ
  have wj' : ((j - 1 : ℕ) : ℝ) * β ≤ βI := mul_le_mul_of_nonneg_right hjm hβ
  have wjd : (j : ℝ) * βd ≤ jr * βd := mul_le_mul_of_nonneg_right hjj hβd
  have wjd' : ((j - 1 : ℕ) : ℝ) * βd ≤ jr * βd := mul_le_mul_of_nonneg_right hjm hβd
  have hjβd0 : 0 ≤ jr * βd := by positivity
  set βdm : ℝ := Cml * (β * (jr * βd + jr * βd) + (βI + βI) * βd) with hβdm
  have hβdm0 : 0 ≤ βdm := by positivity
  have hCg₂ : ∀ (l : ℕ) (i : Fin 2) (P : Analysis.Pres) (b : ℝ), 0 ≤ b →
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P →
      PresSize (Icc B₁.tIn τ) (n + 1) b P →
      ∀ (s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n ((presGrad D₂.X N i P).g l s t) ≤ ENNReal.ofReal (Cg l * b) := by
    intro l
    have h1 := hCg l B₂.toBackground D₂ τ hτ2 h₂.planar
    rw [hI2] at h1
    exact h1
  have hA₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) (Z₁ j).th :=
    hZ₁.th j le_rfl
  have hA₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₂ j).th :=
    hZ₂.th j le_rfl
  have hAL : (Z₁ j).th.L ≤ Lmax := hZb.th j le_rfl
  have hALe : (Z₁ j).th.L = (Z₂ j).th.L := (hZd.th j le_rfl).1
  have hAs₁ : PresSize (Icc B₁.tIn τ) (n + 1) β (Z₁ j).th :=
    reg_aux_presSize_order hn1 (hZs₁.th j le_rfl)
  have hAs₂ : PresSize (Icc B₁.tIn τ) (n + 1) β (Z₂ j).th :=
    reg_aux_presSize_order hn1 (hZs₂.th j le_rfl)
  have hAd : PresDiff (Icc B₁.tIn τ) (n + 1) βd (Z₁ j).th (Z₂ j).th :=
    reg_aux_presDiff_order hn1 (hZd.th j le_rfl)
  have hSp₁ : ∀ m, m ≤ j → PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Def46.sumTo Z₁ m).th :=
    fun m hm ↦ (reg_sumTo_pkg Z₁ m (reg_aux_sumTo_hyp hZ₁ hm)).1
  have hSp₂ : ∀ m, m ≤ j → PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Def46.sumTo Z₂ m).th :=
    fun m hm ↦ (reg_sumTo_pkg Z₂ m (reg_aux_sumTo_hyp hZ₂ hm)).1
  have hSL : ∀ m, m ≤ j → (Def46.sumTo Z₁ m).th.L ≤ Lmax :=
    fun m hm ↦ (reg_band_aux_sumTo hZb m hm).1
  have hSs₁ : ∀ m, m ≤ j → PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (m * β)
      (Def46.sumTo Z₁ m).th :=
    fun m hm ↦ (reg_sumTo_size hβ Z₁ m (reg_aux_sumTo_hyp hZ₁ hm) (reg_aux_sumTo_hypS hZs₁ hm)).1
  have hSs₂ : ∀ m, m ≤ j → PresSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (m * β)
      (Def46.sumTo Z₂ m).th :=
    fun m hm ↦ (reg_sumTo_size hβ Z₂ m (reg_aux_sumTo_hyp hZ₂ hm) (reg_aux_sumTo_hypS hZs₂ hm)).1
  have hSd : ∀ m, m ≤ j → PresDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) (m * βd) (Def46.sumTo Z₁ m).th
      (Def46.sumTo Z₂ m).th :=
    fun m hm ↦ (reg_sumTo_lip hβd Z₁ Z₂ m (reg_aux_sumTo_hyp hZ₁ hm) (reg_aux_sumTo_hyp hZ₂ hm)
      (reg_aux_sumTo_hypD hZd hm)).1
  have hj1 := Nat.sub_le j 1
  have hQp₁ := reg_add_pkg (hSp₁ (j - 1) hj1) (hSp₁ j le_rfl)
  have hQp₂ := reg_add_pkg (hSp₂ (j - 1) hj1) (hSp₂ j le_rfl)
  have hQL1 := hSL (j - 1) hj1
  have hQL2 := hSL j le_rfl
  have hQL : (Analysis.Pres.add (Def46.sumTo Z₁ (j - 1)).th (Def46.sumTo Z₁ j).th).L ≤ Lmax := by
    change max _ _ ≤ Lmax
    exact max_le hQL1 hQL2
  have hQLe : (Analysis.Pres.add (Def46.sumTo Z₁ (j - 1)).th (Def46.sumTo Z₁ j).th).L =
      (Analysis.Pres.add (Def46.sumTo Z₂ (j - 1)).th (Def46.sumTo Z₂ j).th).L := by
    change max _ _ = max _ _
    rw [(hSd (j - 1) hj1).1, (hSd j le_rfl).1]
  have hQs₁ : PresSize (Icc B₁.tIn τ) (n + 1) (βI + βI)
      (Analysis.Pres.add (Def46.sumTo Z₁ (j - 1)).th (Def46.sumTo Z₁ j).th) :=
    reg_add_size hβI0 hβI0 (hSp₁ (j - 1) hj1) (hSp₁ j le_rfl)
      (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hSs₁ (j - 1) hj1) wj'))
      (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hSs₁ j le_rfl) wj))
  have hQs₂ : PresSize (Icc B₁.tIn τ) (n + 1) (βI + βI)
      (Analysis.Pres.add (Def46.sumTo Z₂ (j - 1)).th (Def46.sumTo Z₂ j).th) :=
    reg_add_size hβI0 hβI0 (hSp₂ (j - 1) hj1) (hSp₂ j le_rfl)
      (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hSs₂ (j - 1) hj1) wj'))
      (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hSs₂ j le_rfl) wj))
  have hQd : PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd + jr * βd)
      (Analysis.Pres.add (Def46.sumTo Z₁ (j - 1)).th (Def46.sumTo Z₁ j).th)
      (Analysis.Pres.add (Def46.sumTo Z₂ (j - 1)).th (Def46.sumTo Z₂ j).th) :=
    reg_add_lip hjβd0 hjβd0 (hSp₁ (j - 1) hj1) (hSp₁ j le_rfl) (hSp₂ (j - 1) hj1) (hSp₂ j le_rfl)
      (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le (hSd (j - 1) hj1) wjd'))
      (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le (hSd j le_rfl) wjd))
  have hMp₁ := reg_mul_pkg hA₁ hQp₁
  have hMp₂ := reg_mul_pkg hA₂ hQp₂
  have hMs₁ := hCm (Icc B₁.tIn τ) _ _ _ β (βI + βI) hβ (add_nonneg hβI0 hβI0) hAL hQL
      hA₁ hQp₁ hAs₁ hQs₁
  have hMs₂ := hCm (Icc B₁.tIn τ) _ _ _ β (βI + βI) hβ (add_nonneg hβI0 hβI0)
      (hALe ▸ hAL) (hQLe ▸ hQL)
    hA₂ hQp₂ hAs₂ hQs₂
  have hMd := hCml (Icc B₁.tIn τ) _ _ _ _ _ _ β (βI + βI) βd (jr * βd + jr * βd) hβ
      (add_nonneg hβI0 hβI0) hβd
    (add_nonneg hjβd0 hjβd0) hAL hQL hA₁ hQp₁ hA₂ hQp₂ hAs₁ hAs₂ hQs₁ hQs₂ hAd hQd
  have hML :
      (Analysis.Pres.mul (Z₁ j).th (Analysis.Pres.add (Def46.sumTo Z₁ (j - 1)).th
        (Def46.sumTo Z₁ j).th)).L ≤ 2 * Lmax := by
    change (Z₁ j).th.L + max (Def46.sumTo Z₁ (j - 1)).th.L (Def46.sumTo Z₁ j).th.L ≤ 2 * Lmax
    omega
  have hMLe :
      (Analysis.Pres.mul (Z₁ j).th (Analysis.Pres.add (Def46.sumTo Z₁ (j - 1)).th
        (Def46.sumTo Z₁ j).th)).L =
      (Analysis.Pres.mul (Z₂ j).th (Analysis.Pres.add (Def46.sumTo Z₂ (j - 1)).th
        (Def46.sumTo Z₂ j).th)).L := hMd.1
  have hGp₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (presGrad D₁.X N 0 (Analysis.Pres.mul (Z₁ j).th
        (Analysis.Pres.add (Def46.sumTo Z₁ (j - 1)).th (Def46.sumTo Z₁ j).th))) :=
    reg_presGrad_pkg h₁.planar N 0 _ hMp₁
  have hGp₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (presGrad D₂.X N 0 (Analysis.Pres.mul (Z₂ j).th
        (Analysis.Pres.add (Def46.sumTo Z₂ (j - 1)).th (Def46.sumTo Z₂ j).th))) :=
    reg_aux_presPkg_era htIn (reg_presGrad_pkg h₂.planar N 0 _ (reg_aux_presPkg_era htIn.symm hMp₂))
  have hGs₁ := reg_FtOm_quad_size_aux_bands hGp₁ hML Cg hCg0 βm hβm0
    (fun l hl q s hs ↦ hCg l B₁.toBackground D₁ τ hτ h₁.planar 0 _ βm hβm0 hMp₁ hMs₁ q s hs)
  have hGs₂ := reg_FtOm_quad_size_aux_bands hGp₂ (hMLe ▸ hML) Cg hCg0 βm hβm0
    (fun l hl q s hs ↦ hCg₂ l 0 _ βm hβm0 hMp₂ hMs₂ q s hs)
  have hGd := reg_FtOm_quad_lip_aux_bands hGp₁ hGp₂ hMLe hML Lg hLg0 (βdm + βm * δ) (by positivity)
    (fun l hl q s hs ↦ hLg l B₁.toBackground B₂.toBackground D₁ D₂ τ hτ htIn hA h₁.planar h₂.planar
      δ hδ hcl.planar
      0 _ _ βm βdm hβm0 hβdm0 hMp₁ hMp₂ hMs₁ hMs₂ hMd q s hs)
  obtain ⟨_, _, _, _, _, _, ha₁, _⟩ := reg_bgJetsR_fam h₁ 0
  have ha₂ : SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ -B₂.PMinvR3 p.M t x) := by
    have h := (reg_bgJetsR_fam h₂ 0).2.2.2.2.2.2.1
    rwa [hI2] at h
  have ha₁α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B₁.PMinvR3 p.M t x) ≤
      ENNReal.ofReal Cb :=
    fun t ht ↦ (hCb B₁ D₁ τ hτ h₁ 0 t ht).2.2.2.2.2.2.1
  have ha₂α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B₂.PMinvR3 p.M t x) ≤
      ENNReal.ofReal Cb :=
    fun t ht ↦ (hCb B₂ D₂ τ hτ2 h₂ 0 t (by rw [hI2]; exact ht)).2.2.2.2.2.2.1
  have had : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ -B₁.PMinvR3 p.M t x - -B₂.PMinvR3 p.M t x) ≤ ENNReal.ofReal (Cbl * δ) := by
    intro t ht
    have h1 := (hCbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).2.2.2.2.2.2.1
    have e : (fun x ↦ -B₁.PMinvR3 p.M t x - -B₂.PMinvR3 p.M t x) =
        fun x ↦ (-1 : ℝ) * (B₁.PMinvR3 p.M t x - B₂.PMinvR3 p.M t x) := by
      funext x; ring
    rw [e]
    simpa using cnormOn_const_mul_le (-1 : ℝ) h1
  have hK₁ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₁.toBackground D₁ t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h₁.planar
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset h₂.planar t (by rw [hI2]; exact ht)
  have hsm := hCs (Icc B₁.tIn τ) _ _ (fun t x ↦ -B₁.PMinvR3 p.M t x)
      (fun t x ↦ -B₂.PMinvR3 p.M t x) _ _
    Cb (Cbl * δ) (Cgs * βm) (Lgs * (βdm + βm * δ)) hCb0 (mul_nonneg hCbl0 hδ)
      (mul_nonneg hCgs0 hβm0) (by positivity)
    hK₁ hK₂ ha₁ ha₂ ha₁α ha₂α had hGp₁ hGp₂ hGs₁ hGs₂ hGd
  refine reg_aux_presDiff_le (reg_Ppos_lip hsm) ?_
  have key : Cs * (Cb * (Lgs * (βdm + βm * δ)) + Cbl * δ * (Cgs * βm)) =
      Acoef * βd + Bcoef * δ := by
    linarith
  rw [key]
  exact reg_FtOm_transport_lip_aux_arith hA0 hB0 hβd hδ

end Evolution
end Ring
end EulerBlowup
