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
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

public import EulerBlowup.Evolution.RecipeRegR.VorticityForce.BackgroundJets

/-!
# Regularity of the transport, stretching and torque terms

Size and Lipschitz bounds for the transport, stretching and torque terms of the vorticity force of
a piece: the node-line term (`reg_FtO_Hline_lip`), the background and Taylor advection terms
(`reg_FtO_advectBg_size`, `reg_FtO_advTaylor_lip`), the stretching term (`reg_FtO_stretchV_size`,
`reg_FtO_stretchV_lip`), the buoyancy-jet torque (`reg_FtO_torqueJet_pkg`,
`reg_FtO_torqueJet_lip`), the phase-curvature torque (`reg_FtO_torqueCurv_pkg`,
`reg_FtO_torqueCurv_lip`) and the size of the envelope torque (`reg_FtO_torqueEnv_size`). The
package lemmas keep each term in `PresPkg`, with smooth coefficients supported in the seed support.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution PDE

/-- Lipschitz bound for the node-line vorticity term `FtO_Hline` of piece `j`: for `δ`-close ring
data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_Hline_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_Hline B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_Hline B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨Cr, hCr0, hCr⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Crl, hCrl0, hCrl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  obtain ⟨Cf, hCf0, hCf⟩ := reg_uFrPres_size Pr p κc N T R γ c r₀ n
  obtain ⟨Lf, hLf0, hLf⟩ := reg_uFrPres_lip Pr p κc N T R γ c r₀ n
  refine ⟨3 * Cs * (Cr * Lf * (1 + β) + Crl * (Cf * β)), by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have le0 : n ≤ n + (2 * p.M + 1) := by omega
  have hX0 : 0 ≤ (βd + β * δ) := by positivity
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have hS₂' : LevelsSize (Icc B₂.tIn τ) (n + (2 * p.M + 1)) β Z₂ j := by rw [← htIn]; exact hS₂
  have hK₁ := seedSupp_subset g₁.planar
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset g₂.planar t (htIn ▸ ht)
  have hF₁ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (uFrPres (D₁.xi N) (Z₁ j).om m) :=
    fun m ↦ reg_uFrPres_pkg g₁.planar N (Z₁ j).om (hZ₁.om j le_rfl) m
  have hF₂ : ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (uFrPres (D₂.xi N) (Z₂ j).om m) :=
    fun m ↦ reg_aux_presPkg_era htIn (reg_uFrPres_pkg g₂.planar N (Z₂ j).om (hZ₂'.om j le_rfl) m)
  have hH₁ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ B₁.H t m) :=
    fun m ↦ smoothFam_const univ (reg_bgJetsR_fam g₁ m).2.2.2.2.2.2.2.1
  have hH₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ B₂.H t m) :=
    fun m ↦ by rw [htIn]; exact smoothFam_const univ (reg_bgJetsR_fam g₂ m).2.2.2.2.2.2.2.1
  have hO₁ : SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ -(B₁.OmC t / B₁.rc t)) :=
    smoothFam_const univ (reg_bgJetsR_fam g₁ 0).2.2.2.2.2.2.2.2.1
  have hO₂ : SmoothFam (Icc B₁.tIn τ) univ (fun t (_ : R2) ↦ -(B₂.OmC t / B₂.rc t)) := by
    rw [htIn]; exact smoothFam_const univ (reg_bgJetsR_fam g₂ 0).2.2.2.2.2.2.2.2.1
  have sF₁ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (Cf * β) (uFrPres (D₁.xi N) (Z₁ j).om m) :=
    fun m l q s hs ↦
    hCf B₁.toBackground D₁ τ hT g₁.planar (Z₁ j).om β hβ (hZ₁.om j le_rfl)
      (reg_aux_presSize_order le0 (hS₁.om j le_rfl)) l m q s hs
  have sF₂ : ∀ m : Fin 2, PresSize (Icc B₁.tIn τ) n (Cf * β) (uFrPres (D₂.xi N) (Z₂ j).om m) :=
    fun m l q s hs ↦
    hCf B₂.toBackground D₂ τ hT₂ g₂.planar (Z₂ j).om β hβ (hZ₂'.om j le_rfl)
      (reg_aux_presSize_order le0 (hS₂'.om j le_rfl)) l m q s
      (htIn ▸ hs)
  have eF : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n (Lf * (βd + β * δ))
      (uFrPres (D₁.xi N) (Z₁ j).om m)
      (uFrPres (D₂.xi N) (Z₂ j).om m) := fun m ↦
    ⟨(hD.om j le_rfl).1, fun l q s hs ↦
      hLf B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA g₁.planar g₂.planar δ hδ hcl.planar
      (Z₁ j).om (Z₂ j).om β βd hβ hβd
      (hZ₁.om j le_rfl) (hZ₂.om j le_rfl) (reg_aux_presSize_order le0 (hS₁.om j le_rfl))
      (reg_aux_presSize_order le0 (hS₂.om j le_rfl))
        (reg_aux_presDiff_order le0 (hD.om j le_rfl)) l m q s hs⟩
  have hHb₁ : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B₁.H t m) t) ≤
      ENNReal.ofReal Cr := fun m t ht ↦
    (cnormOn_const_le _ n (B₁.H t m)).trans
      (ENNReal.ofReal_le_ofReal (hCr B₁ D₁ τ hT g₁ m t ht).2.2.2.2.2.2.2.1)
  have hHb₂ : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ B₂.H t m) t) ≤
      ENNReal.ofReal Cr := fun m t ht ↦
    (cnormOn_const_le _ n (B₂.H t m)).trans
      (ENNReal.ofReal_le_ofReal (hCr B₂ D₂ τ hT₂ g₂ m t (htIn ▸ ht)).2.2.2.2.2.2.2.1)
  have hHd : ∀ m : Fin 2, ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ (fun t (_ : R2) ↦ B₁.H t m) t x - (fun t (_ : R2) ↦ B₂.H t m) t x) ≤
        ENNReal.ofReal (Crl * δ) :=
    fun m t ht ↦ (cnormOn_const_le _ n (B₁.H t m - B₂.H t m)).trans
      (ENNReal.ofReal_le_ofReal
        (hCrl B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl m t ht).2.2.2.2.2.2.2.1)
  have hOb₁ : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ -(B₁.OmC t / B₁.rc t)) t) ≤
      ENNReal.ofReal Cr := fun t ht ↦ by
    refine (cnormOn_const_le _ n (-(B₁.OmC t / B₁.rc t))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]; exact (hCr B₁ D₁ τ hT g₁ 0 t ht).2.2.2.2.2.2.2.2.1
  have hOb₂ : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t (_ : R2) ↦ -(B₂.OmC t / B₂.rc t)) t) ≤
      ENNReal.ofReal Cr := fun t ht ↦ by
    refine (cnormOn_const_le _ n (-(B₂.OmC t / B₂.rc t))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]; exact (hCr B₂ D₂ τ hT₂ g₂ 0 t (htIn ▸ ht)).2.2.2.2.2.2.2.2.1
  have hOd : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ (fun t (_ : R2) ↦ -(B₁.OmC t / B₁.rc t)) t x -
        (fun t (_ : R2) ↦ -(B₂.OmC t / B₂.rc t)) t x) ≤
        ENNReal.ofReal (Crl * δ) := fun t ht ↦ by
    refine (cnormOn_const_le _ n (-(B₁.OmC t / B₁.rc t) - -(B₂.OmC t / B₂.rc t))).trans
        (ENNReal.ofReal_le_ofReal ?_)
    have e : -(B₁.OmC t / B₁.rc t) - -(B₂.OmC t / B₂.rc t) =
        -(B₁.OmC t / B₁.rc t - B₂.OmC t / B₂.rc t) := by ring
    rw [e, abs_neg]; exact (hCrl B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl 0 t ht).2.2.2.2.2.2.2.2.1
  have sm : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      (Cs * (Cr * (Lf * (βd + β * δ)) + Crl * δ * (Cf * β)))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B₁.H t m) (uFrPres (D₁.xi N) (Z₁ j).om m))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ B₂.H t m) (uFrPres (D₂.xi N) (Z₂ j).om m)) :=
    fun m ↦ hCs (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) _ _ _ _ Cr (Crl * δ)
      (Cf * β) (Lf * (βd + β * δ)) hCr0 (mul_nonneg hCrl0 hδ) (by positivity) (by positivity)
      hK₁ hK₂ (hH₁ m) (hH₂ m) (hHb₁ m) (hHb₂ m) (hHd m) (hF₁ m) (hF₂ m) (sF₁ m) (sF₂ m) (eF m)
  have so : PresDiff (Icc B₁.tIn τ) n (Cs * (Cr * (Lf * (βd + β * δ)) + Crl * δ * (Cf * β)))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ -(B₁.OmC t / B₁.rc t))
        (uFrPres (D₁.xi N) (Z₁ j).om 1))
      (Analysis.Pres.smulFun (fun t (_ : R2) ↦ -(B₂.OmC t / B₂.rc t))
        (uFrPres (D₂.xi N) (Z₂ j).om 1)) :=
    hCs (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) _ _ _ _ Cr (Crl * δ)
      (Cf * β) (Lf * (βd + β * δ)) hCr0 (mul_nonneg hCrl0 hδ) (by positivity) (by positivity)
      hK₁ hK₂ hO₁ hO₂ hOb₁ hOb₂ hOd (hF₁ 1) (hF₂ 1) (sF₁ 1) (sF₂ 1) (eF 1)
  have hnn : 0 ≤ Cs * (Cr * (Lf * (βd + β * δ)) + Crl * δ * (Cf * β)) := by positivity
  have tot12 := reg_add_lip hnn hnn (reg_smulFun_pkg (hH₁ 0) (hF₁ 0))
      (reg_smulFun_pkg (hH₁ 1) (hF₁ 1))
    (reg_smulFun_pkg (hH₂ 0) (hF₂ 0)) (reg_smulFun_pkg (hH₂ 1) (hF₂ 1)) (sm 0) (sm 1)
  have tot := reg_add_lip (add_nonneg hnn hnn) hnn
    (reg_add_pkg (reg_smulFun_pkg (hH₁ 0) (hF₁ 0)) (reg_smulFun_pkg (hH₁ 1) (hF₁ 1)))
      (reg_smulFun_pkg hO₁ (hF₁ 1))
    (reg_add_pkg (reg_smulFun_pkg (hH₂ 0) (hF₂ 0)) (reg_smulFun_pkg (hH₂ 1) (hF₂ 1)))
      (reg_smulFun_pkg hO₂ (hF₂ 1)) tot12 so
  refine reg_aux_presDiff_le tot ?_
  have hX : (βd + β * δ) ≤ (1 + β) * (βd + δ) := by nlinarith [mul_nonneg hβ hβd]
  have h1 : Cr * (Lf * (βd + β * δ)) ≤ Cr * Lf * (1 + β) * (βd + δ) := by
    have := mul_le_mul_of_nonneg_left hX (mul_nonneg hCr0 hLf0)
    calc Cr * (Lf * (βd + β * δ)) = Cr * Lf * (βd + β * δ) := by ring
      _ ≤ Cr * Lf * ((1 + β) * (βd + δ)) := this
      _ = Cr * Lf * (1 + β) * (βd + δ) := by ring
  have h2 : Crl * δ * (Cf * β) ≤ Crl * (Cf * β) * (βd + δ) := by
    have : δ ≤ βd + δ := by linarith
    have h0 : 0 ≤ Crl * (Cf * β) := by positivity
    nlinarith
  nlinarith [h1, h2, hCs0]

/-- The background advection term `FtO_advectBg` of piece `j` stays in the regularity package
`PresPkg`: smooth coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_advectBg_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_advectBg B κc D N Z j) := by
  have hU : ∀ m : Fin 2, PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Layer.vMpres g B.xc p.M D.X N (Z j).om m) :=
    fun m ↦ reg_vMpres_pkg h N (Z j).om (hZ.om j le_rfl) m
  exact reg_add_pkg (reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam h.planar 0).2.2.1 (hU 0))
    (reg_smulFun_pkg (reg_bgScalars_fam h.planar 1).2.2.1 (hU 1))) (reg_smulFun_pkg
      (reg_bgJetsR_fam h 0).2.2.2.2.1 (hU 1))

/-- Size bound for the background advection term `FtO_advectBg` of piece `j`: its coefficients have
`C^n` size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtO_advectBg_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_advectBg B κc D N Z j) := by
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
  obtain ⟨Cr, hCr0, hCr⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  have hu := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  refine ⟨Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) +
      Cs * Cb * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) +
    Cs * Cr * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β), by positivity,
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
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B.PMOm p.M t) x)
        (Layer.vMpres g B.xc p.M D.X N (Z j).om m)) :=
    fun m ↦ hCs (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) _ _ Cb
      (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) hCb0 hSU0 hK (reg_bgScalars_fam h.planar m).2.2.1
      (fun t ht ↦ (hCb B.toBackground D τ hT h.planar m t ht).2.2.1) (hU m) (sU m)
  have sr : PresSize (Icc B.tIn τ) n (Cs * Cr * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β))
      (Analysis.Pres.smulFun (fun t x ↦ -B.PMOmOverR p.M t x)
        (Layer.vMpres g B.xc p.M D.X N (Z j).om 1)) :=
    hCs (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) _ _ Cr
      (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) hCr0 hSU0 hK (reg_bgJetsR_fam h 0).2.2.2.2.1
      (fun t ht ↦ (hCr B D τ hT h 0 t ht).2.2.2.2.1) (hU 1) (sU 1)
  exact reg_add_size (by positivity) (by positivity)
    (reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam h.planar 0).2.2.1 (hU 0))
      (reg_smulFun_pkg (reg_bgScalars_fam h.planar 1).2.2.1 (hU 1)))
    (reg_smulFun_pkg (reg_bgJetsR_fam h 0).2.2.2.2.1 (hU 1))
    (reg_add_size (by positivity) (by positivity)
      (reg_smulFun_pkg (reg_bgScalars_fam h.planar 0).2.2.1 (hU 0))
      (reg_smulFun_pkg (reg_bgScalars_fam h.planar 1).2.2.1 (hU 1)) (sm 0) (sm 1)) sr

/-- Lipschitz bound for the background advection term `FtO_advectBg` of piece `j`: for `δ`-close
ring data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtO_advectBg_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_advectBg B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_advectBg B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨Cb0, hCb00, hCb⟩ := reg_bgScalars_size Pr p κc T R γ c r₀ n
  obtain ⟨Cbl0, hCbl00, hCbl⟩ := reg_bgScalars_lip Pr p κc T R γ c r₀ n
  obtain ⟨Cr, hCr0, hCr⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Crl, hCrl0, hCrl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  obtain ⟨Cb, hCbdef⟩ : ∃ x : ℝ, x = Cb0 + Cr := ⟨_, rfl⟩
  obtain ⟨Cbl, hCbldef⟩ : ∃ x : ℝ, x = Cbl0 + Crl := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCbdef]; positivity
  have hCbl0 : 0 ≤ Cbl := by rw [hCbldef]; positivity
  have hCbw : Cb0 ≤ Cb := by rw [hCbdef]; linarith
  have hCrw : Cr ≤ Cb := by rw [hCbdef]; linarith
  have hCblw : Cbl0 ≤ Cbl := by rw [hCbldef]; linarith
  have hCrlw : Crl ≤ Cbl := by rw [hCbldef]; linarith
  have hu := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cu hCu0 hCu using hu
  have hul := fun l : ℕ ↦ reg_vMpres_lip g Pr p κc N T R γ c r₀ l n
  choose Lu hLu0 hLu using hul
  have hSU0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Cu l * β) := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hCu0 l) hβ
  have hSLu0 : 0 ≤ (∑ l ∈ Finset.range (Lmax + 1), Lu l) := Finset.sum_nonneg fun l _ ↦ hLu0 l
  refine ⟨3 * Cs * (Cb * (∑ l ∈ Finset.range (Lmax + 1), Lu l) * (1 + β) +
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
  have wk : ∀ {S : Set R2} {k : ℕ} {f : R2 → ℝ} {a b : ℝ}, a ≤ b → Analysis.cnormOn S k f ≤
      ENNReal.ofReal a →
      Analysis.cnormOn S k f ≤ ENNReal.ofReal b :=
        fun hab h ↦ h.trans (ENNReal.ofReal_le_ofReal hab)
  have fam₂ : ∀ m : Fin 2, SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ pd m (B₂.PMOm p.M t) x) :=
    fun m ↦ by rw [htIn]; exact (reg_bgScalars_fam g₂.planar m).2.2.1
  have famr₁ : SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ -B₁.PMOmOverR p.M t x) :=
    (reg_bgJetsR_fam g₁ 0).2.2.2.2.1
  have famr₂ : SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ -B₂.PMOmOverR p.M t x) := by
    rw [htIn]; exact (reg_bgJetsR_fam g₂ 0).2.2.2.2.1
  have sm : ∀ m : Fin 2, PresDiff (Icc B₁.tIn τ) n
      (Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) +
        Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B₁.PMOm p.M t) x)
        (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m))
      (Analysis.Pres.smulFun (fun t x ↦ pd m (B₂.PMOm p.M t) x)
        (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m)) :=
    fun m ↦ hCs (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) _ _ _ _ Cb (Cbl * δ)
      (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) hCb0 (mul_nonneg hCbl0 hδ) hSU0
        (mul_nonneg hSLu0 hX0) hK₁ hK₂ (reg_bgScalars_fam g₁.planar m).2.2.1
      (fam₂ m) (fun t ht ↦ wk hCbw (hCb B₁.toBackground D₁ τ hT g₁.planar m t ht).2.2.1)
      (fun t ht ↦ wk hCbw (hCb B₂.toBackground D₂ τ hT₂ g₂.planar m t (htIn ▸ ht)).2.2.1)
      (fun t ht ↦ wk (mul_le_mul_of_nonneg_right hCblw hδ)
        (hCbl B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA g₁.planar g₂.planar δ
          hδ hcl.planar m t ht).2.2.1)
      (hU₁ m) (hU₂ m) (sU₁ m) (sU₂ m) (eU m)
  have had : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ -B₁.PMOmOverR p.M t x - -B₂.PMOmOverR p.M t x) ≤ ENNReal.ofReal (Cbl * δ) := by
    intro t ht
    have h1 := (hCrl B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl 0 t ht).2.2.2.2.1
    have e : (fun x ↦ -B₁.PMOmOverR p.M t x - -B₂.PMOmOverR p.M t x) =
        fun x ↦ (-1 : ℝ) * (B₁.PMOmOverR p.M t x - B₂.PMOmOverR p.M t x) := by
      funext x; ring
    rw [e]
    have h2 := cnormOn_const_mul_le (-1 : ℝ) h1
    have h3 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        (-1 : ℝ) * (B₁.PMOmOverR p.M t x - B₂.PMOmOverR p.M t x)) ≤
        ENNReal.ofReal (Crl * δ) := by simpa using h2
    exact wk (mul_le_mul_of_nonneg_right hCrlw hδ) h3
  have sr : PresDiff (Icc B₁.tIn τ) n
      (Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) +
        Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)))
      (Analysis.Pres.smulFun (fun t x ↦ -B₁.PMOmOverR p.M t x)
        (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om 1))
      (Analysis.Pres.smulFun (fun t x ↦ -B₂.PMOmOverR p.M t x)
        (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om 1)) :=
    hCs (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) _ _ _ _ Cb (Cbl * δ)
      (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)
      ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) hCb0 (mul_nonneg hCbl0 hδ) hSU0
        (mul_nonneg hSLu0 hX0) hK₁ hK₂ famr₁ famr₂
      (fun t ht ↦ wk hCrw (hCr B₁ D₁ τ hT g₁ 0 t ht).2.2.2.2.1)
      (fun t ht ↦ wk hCrw (hCr B₂ D₂ τ hT₂ g₂ 0 t (htIn ▸ ht)).2.2.2.2.1)
      had (hU₁ 1) (hU₂ 1) (sU₁ 1) (sU₂ 1) (eU 1)
  have hnn : 0 ≤ Cs * (Cb * ((∑ l ∈ Finset.range (Lmax + 1), Lu l) * (βd + β * δ)) +
      Cbl * δ * (∑ l ∈ Finset.range (Lmax + 1), Cu l * β)) := by positivity
  have tot12 := reg_add_lip hnn hnn (reg_smulFun_pkg (reg_bgScalars_fam g₁.planar 0).2.2.1 (hU₁ 0))
    (reg_smulFun_pkg (reg_bgScalars_fam g₁.planar 1).2.2.1 (hU₁ 1))
      (reg_smulFun_pkg (fam₂ 0) (hU₂ 0))
    (reg_smulFun_pkg (fam₂ 1) (hU₂ 1)) (sm 0) (sm 1)
  have tot := reg_add_lip (add_nonneg hnn hnn) hnn
    (reg_add_pkg (reg_smulFun_pkg (reg_bgScalars_fam g₁.planar 0).2.2.1 (hU₁ 0))
      (reg_smulFun_pkg (reg_bgScalars_fam g₁.planar 1).2.2.1 (hU₁ 1)))
    (reg_smulFun_pkg famr₁ (hU₁ 1))
    (reg_add_pkg (reg_smulFun_pkg (fam₂ 0) (hU₂ 0)) (reg_smulFun_pkg (fam₂ 1) (hU₂ 1)))
    (reg_smulFun_pkg famr₂ (hU₂ 1)) tot12 sr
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

/-- The Taylor advection term `FtO_advTaylor` of piece `j` stays in the regularity package
`PresPkg`: smooth coefficients supported in the seed support, when the pieces are. -/
theorem reg_FtO_advTaylor_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_advTaylor B κc D N Z j) := by
  exact reg_add_pkg (reg_FtO_advectBg_pkg h N hZ) (reg_neg_pkg (reg_FtO_Hline_pkg h N hZ))

/-- Size bound for the Taylor advection term `FtO_advTaylor` of piece `j`: its coefficients have
`C^n` size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_advTaylor_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_advTaylor B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := reg_FtO_advectBg_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C₂, hC₂0, hC₂⟩ := reg_FtO_Hline_size g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  exact reg_add_size hC₁0 hC₂0 (reg_FtO_advectBg_pkg h N hZ)
      (reg_neg_pkg (reg_FtO_Hline_pkg h N hZ))
    (hC₁ B D τ hT h Z hZ hB hS) (reg_neg_size (hC₂ B D τ hT h Z hZ hB hS))

/-- Lipschitz bound for the Taylor advection term `FtO_advTaylor` of piece `j`: for `δ`-close ring
data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_advTaylor_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_advTaylor B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_advTaylor B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨L₁, hL₁0, hL₁⟩ := reg_FtO_advectBg_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L₂, hL₂0, hL₂⟩ := reg_FtO_Hline_lip g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨L₁ + L₂, add_nonneg hL₁0 hL₂0,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hZ₂' := reg_aux_levelsPkg_era htIn hZ₂
  have h1 := hL₁ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have h2 := hL₂ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have hx : 0 ≤ βd + δ := add_nonneg hβd hδ
  have tot := reg_add_lip (mul_nonneg hL₁0 hx) (mul_nonneg hL₂0 hx)
    (reg_FtO_advectBg_pkg g₁ N hZ₁) (reg_neg_pkg (reg_FtO_Hline_pkg g₁ N hZ₁))
    (reg_aux_presPkg_era htIn (reg_FtO_advectBg_pkg g₂ N hZ₂'))
      (reg_neg_pkg (reg_aux_presPkg_era htIn (reg_FtO_Hline_pkg g₂ N hZ₂')))
    h1 (reg_neg_lip h2)
  exact reg_aux_presDiff_le tot (le_of_eq (by ring))

/-- Size bound for the stretching term `FtO_stretchV` of piece `j`: its coefficients have `C^n` size
at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_stretchV_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_stretchV B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := Evolution.reg_smulFun_size n (γ * p.ell) r₀ hρr
    refine ⟨Cs * Cb * β, by positivity, ?_⟩
    intro B D τ hτ h Z hZ hZb hZs
    have hom_pkg : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (Layer.omToTrig (Z j).om) :=
      Evolution.reg_omToTrig_pkg (hZ.om j le_rfl)
    have hom_size : Evolution.PresSize (Icc B.tIn τ) n β (Layer.omToTrig (Z j).om) :=
      Evolution.reg_omToTrig_size (Evolution.reg_aux_presSize_order (by omega) (hZs.om j le_rfl))
    have hsub := Evolution.seedSupp_subset h.planar
    exact hCs _ _ _ _ Cb β hCb0 hβ hsub (reg_bgJetsR_fam h 0).2.1
      (fun t ht ↦ (hCb B D τ hτ h 0 t ht).2.1) hom_pkg hom_size
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ hτ h
    exact absurd h.planar.radii hρr

/-- Lipschitz bound for the stretching term `FtO_stretchV` of piece `j`: for `δ`-close ring data and
pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_stretchV_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_stretchV B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_stretchV B₂ κc D₂ N Z₂ j) := by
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
  · obtain ⟨Cs, hCs0, hCs⟩ := Evolution.reg_smulFun_lip n (γ * p.ell) r₀ hρr
    refine ⟨Cs * (Cb + Cbl * β), by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
    have hsub₁ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₁.toBackground D₁ t ⊆
        closedBall (0 : R2) (γ * p.ell) :=
      Evolution.seedSupp_subset h₁.planar
    have hsub₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
        closedBall (0 : R2) (γ * p.ell) := by
      intro t ht; exact Evolution.seedSupp_subset h₂.planar t (by rw [hI2]; exact ht)
    have hT₁_pkg : Evolution.PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
        (Layer.omToTrig (Z₁ j).om) :=
      Evolution.reg_omToTrig_pkg (hZ₁.om j le_rfl)
    have hT₂_pkg : Evolution.PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
        (Layer.omToTrig (Z₂ j).om) :=
      Evolution.reg_omToTrig_pkg (hZ₂.om j le_rfl)
    have hT₁_size : Evolution.PresSize (Icc B₁.tIn τ) n β (Layer.omToTrig (Z₁ j).om) :=
      Evolution.reg_omToTrig_size (Evolution.reg_aux_presSize_order (by omega) (hZs₁.om j le_rfl))
    have hT₂_size : Evolution.PresSize (Icc B₁.tIn τ) n β (Layer.omToTrig (Z₂ j).om) :=
      Evolution.reg_omToTrig_size (Evolution.reg_aux_presSize_order (by omega) (hZs₂.om j le_rfl))
    have hT_diff : Evolution.PresDiff (Icc B₁.tIn τ) n βd (Layer.omToTrig (Z₁ j).om)
        (Layer.omToTrig (Z₂ j).om) :=
      Evolution.reg_omToTrig_lip (reg_aux_presDiff_order (by omega) (hZd.om j le_rfl))
    have hfam₁ : Evolution.SmoothFam (Icc B₁.tIn τ) univ
        (fun t x ↦ -(B₁.PMU p.M t x 1 * B₁.PMinvR p.M t x) -
          B₁.mu t * (B₁.PMrcOverR p.M t x - 1)) :=
      (reg_bgJetsR_fam h₁ 0).2.1
    have hfam₂ : Evolution.SmoothFam (Icc B₁.tIn τ) univ
        (fun t x ↦ -(B₂.PMU p.M t x 1 * B₂.PMinvR p.M t x) -
          B₂.mu t * (B₂.PMrcOverR p.M t x - 1)) := by
      have h1 := (reg_bgJetsR_fam h₂ 0).2.1; rw [hI2] at h1; exact h1
    have hk := hCs _ _ _ _ _ _ _ Cb (Cbl * δ) β βd hCb0 (by positivity) hβ hβd hsub₁
        hsub₂ hfam₁ hfam₂
      (fun t ht ↦ (hCb B₁ D₁ τ hτ h₁ 0 t ht).2.1)
      (fun t ht ↦ (hCb B₂ D₂ τ hτ2 h₂ 0 t (by rw [hI2]; exact ht)).2.1)
      (fun t ht ↦ (hCbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).2.1)
      hT₁_pkg hT₂_pkg hT₁_size hT₂_size hT_diff
    refine Evolution.reg_aux_presDiff_le hk ?_
    have e1 : Cs * (Cb * βd + Cbl * δ * β) = Cs * (Cb * βd + (Cbl * β) * δ) := by ring
    rw [e1, mul_assoc Cs]
    exact mul_le_mul_of_nonneg_left
        (Evolution.reg_FtOm_transport_lip_aux_arith hCb0 (by positivity) hβd hδ) hCs0
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁
    exact absurd h₁.planar.radii hρr

/-- Package step of `reg_FtO_torqueJet_pkg`: `-J g N l ∂₀X` is a smooth family when `J` and `g`
are. -/
private theorem reg_FtO_torqueJet_pkg_s_cyl_8_aux_fam {M : ℕ} {I : Set ℝ} {D : KinData M}
    (hX : ContinuousOn D.Xt I)
    {J : ℝ → R2 → ℝ} (hJ : SmoothFam I univ J) {g : ℝ → R2 → ℝ} (hg : SmoothFam I univ g)
    (N : ℝ) (l : ℕ) :
    SmoothFam I univ (fun t x ↦ -(J t x * (g t x * (N * l * pd 0 (D.X t) x)))) := by
  have hXf : SmoothFam I univ (fun t x ↦ D.X t x) := smoothFam_polyEval I D.Xt hX
  have hdX : SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x) :=
    smoothFam_localOp_aux_pd isOpen_univ hXf 0
  have h2 : SmoothFam I univ (fun (t : ℝ) (_ : R2) ↦ -(N * (l : ℝ))) :=
    smoothFam_const univ continuousOn_const
  have h3 :=
    smoothFam_mul isOpen_univ h2 (smoothFam_mul isOpen_univ hJ (smoothFam_mul isOpen_univ hg hdX))
  have he : (fun t x ↦ -(J t x * (g t x * (N * l * pd 0 (D.X t) x)))) =
      fun t x ↦ -(N * (l : ℝ)) * (J t x * (g t x * pd 0 (D.X t) x)) := by grind
  rw [he]; exact h3

/-- `-(N l) J ∂₀X` is a smooth family when `J` is. -/
private theorem reg_FtO_torqueJet_pkg_s_cyl_8_aux_afam {M : ℕ} {I : Set ℝ} {D : KinData M}
    (hX : ContinuousOn D.Xt I)
    {J : ℝ → R2 → ℝ} (hJ : SmoothFam I univ J) (N : ℝ) (l : ℕ) :
    SmoothFam I univ (fun t x ↦ -(N * (l : ℝ)) * (J t x * pd 0 (D.X t) x)) := by
  have hXf : SmoothFam I univ (fun t x ↦ D.X t x) := smoothFam_polyEval I D.Xt hX
  have hdX : SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x) :=
    smoothFam_localOp_aux_pd isOpen_univ hXf 0
  have h2 : SmoothFam I univ (fun (t : ℝ) (_ : R2) ↦ -(N * (l : ℝ))) :=
    smoothFam_const univ continuousOn_const
  exact smoothFam_mul isOpen_univ h2 (smoothFam_mul isOpen_univ hJ hdX)

/-- `∂₀X(t)` is smooth with `C^n` norm on the disc of radius `r₀` at most `C Rb` when the phase jet
is bounded by `Rb`. -/
private theorem reg_FtO_torqueJet_pkg_s_cyl_8_aux_dX (M n : ℕ) (r₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D : KinData M) (t Rb : ℝ), ‖D.Xt t‖ ≤ Rb → 0 < r₀ →
      ContDiff ℝ ∞ (fun x ↦ pd 0 (D.X t) x) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ pd 0 (D.X t) x) ≤ ENNReal.ofReal (C * Rb) := by
  obtain ⟨C, hC0, hC⟩ := cnormOn_polyEval_le M (n + 1) r₀
  refine ⟨C, hC0, fun D t Rb hRb hr₀ ↦ ?_⟩
  have he : (fun x ↦ pd 0 (D.X t) x) = ∂[0] (Analysis.Poly.eval (D.Xt t)) := rfl
  refine ⟨?_, ?_⟩
  · rw [he]; exact contDiff_top_iteratedPartialDeriv (Analysis.D3_2_equiv_aux2 (D.Xt t)) [0]
  · rw [he]
    exact (cnormOn_partialDeriv_le n _ 0).trans ((hC (D.Xt t)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRb hC0)))

/-- `C^n` bound `α CJ Rb` for the multiplier `-(N l) J ∂₀X` of the buoyancy-jet torque. -/
private theorem reg_FtO_torqueJet_pkg_s_cyl_8_aux_scalar (M n : ℕ) (r₀ N : ℝ) (Lmax : ℕ) :
    ∃ α : ℝ, 0 ≤ α ∧
    ∀ (I : Set ℝ) (D : KinData M) (Rb : ℝ) (J : ℝ → R2 → ℝ) (CJ : ℝ), ContinuousOn D.Xt I →
    (∀ t ∈ I, ‖D.Xt t‖ ≤ Rb) →
      0 < r₀ → SmoothFam I univ J → 0 ≤ CJ →
      (∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r₀) n (J t) ≤ ENNReal.ofReal CJ) →
      ∀ l : ℕ, l ≤ Lmax → ∀ t ∈ I,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -(N * (l : ℝ)) * (J t x * pd 0 (D.X t) x)) ≤
          ENNReal.ofReal (α * CJ * Rb) := by
  obtain ⟨C, hC0, hC⟩ := reg_FtO_torqueJet_pkg_s_cyl_8_aux_dX M n r₀
  refine ⟨|N| * Lmax * 2 ^ n * C, by positivity,
      fun I D Rb J CJ hXc hXb hr₀ hJ hCJ hJb l hl t ht ↦ ?_⟩
  obtain ⟨hsm, hsz⟩ := hC D t Rb (hXb t ht) hr₀
  have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hXb t ht)
  have hprod : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ J t x * pd 0 (D.X t) x) ≤
      ENNReal.ofReal (2 ^ n * CJ * (C * Rb)) :=
    cnormOn_mul_le isOpen_ball ((hJ.smooth t ht).mono (subset_univ _)) hsm.contDiffOn hCJ
      (by positivity) (hJb t ht) hsz
  refine (cnormOn_const_mul_le _ hprod).trans (ENNReal.ofReal_le_ofReal ?_)
  have hl' : (l : ℝ) ≤ Lmax := by exact_mod_cast hl
  rw [abs_neg, abs_mul, Nat.abs_cast]
  have : |N| * (l : ℝ) * (2 ^ n * CJ * (C * Rb)) ≤ |N| * (Lmax : ℝ) * (2 ^ n * CJ * (C * Rb)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hl' (abs_nonneg _)
  calc |N| * (l : ℝ) * (2 ^ n * CJ * (C * Rb)) ≤ |N| * (Lmax : ℝ) * (2 ^ n * CJ * (C * Rb)) := this
    _ = |N| * Lmax * 2 ^ n * C * CJ * Rb := by ring

/-- Multiplying a package presentation slot by slot by `-J N l ∂₀X` stays in the package. -/
private theorem reg_FtO_torqueJet_pkg_s_cyl_8_aux_PBpkg {M : ℕ} {I : Set ℝ} {K : ℝ → Set R2}
    (D : KinData M)
    (hX : ContinuousOn D.Xt I)
    {J : ℝ → R2 → ℝ} (hJ : SmoothFam I univ J) (N : ℝ) {Q : Analysis.Pres} (hQ : PresPkg I K Q) :
    PresPkg I K (⟨Q.L, fun l q t x ↦
      -(J t x * (Q.g l q t x * (N * l * pd 0 (D.X t) x)))⟩ : Analysis.Pres) := by
  refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
  · exact reg_FtO_torqueJet_pkg_s_cyl_8_aux_fam hX hJ (hQ.fam l q) N l
  · refine subset_trans ?_ (hQ.supp l q s hs)
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    by_contra hy
    apply hx
    have h0 : Q.g l q s x = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [h0]
  · have h0 : Q.g l q s x = 0 := hQ.clean l hl q s hs x
    simp [h0]

/-- The buoyancy-jet torque `FtO_torqueJet` of piece `j` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
theorem reg_FtO_torqueJet_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_torqueJet B κc D N Z j) := by
  have hth : PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th :=
    hZ.th j le_rfl
  have hJ : SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x - B.kappaC t) :=
    (reg_bgJetsR_fam h 0).2.2.1
  have hB := reg_FtO_torqueJet_pkg_s_cyl_8_aux_PBpkg D h.planar.Xt_cont hJ N hth
  have hA := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th.L
  have key : PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (requadPres (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)
        (⟨(Z j).th.L, fun l q t x ↦
          -((B.PMkappa p.M t x - B.kappaC t) *
            ((Z j).th.g l q t x * (N * l * pd 0 (D.X t) x)))⟩)) :=
    reg_requadPres_pkg rfl hA hB
  exact key

/-- Size bound for the buoyancy-jet torque `FtO_torqueJet` of piece `j`: its coefficients have `C^n`
size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_torqueJet_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_torqueJet B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨α, hα0, hα⟩ := reg_FtO_torqueJet_pkg_s_cyl_8_aux_scalar p.M n r₀ N Lmax
  obtain ⟨CJ, hCJ0, hCJ⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    refine ⟨0 + Cs * (α * CJ * max R 0) * β, by positivity, ?_⟩
    intro B D τ hτ h Z hZ hZb hZs
    have hell : 0 < p.ell := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hr₀ : 0 < r₀ :=
      lt_of_le_of_lt (mul_pos (by linarith [h.planar.γ_one]) hell).le h.planar.radii
    have hth_pkg : PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th :=
      hZ.th j le_rfl
    have hth_size : PresSize (Icc B.tIn τ) n β (Z j).th :=
      reg_aux_presSize_order (by omega) (hZs.th j le_rfl)
    have hsub := seedSupp_subset h.planar
    have hXb : ∀ t ∈ Icc B.tIn τ, ‖D.Xt t‖ ≤ max R 0 :=
      fun t ht ↦ (h.planar.Xt_bd t ht).trans (le_max_left _ _)
    have hJ : SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMkappa p.M t x - B.kappaC t) :=
      (reg_bgJetsR_fam h 0).2.2.1
    have hJb : ∀ t ∈ Icc B.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t x ↦ B.PMkappa p.M t x - B.kappaC t) t) ≤
        ENNReal.ofReal CJ := fun t ht ↦ (hCJ B D τ hτ h 0 t ht).2.2.1
    set PB : Analysis.Pres := ⟨(Z j).th.L, fun l q t x ↦
      -((B.PMkappa p.M t x - B.kappaC t) *
        ((Z j).th.g l q t x * (N * l * pd 0 (D.X t) x)))⟩ with hPB
    have hBpkg : PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) PB :=
      reg_FtO_torqueJet_pkg_s_cyl_8_aux_PBpkg D h.planar.Xt_cont hJ N hth_pkg
    have hBsize : PresSize (Icc B.tIn τ) n (Cs * (α * CJ * max R 0) * β) PB := by
      intro l q t ht
      by_cases hl : l ≤ (Z j).th.L
      · have hlL : l ≤ Lmax := hl.trans (hZb.th j le_rfl)
        have hfam := reg_FtO_torqueJet_pkg_s_cyl_8_aux_afam h.planar.Xt_cont hJ N l
        have hsz := hα (Icc B.tIn τ) D (max R 0) _ CJ h.planar.Xt_cont hXb hr₀ hJ hCJ0 hJb l hlL
        have hS := hCs _ _ _ (Z j).th (α * CJ * max R 0) β (by positivity) hβ hsub hfam hsz
            hth_pkg hth_size
          l q t ht
        have he : PB.g l q t = (Analysis.Pres.smulFun
            (fun t x ↦ -(N * (l : ℝ)) * ((B.PMkappa p.M t x - B.kappaC t) * pd 0 (D.X t) x))
              (Z j).th).g l q t := by
          funext x; simp only [PB, Analysis.Pres.smulFun]; ring
        rw [he]; exact hS
      · have h0 : PB.g l q t = fun _ ↦ 0 := by
          funext x
          have hz : (Z j).th.g l q t x = 0 := hth_pkg.clean l (not_le.1 hl) q t ht x
          simp [PB, hz]
        rw [h0, Analysis.cnorm_zero]; exact bot_le
    have hApkg := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B.tIn τ)
        (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th.L
    have hAsize : PresSize (Icc B.tIn τ) n 0 (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) := by
      intro l q s hs
      change Analysis.cnorm n (fun _ ↦ (0 : ℝ)) ≤ _
      rw [Analysis.cnorm_zero]; exact bot_le
    have key : PresSize (Icc B.tIn τ) n (0 + Cs * (α * CJ * max R 0) * β)
        (requadPres (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB) :=
      reg_requadPres_size le_rfl (by positivity) hApkg hBpkg hAsize hBsize
    exact key
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ hτ h
    exact absurd h.planar.radii hρr

/-- Lipschitz bound for the multiplier of the buoyancy-jet torque under `δ`-close data. -/
private theorem reg_FtO_torqueJet_lip_s_cyl_8_aux_scalar_lip (M n : ℕ) (r₀ N : ℝ) (Lmax : ℕ) :
    ∃ α' : ℝ, 0 ≤ α' ∧
    ∀ (I : Set ℝ) (D₁ D₂ : KinData M) (Rb δ : ℝ) (J₁ J₂ : ℝ → R2 → ℝ) (CJ CJl : ℝ),
      (∀ t ∈ I, ‖D₁.Xt t‖ ≤ Rb) → (∀ t ∈ I, ‖D₁.Xt t - D₂.Xt t‖ ≤ δ) → 0 < r₀ → 0 ≤ δ →
      SmoothFam I univ J₁ → SmoothFam I univ J₂ → 0 ≤ CJ → 0 ≤ CJl →
      (∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r₀) n (J₂ t) ≤ ENNReal.ofReal CJ) →
      (∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ J₁ t x - J₂ t x) ≤
        ENNReal.ofReal (CJl * δ)) →
      ∀ l : ℕ, l ≤ Lmax → ∀ t ∈ I,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -(N * (l : ℝ)) * (J₁ t x * pd 0 (D₁.X t) x) -
          -(N * (l : ℝ)) * (J₂ t x * pd 0 (D₂.X t) x)) ≤
            ENNReal.ofReal (α' * (CJl * Rb + CJ) * δ) := by
  obtain ⟨C, hC0, hC⟩ := reg_FtO_torqueJet_pkg_s_cyl_8_aux_dX M n r₀
  refine ⟨|N| * Lmax * 2 ^ n * C, by positivity, ?_⟩
  intro I D₁ D₂ Rb δ J₁ J₂ CJ CJl hX₁b hXd hr₀ hδ hJ₁ hJ₂ hCJ hCJl hJ₂b hJd l hl t ht
  have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hX₁b t ht)
  set D₁₂ : KinData M := ⟨fun s ↦ D₁.Xt s - D₂.Xt s, D₁.Phi, D₁.Rhat⟩ with hD₁₂
  obtain ⟨hsm₁, hsz₁⟩ := hC D₁ t Rb (hX₁b t ht) hr₀
  obtain ⟨hsm₂, -⟩ := hC D₂ t _ le_rfl hr₀
  obtain ⟨hsmd, hszd⟩ := hC D₁₂ t δ (hXd t ht) hr₀
  have hJ₁s : ContDiffOn ℝ ∞ (J₁ t) (ball (0 : R2) r₀) := (hJ₁.smooth t ht).mono (subset_univ _)
  have hJ₂s : ContDiffOn ℝ ∞ (J₂ t) (ball (0 : R2) r₀) := (hJ₂.smooth t ht).mono (subset_univ _)
  have he : EqOn (fun x ↦ -(N * (l : ℝ)) * (J₁ t x * pd 0 (D₁.X t) x) -
      -(N * (l : ℝ)) * (J₂ t x * pd 0 (D₂.X t) x))
      (fun x ↦ -(N * (l : ℝ)) * ((J₁ t x - J₂ t x) * pd 0 (D₁.X t) x + J₂ t x * pd 0 (D₁₂.X t) x))
        (ball (0 : R2) r₀) := by
    intro x _
    simp only [hD₁₂, ← reg_FtOm_torqueCurv_lip_aux_pd_sub D₁ D₂ t]
    ring
  rw [cnormOn_congr isOpen_ball he n]
  have h1 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ (J₁ t x - J₂ t x) * pd 0 (D₁.X t) x) ≤
      ENNReal.ofReal (2 ^ n * (CJl * δ) * (C * Rb)) :=
    cnormOn_mul_le isOpen_ball (hJ₁s.sub hJ₂s) hsm₁.contDiffOn (by positivity) (by positivity)
      (hJd t ht) hsz₁
  have h2 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ J₂ t x * pd 0 (D₁₂.X t) x) ≤
      ENNReal.ofReal (2 ^ n * CJ * (C * δ)) :=
    cnormOn_mul_le isOpen_ball hJ₂s hsmd.contDiffOn hCJ (by positivity) (hJ₂b t ht) hszd
  have h12 := cnormOn_add_le isOpen_ball ((hJ₁s.sub hJ₂s).mul hsm₁.contDiffOn)
      (hJ₂s.mul hsmd.contDiffOn)
    (by positivity) (by positivity) h1 h2
  refine (cnormOn_const_mul_le _ h12).trans (ENNReal.ofReal_le_ofReal ?_)
  have hl' : (l : ℝ) ≤ Lmax := by exact_mod_cast hl
  rw [abs_neg, abs_mul, Nat.abs_cast]
  have hsum : 2 ^ n * (CJl * δ) * (C * Rb) + 2 ^ n * CJ * (C * δ) =
      2 ^ n * C * (CJl * Rb + CJ) * δ := by ring
  rw [hsum]
  have : |N| * (l : ℝ) * (2 ^ n * C * (CJl * Rb + CJ) * δ) ≤
      |N| * (Lmax : ℝ) * (2 ^ n * C * (CJl * Rb + CJ) * δ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hl' (abs_nonneg _)
  calc |N| * (l : ℝ) * (2 ^ n * C * (CJl * Rb + CJ) * δ) ≤
        |N| * (Lmax : ℝ) * (2 ^ n * C * (CJl * Rb + CJ) * δ) := this
    _ = |N| * Lmax * 2 ^ n * C * (CJl * Rb + CJ) * δ := by ring

/-- Lipschitz bound for the buoyancy-jet torque `FtO_torqueJet` of piece `j`: for `δ`-close ring
data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_torqueJet_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_torqueJet B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_torqueJet B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨α, hα0, hα⟩ := reg_FtO_torqueJet_pkg_s_cyl_8_aux_scalar p.M n r₀ N Lmax
  obtain ⟨α', hα'0, hα'⟩ := reg_FtO_torqueJet_lip_s_cyl_8_aux_scalar_lip p.M n r₀ N Lmax
  obtain ⟨CJ, hCJ0, hCJ⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨CJl, hCJl0, hCJl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    refine ⟨Cs * (α * CJ * max R 0 + α' * (CJl * max R 0 + CJ) * β), by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hτ
    have hn0 : n ≤ n + (2 * p.M + 1) := by omega
    have hell : 0 < p.ell := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hr₀ : 0 < r₀ := lt_of_le_of_lt (mul_pos (by linarith [h₁.planar.γ_one]) hell).le
        h₁.planar.radii
    have hsub₁ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₁.toBackground D₁ t ⊆
        closedBall (0 : R2) (γ * p.ell) :=
      seedSupp_subset h₁.planar
    have hsub₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
        closedBall (0 : R2) (γ * p.ell) := by
      intro t ht; exact seedSupp_subset h₂.planar t (by rw [hI2]; exact ht)
    have hth₁_pkg : PresPkg (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) (Z₁ j).th :=
      hZ₁.th j le_rfl
    have hth₂_pkg : PresPkg (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₂ j).th :=
      hZ₂.th j le_rfl
    have hth₁_size : PresSize (Icc B₁.tIn τ) n β (Z₁ j).th :=
      reg_aux_presSize_order hn0 (hZs₁.th j le_rfl)
    have hth₂_size : PresSize (Icc B₁.tIn τ) n β (Z₂ j).th :=
      reg_aux_presSize_order hn0 (hZs₂.th j le_rfl)
    have hth_diff : PresDiff (Icc B₁.tIn τ) n βd (Z₁ j).th (Z₂ j).th :=
      reg_aux_presDiff_order hn0 (hZd.th j le_rfl)
    have hLeq : (Z₁ j).th.L = (Z₂ j).th.L := hth_diff.1
    have hX₁b : ∀ t ∈ Icc B₁.tIn τ, ‖D₁.Xt t‖ ≤ max R 0 :=
      fun t ht ↦ (h₁.planar.Xt_bd t ht).trans (le_max_left _ _)
    have hX₂c : ContinuousOn D₂.Xt (Icc B₁.tIn τ) := by
      have h1 := h₂.planar.Xt_cont; rw [hI2] at h1; exact h1
    have hX₂b : ∀ t ∈ Icc B₁.tIn τ, ‖D₂.Xt t‖ ≤ max R 0 := by
      intro t ht; exact (h₂.planar.Xt_bd t (by rw [hI2]; exact ht)).trans (le_max_left _ _)
    have hXd : ∀ t ∈ Icc B₁.tIn τ, ‖D₁.Xt t - D₂.Xt t‖ ≤ δ := fun t ht ↦ hcl.planar.Xt t ht
    have hJ₁ : SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ B₁.PMkappa p.M t x - B₁.kappaC t) :=
      (reg_bgJetsR_fam h₁ 0).2.2.1
    have hJ₂ : SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ B₂.PMkappa p.M t x - B₂.kappaC t) := by
      have h2 := (reg_bgJetsR_fam h₂ 0).2.2.1; rw [hI2] at h2; exact h2
    have hJ₁b : ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t x ↦ B₁.PMkappa p.M t x - B₁.kappaC t) t) ≤
        ENNReal.ofReal CJ := fun t ht ↦ (hCJ B₁ D₁ τ hτ h₁ 0 t ht).2.2.1
    have hJ₂b : ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n ((fun t x ↦ B₂.PMkappa p.M t x - B₂.kappaC t) t) ≤
        ENNReal.ofReal CJ := fun t ht ↦ (hCJ B₂ D₂ τ hT₂ h₂ 0 t (by rw [hI2]; exact ht)).2.2.1
    have hJd : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
        (fun x ↦ (fun t x ↦ B₁.PMkappa p.M t x - B₁.kappaC t) t x -
          (fun t x ↦ B₂.PMkappa p.M t x - B₂.kappaC t) t x) ≤
        ENNReal.ofReal (CJl * δ) :=
          fun t ht ↦ (hCJl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).2.2.1
    set PB₁ : Analysis.Pres := ⟨(Z₁ j).th.L, fun l q t x ↦
      -((B₁.PMkappa p.M t x - B₁.kappaC t) *
        ((Z₁ j).th.g l q t x * (N * l * pd 0 (D₁.X t) x)))⟩ with hPB₁
    set PB₂ : Analysis.Pres := ⟨(Z₂ j).th.L, fun l q t x ↦
      -((B₂.PMkappa p.M t x - B₂.kappaC t) *
        ((Z₂ j).th.g l q t x * (N * l * pd 0 (D₂.X t) x)))⟩ with hPB₂
    have hB₁pkg : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) PB₁ :=
      reg_FtO_torqueJet_pkg_s_cyl_8_aux_PBpkg D₁ h₁.planar.Xt_cont hJ₁ N hth₁_pkg
    have hB₂pkg : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) PB₂ :=
      reg_FtO_torqueJet_pkg_s_cyl_8_aux_PBpkg D₂ hX₂c hJ₂ N hth₂_pkg
    have hBdiff : PresDiff (Icc B₁.tIn τ) n
        (Cs * (α * CJ * max R 0 * βd + α' * (CJl * max R 0 + CJ) * δ * β)) PB₁ PB₂ := by
      refine ⟨hLeq, fun l q t ht ↦ ?_⟩
      by_cases hl : l ≤ (Z₁ j).th.L
      · have hlL : l ≤ Lmax := hl.trans (hZb.th j le_rfl)
        have hfam₁ := reg_FtO_torqueJet_pkg_s_cyl_8_aux_afam h₁.planar.Xt_cont hJ₁ N l
        have hfam₂ := reg_FtO_torqueJet_pkg_s_cyl_8_aux_afam hX₂c hJ₂ N l
        have hsz₁ := hα (Icc B₁.tIn τ) D₁ (max R 0) _ CJ h₁.planar.Xt_cont hX₁b hr₀ hJ₁
            hCJ0 hJ₁b l hlL
        have hsz₂ := hα (Icc B₁.tIn τ) D₂ (max R 0) _ CJ hX₂c hX₂b hr₀ hJ₂ hCJ0 hJ₂b l hlL
        have hszd := hα' (Icc B₁.tIn τ) D₁ D₂ (max R 0) δ _ _ CJ CJl hX₁b hXd hr₀ hδ hJ₁ hJ₂ hCJ0
            hCJl0 hJ₂b hJd l hlL
        have hS := hCs _ _ _ _ _ (Z₁ j).th (Z₂ j).th (α * CJ * max R 0)
            (α' * (CJl * max R 0 + CJ) * δ) β βd
          (by positivity) (by positivity) hβ hβd hsub₁ hsub₂ hfam₁ hfam₂ hsz₁ hsz₂ hszd
            hth₁_pkg hth₂_pkg
          hth₁_size hth₂_size hth_diff
        have he : (fun x ↦ PB₁.g l q t x - PB₂.g l q t x) = fun x ↦
            (Analysis.Pres.smulFun (fun t x ↦
              -(N * (l : ℝ)) * ((B₁.PMkappa p.M t x - B₁.kappaC t) * pd 0 (D₁.X t) x))
              (Z₁ j).th).g l q t x -
            (Analysis.Pres.smulFun (fun t x ↦
              -(N * (l : ℝ)) * ((B₂.PMkappa p.M t x - B₂.kappaC t) * pd 0 (D₂.X t) x))
              (Z₂ j).th).g l q t x := by
          funext x; simp only [PB₁, PB₂, Analysis.Pres.smulFun]; ring
        rw [he]
        refine (hS.2 l q t ht).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        ring
      · have hz₁ : ∀ x, (Z₁ j).th.g l q t x = 0 := fun x ↦ hth₁_pkg.clean l (not_le.1 hl) q t ht x
        have hz₂ : ∀ x, (Z₂ j).th.g l q t x = 0 := fun x ↦
          hth₂_pkg.clean l (hLeq ▸ not_le.1 hl) q t ht x
        have h0 : (fun x ↦ PB₁.g l q t x - PB₂.g l q t x) = fun _ ↦ 0 := by cas
        rw [h0, Analysis.cnorm_zero]; exact bot_le
    have hA₁ := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) (Z₁ j).th.L
    have hA₂ := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₂ j).th.L
    have hAd : PresDiff (Icc B₁.tIn τ) n 0 (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)
        (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) := by
      refine ⟨hLeq, fun l q s hs ↦ ?_⟩
      change Analysis.cnorm n (fun _ ↦ (0 : ℝ) - 0) ≤ _
      rw [sub_zero, Analysis.cnorm_zero]; exact bot_le
    have key : PresDiff (Icc B₁.tIn τ) n
        (0 + Cs * (α * CJ * max R 0 * βd + α' * (CJl * max R 0 + CJ) * δ * β))
        (requadPres (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₁)
        (requadPres (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₂) :=
      reg_requadPres_lip le_rfl (by positivity) hA₁ hB₁pkg hA₂ hB₂pkg hAd hBdiff
    have hle : 0 + Cs * (α * CJ * max R 0 * βd + α' * (CJl * max R 0 + CJ) * δ * β) ≤
        Cs * (α * CJ * max R 0 + α' * (CJl * max R 0 + CJ) * β) * (βd + δ) := by
      rw [zero_add]
      have h1 : α * CJ * max R 0 * βd ≤ α * CJ * max R 0 * (βd + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : α' * (CJl * max R 0 + CJ) * δ * β ≤ α' * (CJl * max R 0 + CJ) * β * (βd + δ) := by
        have : α' * (CJl * max R 0 + CJ) * δ * β = α' * (CJl * max R 0 + CJ) * β * δ := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 := add_le_add h1 h2
      calc Cs * (α * CJ * max R 0 * βd + α' * (CJl * max R 0 + CJ) * δ * β)
          ≤ Cs * (α * CJ * max R 0 * (βd + δ) + α' * (CJl * max R 0 + CJ) * β * (βd + δ)) :=
            mul_le_mul_of_nonneg_left h3 hCs0
        _ = _ := by ring
    exact reg_aux_presDiff_le key hle
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁
    exact absurd h₁.planar.radii hρr

/-- `-κ_c g N l (∂₀X(x) - ∂₀X(0))` is a smooth family when `g` is. -/
private theorem reg_FtO_torqueCurv_pkg_s_pot_9_aux_fam {M : ℕ} {I : Set ℝ} {D : Evolution.KinData M}
    (hX : ContinuousOn D.Xt I) {kc : ℝ → ℝ} (hkc : ContinuousOn kc I)
    {g : ℝ → R2 → ℝ} (hg : Evolution.SmoothFam I univ g) (N : ℝ) (l : ℕ) :
    Evolution.SmoothFam I univ (fun t x ↦
      -(kc t * (g t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) := by
  have hXf : Evolution.SmoothFam I univ (fun t x ↦ D.X t x) :=
    Evolution.smoothFam_polyEval I D.Xt hX
  have hdX : Evolution.SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x) :=
    smoothFam_localOp_aux_pd isOpen_univ hXf 0
  have hdX0 : ContinuousOn (fun t ↦ pd 0 (D.X t) 0) I := hdX.continuousOn_eval [] (mem_univ 0)
  have h1 : Evolution.SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x - pd 0 (D.X t) 0) :=
    Evolution.smoothFam_sub isOpen_univ hdX (Evolution.smoothFam_const univ hdX0)
  have h2 : Evolution.SmoothFam I univ (fun (t : ℝ) (_ : R2) ↦ -(kc t * (N * l))) :=
    Evolution.smoothFam_const univ ((hkc.mul continuousOn_const).neg)
  have h3 := Evolution.smoothFam_mul isOpen_univ h2 (Evolution.smoothFam_mul isOpen_univ hg h1)
  have he : (fun t x ↦ -(kc t * (g t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))) =
      fun t x ↦ -(kc t * (N * l)) * (g t x * (pd 0 (D.X t) x - pd 0 (D.X t) 0)) := by grind
  rw [he]; exact h3

/-- The phase-curvature torque `FtO_torqueCurv` of piece `j` stays in the regularity package
`PresPkg`: smooth coefficients supported in the seed support, when the pieces are. -/
theorem reg_FtO_torqueCurv_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_torqueCurv B κc D N Z j) := by
  have hth : Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th :=
    hZ.th j le_rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hkc, -, -⟩ := reg_bgJetsR_fam h 0
  set PB : Analysis.Pres := ⟨(Z j).th.L, fun l q t x ↦
    -(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))⟩ with hPB
  have hB : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) PB := by
    refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
    · exact reg_FtO_torqueCurv_pkg_s_pot_9_aux_fam h.planar.Xt_cont hkc (hth.fam l q) N l
    · refine subset_trans ?_ (hth.supp l q s hs)
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
      by_contra hy
      apply hx
      have h0 : (Z j).th.g l q s x = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [PB, h0]
    · have h0 : (Z j).th.g l q s x = 0 := hth.clean l hl q s hs x
      simp [PB, h0]
  have hA := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th.L
  have key : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Evolution.requadPres (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB) :=
        Evolution.reg_requadPres_pkg rfl hA hB
  exact key

/-- The multiplier `-(κ_c N l)(∂₀X(x) - ∂₀X(0))` of the curvature torque is a smooth family with
`C^n` bound `α Kb Rb` on the disc of radius `r₀`. -/
private theorem reg_FtO_torqueCurv_size_s_pot_9_aux_scalar (M n : ℕ) (r₀ N : ℝ) (Lmax : ℕ) :
    ∃ α : ℝ, 0 ≤ α ∧
    ∀ (I : Set ℝ) (D : Evolution.KinData M) (Rb : ℝ) (kc : ℝ → ℝ) (Kb : ℝ), ContinuousOn D.Xt I →
    (∀ t ∈ I, ‖D.Xt t‖ ≤ Rb) → 0 < r₀ →
      ContinuousOn kc I → (∀ t ∈ I, |kc t| ≤ Kb) →
      ∀ l : ℕ, l ≤ Lmax →
      Evolution.SmoothFam I univ (fun t x ↦ -(kc t * (N * l)) * (pd 0 (D.X t) x - pd 0 (D.X t) 0)) ∧
      ∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r₀) n
        (fun x ↦ -(kc t * (N * l)) * (pd 0 (D.X t) x - pd 0 (D.X t) 0)) ≤
          ENNReal.ofReal (α * Kb * Rb) := by
  obtain ⟨C, hC0, hC⟩ := reg_FtOm_torqueCurv_size_aux_dX M n r₀
  refine ⟨|N| * Lmax * (C + C), by positivity,
      fun I D Rb kc Kb hXc hXb hr₀ hkc hkb l hl ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · have hXf : Evolution.SmoothFam I univ (fun t x ↦ D.X t x) :=
      Evolution.smoothFam_polyEval I D.Xt hXc
    have hdX : Evolution.SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x) :=
      smoothFam_localOp_aux_pd isOpen_univ hXf 0
    have hdX0 : ContinuousOn (fun t ↦ pd 0 (D.X t) 0) I := hdX.continuousOn_eval [] (mem_univ 0)
    have h1 : Evolution.SmoothFam I univ (fun t x ↦ pd 0 (D.X t) x - pd 0 (D.X t) 0) :=
      Evolution.smoothFam_sub isOpen_univ hdX (Evolution.smoothFam_const univ hdX0)
    have h2 : Evolution.SmoothFam I univ (fun (t : ℝ) (_ : R2) ↦ -(kc t * (N * l))) :=
      Evolution.smoothFam_const univ ((hkc.mul continuousOn_const).neg)
    exact Evolution.smoothFam_mul isOpen_univ h2 h1
  · obtain ⟨hsm, hsz, habs⟩ := hC D t Rb (hXb t ht) hr₀
    have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hXb t ht)
    have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hkb t ht)
    have hsub : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ pd 0 (D.X t) x - pd 0 (D.X t) 0) ≤
        ENNReal.ofReal (C * Rb + C * Rb) :=
      Evolution.cnormOn_sub_le isOpen_ball hsm.contDiffOn contDiffOn_const (by positivity)
        (by positivity) hsz
        ((Evolution.cnormOn_const_le _ n _).trans (ENNReal.ofReal_le_ofReal habs))
    refine (Evolution.cnormOn_const_mul_le _ hsub).trans
        (ENNReal.ofReal_le_ofReal ?_)
    have hl' : (l : ℝ) ≤ Lmax := by exact_mod_cast hl
    rw [abs_neg, abs_mul, abs_mul, Nat.abs_cast]
    have hk := hkb t ht
    have : |kc t| * (|N| * l) * (C * Rb + C * Rb) ≤ Kb * (|N| * Lmax) * (C * Rb + C * Rb) := by
      apply mul_le_mul _ le_rfl (by positivity) (by positivity)
      exact mul_le_mul hk (mul_le_mul_of_nonneg_left hl' (abs_nonneg _)) (by positivity) hKb0
    nlinarith [this]

/-- Size bound for the phase-curvature torque `FtO_torqueCurv` of piece `j`: its coefficients have
`C^n` size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_torqueCurv_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_torqueCurv B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨α, hα0, hα⟩ := reg_FtO_torqueCurv_size_s_pot_9_aux_scalar p.M n r₀ N Lmax
  obtain ⟨Cbg, hCbg0, hbg⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ 0
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := Evolution.reg_smulFun_size n (γ * p.ell) r₀ hρr
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    refine ⟨0 + Cs * (α * Cbg * max R 0) * β, by positivity, ?_⟩
    intro B D τ hτ h Z hZ hZb hZs
    have hp := h.planar
    have hell : 0 < p.ell := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hr₀ : 0 < r₀ := lt_of_le_of_lt (mul_pos (by linarith [hp.γ_one]) hell).le hp.radii
    have hth_pkg : Evolution.PresPkg (Icc B.tIn τ)
        (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th :=
      hZ.th j le_rfl
    have hth_size : Evolution.PresSize (Icc B.tIn τ) n β (Z j).th :=
      reg_aux_presSize_order (by omega) (hZs.th j le_rfl)
    have hsub := Evolution.seedSupp_subset hp
    have hXb : ∀ t ∈ Icc B.tIn τ, ‖D.Xt t‖ ≤ max R 0 :=
      fun t ht ↦ (hp.Xt_bd t ht).trans (le_max_left _ _)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hkc, -, -⟩ := reg_bgJetsR_fam h 0
    have hkb : ∀ t ∈ Icc B.tIn τ, |B.kappaC t| ≤ Cbg := fun t ht ↦
      (hbg B D τ hτ h 0 t ht).2.2.2.2.2.2.2.2.2.2.1
    set PB : Analysis.Pres := ⟨(Z j).th.L, fun l q t x ↦
      -(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))⟩ with hPB
    have hBpkg : Evolution.PresPkg (Icc B.tIn τ)
        (Evolution.Raw.seedSupp Pr p B.toBackground D) PB := by
      refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
      · exact reg_FtO_torqueCurv_pkg_s_pot_9_aux_fam hp.Xt_cont hkc (hth_pkg.fam l q) N l
      · refine subset_trans ?_ (hth_pkg.supp l q s hs)
        refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
        by_contra hy
        apply hx
        have h0 : (Z j).th.g l q s x = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [PB, h0]
      · have h0 : (Z j).th.g l q s x = 0 := hth_pkg.clean l hl q s hs x
        simp [PB, h0]
    have hBsize : Evolution.PresSize (Icc B.tIn τ) n (Cs * (α * Cbg * max R 0) * β) PB := by
      intro l q t ht
      by_cases hl : l ≤ (Z j).th.L
      · have hlL : l ≤ Lmax := hl.trans (hZb.th j le_rfl)
        obtain ⟨hfam, hsz⟩ := hα (Icc B.tIn τ) D (max R 0) B.kappaC Cbg hp.Xt_cont hXb
            hr₀ hkc hkb l hlL
        have hS := hCs _ _ _ (Z j).th (α * Cbg * max R 0) β (by positivity) hβ hsub hfam hsz
            hth_pkg hth_size
          l q t ht
        have he : PB.g l q t = (Analysis.Pres.smulFun
            (fun t x ↦ -(B.kappaC t * (N * l)) * (pd 0 (D.X t) x - pd 0 (D.X t) 0))
              (Z j).th).g l q t := by
          funext x; simp only [PB, Analysis.Pres.smulFun]; ring
        rw [he]; exact hS
      · have h0 : PB.g l q t = fun _ ↦ 0 := by
          funext x
          have hz : (Z j).th.g l q t x = 0 := hth_pkg.clean l (not_le.1 hl) q t ht x
          simp [PB, hz]
        rw [h0, Analysis.cnorm_zero]; exact bot_le
    obtain ⟨hApkg, hAsize⟩ :=
      reg_FtOm_torqueCurv_size_aux_zeroL (Icc B.tIn τ)
        (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th.L n
    have key : Evolution.PresSize (Icc B.tIn τ) n (0 + Cs * (α * Cbg * max R 0) * β)
        (Evolution.requadPres (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB) :=
      Evolution.reg_requadPres_size le_rfl (by positivity) hApkg hBpkg hAsize hBsize
    exact key
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ hτ h
    exact absurd h.planar.radii hρr

/-- Lipschitz bound for the phase-curvature torque `FtO_torqueCurv` of piece `j`: for `δ`-close ring
data and pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_FtO_torqueCurv_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ))
        (Raw.Def46r.FtO_torqueCurv B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_torqueCurv B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨α, hα0, hα⟩ := reg_FtO_torqueCurv_size_s_pot_9_aux_scalar p.M n r₀ N Lmax
  obtain ⟨Cbg, hCbg0, hbg⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ 0
  obtain ⟨Cbl, hCbl0, hbl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ 0
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := Evolution.reg_smulFun_lip n (γ * p.ell) r₀ hρr
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    refine ⟨Cs * (α * Cbg * max R 0 + (α * Cbl * max R 0 + α * Cbg) * β), by positivity, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
    have hp₁ := h₁.planar
    have hp₂ := h₂.planar
    have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
    have hn0 : n ≤ n + (2 * p.M + 1) := by omega
    have hell : 0 < p.ell := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hr₀ : 0 < r₀ := lt_of_le_of_lt (mul_pos (by linarith [hp₁.γ_one]) hell).le hp₁.radii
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
    have hth₁_size : Evolution.PresSize (Icc B₁.tIn τ) n β (Z₁ j).th :=
      reg_aux_presSize_order hn0 (hZs₁.th j le_rfl)
    have hth₂_size : Evolution.PresSize (Icc B₁.tIn τ) n β (Z₂ j).th :=
      reg_aux_presSize_order hn0 (hZs₂.th j le_rfl)
    have hth_diff : Evolution.PresDiff (Icc B₁.tIn τ) n βd (Z₁ j).th (Z₂ j).th :=
      reg_aux_presDiff_order hn0 (hZd.th j le_rfl)
    have hLeq : (Z₁ j).th.L = (Z₂ j).th.L := hth_diff.1
    have hX₁b : ∀ t ∈ Icc B₁.tIn τ, ‖D₁.Xt t‖ ≤ max R 0 :=
      fun t ht ↦ (hp₁.Xt_bd t ht).trans (le_max_left _ _)
    have hX₂c : ContinuousOn D₂.Xt (Icc B₁.tIn τ) := by
      have h1 := hp₂.Xt_cont; rw [show B₂.toBackground.tIn = B₂.tIn from rfl, hI2] at h1; exact h1
    have hX₂b : ∀ t ∈ Icc B₁.tIn τ, ‖D₂.Xt t‖ ≤ max R 0 := by
      intro t ht; exact (hp₂.Xt_bd t
          (by rw [show B₂.toBackground.tIn = B₂.tIn from rfl, hI2]; exact ht)).trans
          (le_max_left _ _)
    set D₁₂ : Evolution.KinData p.M := ⟨fun s ↦ D₁.Xt s - D₂.Xt s, D₁.Phi, D₁.Rhat⟩ with hD₁₂
    have hX₁₂c : ContinuousOn D₁₂.Xt (Icc B₁.tIn τ) := hp₁.Xt_cont.sub hX₂c
    have hX₁₂b : ∀ t ∈ Icc B₁.tIn τ, ‖D₁₂.Xt t‖ ≤ δ := fun t ht ↦ hcl.planar.Xt t ht
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hkc₁, -, -⟩ := reg_bgJetsR_fam h₁ 0
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hkc₂', -, -⟩ := reg_bgJetsR_fam h₂ 0
    have hkc₂ : ContinuousOn B₂.kappaC (Icc B₁.tIn τ) := by rw [← hI2]; exact hkc₂'
    have hkb₁ : ∀ t ∈ Icc B₁.tIn τ, |B₁.kappaC t| ≤ Cbg := fun t ht ↦
      (hbg B₁ D₁ τ hτ h₁ 0 t ht).2.2.2.2.2.2.2.2.2.2.1
    have hkb₂ : ∀ t ∈ Icc B₁.tIn τ, |B₂.kappaC t| ≤ Cbg := fun t ht ↦
      (hbg B₂ D₂ τ (by rw [← htIn]; exact hτ) h₂ 0 t (by rw [hI2]; exact ht)).2.2.2.2.2.2.2.2.2.2.1
    have hkd : ∀ t ∈ Icc B₁.tIn τ, |B₁.kappaC t - B₂.kappaC t| ≤ Cbl * δ := fun t ht ↦
      (hbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).2.2.2.2.2.2.2.2.2.2.1
    have hkdc : ContinuousOn (fun t ↦ B₁.kappaC t - B₂.kappaC t) (Icc B₁.tIn τ) := hkc₁.sub hkc₂
    set PB₁ : Analysis.Pres := ⟨(Z₁ j).th.L, fun l q t x ↦
      -(B₁.kappaC t * ((Z₁ j).th.g l q t x *
        (N * l * (pd 0 (D₁.X t) x - pd 0 (D₁.X t) 0))))⟩ with hPB₁
    set PB₂ : Analysis.Pres := ⟨(Z₂ j).th.L, fun l q t x ↦
      -(B₂.kappaC t * ((Z₂ j).th.g l q t x *
        (N * l * (pd 0 (D₂.X t) x - pd 0 (D₂.X t) 0))))⟩ with hPB₂
    have hBpkg : ∀ (D : Evolution.KinData p.M) (kc : ℝ → ℝ) (Q : Analysis.Pres) (K : ℝ → Set R2),
        ContinuousOn D.Xt (Icc B₁.tIn τ) →
        ContinuousOn kc (Icc B₁.tIn τ) → Evolution.PresPkg (Icc B₁.tIn τ) K Q →
        Evolution.PresPkg (Icc B₁.tIn τ) K (⟨Q.L, fun l q t x ↦
          -(kc t *
            (Q.g l q t x * (N * l * (pd 0 (D.X t) x - pd 0 (D.X t) 0))))⟩ : Analysis.Pres) := by
      intro D kc Q K hXc hkc hQ
      refine ⟨fun l q ↦ ?_, fun l q s hs ↦ ?_, fun l hl q s hs x ↦ ?_⟩
      · exact reg_FtO_torqueCurv_pkg_s_pot_9_aux_fam hXc hkc (hQ.fam l q) N l
      · refine subset_trans ?_ (hQ.supp l q s hs)
        refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
        by_contra hy
        apply hx
        have h0 : Q.g l q s x = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [h0]
      · have h0 : Q.g l q s x = 0 := hQ.clean l hl q s hs x
        simp [h0]
    have hB₁pkg : Evolution.PresPkg (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) PB₁ :=
      hBpkg D₁ B₁.kappaC (Z₁ j).th _ hp₁.Xt_cont hkc₁ hth₁_pkg
    have hB₂pkg : Evolution.PresPkg (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) PB₂ :=
      hBpkg D₂ B₂.kappaC (Z₂ j).th _ hX₂c hkc₂ hth₂_pkg
    have hBdiff : Evolution.PresDiff (Icc B₁.tIn τ) n
        (Cs * ((α * Cbg * max R 0) * βd + ((α * Cbl * max R 0 + α * Cbg) * δ) * β)) PB₁ PB₂ := by
      refine ⟨hLeq, fun l q t ht ↦ ?_⟩
      by_cases hl : l ≤ (Z₁ j).th.L
      · have hlL : l ≤ Lmax := hl.trans (hZb.th j le_rfl)
        obtain ⟨hfam₁, hsz₁⟩ := hα (Icc B₁.tIn τ) D₁ (max R 0) B₁.kappaC Cbg hp₁.Xt_cont hX₁b hr₀
            hkc₁ hkb₁ l hlL
        obtain ⟨hfam₂, hsz₂⟩ := hα (Icc B₁.tIn τ) D₂ (max R 0) B₂.kappaC Cbg hX₂c hX₂b hr₀
            hkc₂ hkb₂ l hlL
        obtain ⟨hfamA, hszA⟩ := hα (Icc B₁.tIn τ) D₁ (max R 0) (fun t ↦
            B₁.kappaC t - B₂.kappaC t) (Cbl * δ)
          hp₁.Xt_cont hX₁b hr₀ hkdc hkd l hlL
        obtain ⟨hfamB, hszB⟩ := hα (Icc B₁.tIn τ) D₁₂ δ B₂.kappaC Cbg hX₁₂c hX₁₂b hr₀
            hkc₂ hkb₂ l hlL
        have hS := hCs _ _ _ _ _ (Z₁ j).th (Z₂ j).th (α * Cbg * max R 0)
            ((α * Cbl * max R 0 + α * Cbg) * δ) β βd
          (by positivity) (by positivity) hβ hβd hsub₁ hsub₂ hfam₁ hfam₂ hsz₁ hsz₂ (fun s hs ↦ ?_)
            hth₁_pkg hth₂_pkg
          hth₁_size hth₂_size hth_diff
        · have he : (fun x ↦ PB₁.g l q t x - PB₂.g l q t x) = fun x ↦
              (Analysis.Pres.smulFun (fun t x ↦
                -(B₁.kappaC t * (N * l)) * (pd 0 (D₁.X t) x - pd 0 (D₁.X t) 0))
                (Z₁ j).th).g l q t x -
              (Analysis.Pres.smulFun (fun t x ↦
                -(B₂.kappaC t * (N * l)) * (pd 0 (D₂.X t) x - pd 0 (D₂.X t) 0))
                (Z₂ j).th).g l q t x := by
            funext x; simp only [PB₁, PB₂, Analysis.Pres.smulFun]; ring
          rw [he]; exact hS.2 l q t ht
        · have he : EqOn (fun x ↦ -(B₁.kappaC s * (N * l)) * (pd 0 (D₁.X s) x - pd 0 (D₁.X s) 0) -
                -(B₂.kappaC s * (N * l)) * (pd 0 (D₂.X s) x - pd 0 (D₂.X s) 0))
              (fun x ↦ -((B₁.kappaC s - B₂.kappaC s) * (N * l)) *
                (pd 0 (D₁.X s) x - pd 0 (D₁.X s) 0) +
                -(B₂.kappaC s * (N * l)) * (pd 0 (D₁₂.X s) x - pd 0 (D₁₂.X s) 0)) (ball
                  (0 : R2) r₀) := by
            intro x _
            simp only [hD₁₂, ← Evolution.reg_FtOm_torqueCurv_lip_aux_pd_sub D₁ D₂ s]
            ring
          rw [Evolution.cnormOn_congr isOpen_ball he n]
          have hA := hszA s hs
          have hB := hszB s hs
          refine (Evolution.cnormOn_add_le isOpen_ball ((hfamA.smooth s hs).mono (subset_univ _))
              ((hfamB.smooth s hs).mono (subset_univ _))
            (by positivity) (by positivity) hA hB).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          ring
      · have hz₁ : ∀ x, (Z₁ j).th.g l q t x = 0 := fun x ↦ hth₁_pkg.clean l (not_le.1 hl) q t ht x
        have hz₂ : ∀ x, (Z₂ j).th.g l q t x = 0 := fun x ↦
          hth₂_pkg.clean l (hLeq ▸ not_le.1 hl) q t ht x
        have h0 : (fun x ↦ PB₁.g l q t x - PB₂.g l q t x) = fun _ ↦ 0 := by cas
        rw [h0, Analysis.cnorm_zero]; exact bot_le
    obtain ⟨hA₁, hA₂, hAd⟩ :=
      reg_FtOm_torqueCurv_lip_aux_zeroL (Icc B₁.tIn τ)
        (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₁ j).th.L (Z₂ j).th.L n hLeq
    have key : Evolution.PresDiff (Icc B₁.tIn τ) n
        (0 + Cs * ((α * Cbg * max R 0) * βd + ((α * Cbl * max R 0 + α * Cbg) * δ) * β))
        (Evolution.requadPres (⟨(Z₁ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₁)
        (Evolution.requadPres (⟨(Z₂ j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres) PB₂) :=
      Evolution.reg_requadPres_lip le_rfl (by positivity) hA₁ hB₁pkg hA₂ hB₂pkg hAd hBdiff
    have hle : 0 + Cs * ((α * Cbg * max R 0) * βd + ((α * Cbl * max R 0 + α * Cbg) * δ) * β) ≤
        Cs * (α * Cbg * max R 0 + (α * Cbl * max R 0 + α * Cbg) * β) * (βd + δ) := by
      rw [zero_add, mul_assoc Cs, show (α * Cbl * max R 0 + α * Cbg) * δ * β =
          ((α * Cbl * max R 0 + α * Cbg) * β) * δ by ring]
      exact mul_le_mul_of_nonneg_left
        (Evolution.reg_FtOm_transport_lip_aux_arith (by positivity) (by positivity) hβd hδ) hCs0
    exact Evolution.reg_aux_presDiff_le key hle
  · refine ⟨0, le_rfl, ?_⟩
    intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁
    exact absurd h₁.planar.radii hρr

/-- Size bound for the envelope torque `FtO_torqueEnv` of piece `j`: its coefficients have `C^n`
size at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_FtO_torqueEnv_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_torqueEnv B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨Cbg, hCbg0, hbg⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  by_cases hρr : γ * p.ell < r₀
  · obtain ⟨Cs, hCs0, hCs⟩ := Evolution.reg_smulFun_size n (γ * p.ell) r₀ hρr
    refine ⟨Cs * Cbg * β + 0, by positivity, ?_⟩
    intro B D τ hτ h Z hZ hZb hZs
    have hp := h.planar
    have hth_pkg : Evolution.PresPkg (Icc B.tIn τ)
        (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th :=
      hZ.th j le_rfl
    have hth_size : Evolution.PresSize (Icc B.tIn τ) (n + 1) β (Z j).th :=
      reg_aux_presSize_order (by omega) (hZs.th j le_rfl)
    have hsub := Evolution.seedSupp_subset hp
    obtain ⟨-, -, -, hκ, -⟩ := reg_bgJetsR_fam h 0
    have hκb : ∀ t ∈ Icc B.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B.PMkappa p.M t x) ≤
        ENNReal.ofReal Cbg :=
      fun t ht ↦ (hbg B D τ hτ h 0 t ht).2.2.2.1
    have hApkg : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (Analysis.Pres.neg (Analysis.Pres.smulFun (fun t x ↦ B.PMkappa p.M t x)
          (Layer.presGradCoeff 0 (Z j).th))) :=
      Evolution.reg_neg_pkg (Evolution.reg_smulFun_pkg hκ
        (Evolution.reg_presGradCoeff_pkg hth_pkg 0))
    have hAsize : Evolution.PresSize (Icc B.tIn τ) n (Cs * Cbg * β)
        (Analysis.Pres.neg (Analysis.Pres.smulFun (fun t x ↦ B.PMkappa p.M t x)
          (Layer.presGradCoeff 0 (Z j).th))) :=
      Evolution.reg_neg_size (hCs _ _ _ _ Cbg β hCbg0 hβ hsub hκ hκb
        (Evolution.reg_presGradCoeff_pkg hth_pkg 0)
        (Evolution.reg_presGradCoeff_size hth_size 0))
    obtain ⟨hBpkg, hBsize⟩ :=
      reg_FtOm_torqueCurv_size_aux_zeroL (Icc B.tIn τ)
          (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th.L n
    have key : Evolution.PresSize (Icc B.tIn τ) n (Cs * Cbg * β + 0)
        (Evolution.requadPres (Analysis.Pres.neg
          (Analysis.Pres.smulFun (fun t x ↦ B.PMkappa p.M t x) (Layer.presGradCoeff 0 (Z j).th)))
          (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)) :=
      Evolution.reg_requadPres_size (by positivity) le_rfl hApkg hBpkg hAsize hBsize
    exact key
  · refine ⟨0, le_rfl, ?_⟩
    intro B D τ hτ h
    exact absurd h.planar.radii hρr

end Evolution
end Ring
end EulerBlowup
