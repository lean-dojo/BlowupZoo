/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

public import EulerBlowup.Evolution.RecipeRegR.SwirlForce
import EulerBlowup.Evolution.RecipeRegR.VorticityForce

/-!
# Regularity of the force terms

We define `PresVDiff`, two presentations that agree up to time `s` and then drift apart at rate `β`,
and `LevelsVDiff` for families of pieces. We bound the number of harmonics of every swirl and
vorticity force term in terms of the harmonic range of the pieces, and show that the terms stay in
the regularity package `PresPkg` with size and Lipschitz bounds. Collected into the whole passed-on
error `Ft`, this gives `reg_Ft_pkg`, `reg_Ft_size` and `reg_Ft_lip`, and the next Duhamel piece is
packaged and bounded (`reg_nextPiece_pkg`, `reg_nextPiece_size`).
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

/-- Two presentations with the same harmonic range whose coefficients differ in `C^n` by at most
`β (t - s)⁺` on `[tIn, τ]`: equal up to time `s`, then drifting apart at rate `β`. -/
@[expose] def PresVDiff (tIn τ s : ℝ) (n : ℕ) (β : ℝ) (P₁ P₂ : Analysis.Pres) : Prop :=
  P₁.L = P₂.L ∧ ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc tIn τ,
    Analysis.cnorm n (fun x ↦ P₁.g l q t x - P₂.g l q t x) ≤ ENNReal.ofReal (β * max (t - s) 0)

/-- The pieces up to `j` of two families differ in the sense of `PresVDiff`, for swirl and
vorticity. -/
structure LevelsVDiff (tIn τ s : ℝ) (n : ℕ) (β : ℝ) (Z₁ Z₂ : ℕ → Layer.Pres2) (j : ℕ) : Prop where
  /-- The swirl parts differ in the sense of `PresVDiff`. -/
  th : ∀ i : ℕ, i ≤ j → PresVDiff tIn τ s n β (Z₁ i).th (Z₂ i).th
  /-- The vorticity parts differ in the sense of `PresVDiff`. -/
  om : ∀ i : ℕ, i ≤ j → PresVDiff tIn τ s n β (Z₁ i).om (Z₂ i).om

/-- Harmonic range of the quadratic swirl term `FtG_quad`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtG_quad_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtG_quad B κc D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_band_aux_sumTo hZ j le_rfl
  have h2 := reg_band_aux_sumTo hZ (j - 1) (Nat.sub_le j 1)
  have h3 := hZ.th j le_rfl
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46r.FtG_quad, Raw.Def46r.quadG, Analysis.Pres.Ppos, Analysis.Pres.add,
      Analysis.Pres.dot, Analysis.Pres.mul,
    Layer.vMpres, presGrad]
  omega

/-- Harmonic range of the Taylor swirl term `FtG_taylor`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtG_taylor_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtG_taylor B κc D N Z j).L ≤ 2 * Lmax := by
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46r.FtG_taylor, Analysis.Pres.add, Analysis.Pres.smulFun, Layer.vMpres]
  omega

/-- Harmonic range of the frozen swirl term `FtG_frozen`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtG_frozen_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtG_frozen B κc D N Z j).L ≤ 2 * Lmax := by
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46r.FtG_frozen, Analysis.Pres.add, Analysis.Pres.smulFun, Analysis.Pres.neg,
      Layer.wMpres, Layer.vMpres, uFrPres]
  omega

/-- Harmonic range of the transport swirl term `FtG_transport`: its number of harmonics is bounded
in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtG_transport_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtG_transport B κc D N Z j).L ≤ 2 * Lmax := by
  exact Evolution.reg_FtTh_transport_band (p := p) B.toBackground hZ

/-- The quadratic vorticity term `FtO_quad` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_quad_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_quad B κc D N Z j) := by
  have hS : ∀ m : ℕ, m ≤ j →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (sumTo Z m).th ∧
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (sumTo Z m).om :=
    fun m hm ↦ reg_sumTo_pkg Z m (fun i hi ↦ ⟨hZ.th (i + 1) (by omega), hZ.om (i + 1) (by omega)⟩)
  have hom : Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).om :=
    hZ.om j le_rfl
  exact reg_Ppos_pkg (reg_add_pkg
    (reg_dot_pkg (fun m ↦ reg_vMpres_pkg h N _ hom m)
      (fun m ↦ reg_presGrad_pkg h.planar N m _ (reg_omToTrig_pkg (hS j le_rfl).2)))
    (reg_dot_pkg (fun m ↦ reg_vMpres_pkg h N _ (hS (j - 1) (Nat.sub_le j 1)).2 m)
      (fun m ↦ reg_presGrad_pkg h.planar N m _ (reg_omToTrig_pkg hom))))

/-- Harmonic range of the quadratic vorticity term `FtO_quad`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_quad_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_quad B κc D N Z j).L ≤ 2 * Lmax := by
  obtain ⟨_, hSj⟩ := reg_band_aux_sumTo hZ j le_rfl
  obtain ⟨_, hSj1⟩ := reg_band_aux_sumTo hZ (j - 1) (Nat.sub_le j 1)
  have hj := hZ.om j le_rfl
  simp only [Raw.Def46r.FtO_quad, Raw.Def46r.quadO, Analysis.Pres.Ppos, Analysis.Pres.add,
      Analysis.Pres.dot, Analysis.Pres.mul,
    Layer.vMpres, presGrad, omToTrig]
  omega

/-- The quadratic stretching term `FtO_stretchQuad` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_stretchQuad_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_stretchQuad B κc D N Z j) := by
  have hS : ∀ m : ℕ, m ≤ j →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (sumTo Z m).th ∧
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (sumTo Z m).om :=
    fun m hm ↦ reg_sumTo_pkg Z m (fun i hi ↦ ⟨hZ.th (i + 1) (by omega), hZ.om (i + 1) (by omega)⟩)
  have hom : Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).om :=
    hZ.om j le_rfl
  obtain ⟨hinv, -⟩ := reg_bgJetsR_fam h 0
  exact reg_Ppos_pkg (reg_smulFun_pkg hinv (reg_add_pkg
    (reg_mul_pkg (reg_vMpres_pkg h N _ hom 1) (reg_omToTrig_pkg (hS j le_rfl).2))
    (reg_mul_pkg (reg_vMpres_pkg h N _ (hS (j - 1) (Nat.sub_le j 1)).2 1) (reg_omToTrig_pkg hom))))

/-- Harmonic range of the quadratic stretching term `FtO_stretchQuad`: its number of harmonics is
bounded in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_stretchQuad_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_stretchQuad B κc D N Z j).L ≤ 2 * Lmax := by
  obtain ⟨_, hSj⟩ := reg_band_aux_sumTo hZ j le_rfl
  obtain ⟨_, hSj1⟩ := reg_band_aux_sumTo hZ (j - 1) (Nat.sub_le j 1)
  have hj := hZ.om j le_rfl
  simp only [Raw.Def46r.FtO_stretchQuad, Raw.Def46r.stretchQuadO, Analysis.Pres.Ppos,
      Analysis.Pres.smulFun, Analysis.Pres.add,
    Analysis.Pres.mul, Layer.vMpres, omToTrig]
  omega

/-- Size bound for the quadratic stretching term `FtO_stretchQuad`: its coefficients have `C^n` size
at most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtO_stretchQuad_size (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_stretchQuad B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  have hU := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  obtain ⟨Cm, hCm0, hCm⟩ := reg_mul_size n Lmax
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l with hCu
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  set βI : ℝ := ((j : ℝ) + 1) * β with hβI
  have hβI0 : 0 ≤ βI := by positivity
  have hββI : β ≤ βI := by nlinarith
  have hjβI : ((j - 1 : ℕ) : ℝ) * β ≤ βI := by
    apply mul_le_mul_of_nonneg_right _ hβ
    have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    linarith
  have hjβI' : (j : ℝ) * β ≤ βI := by linarith
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ hτ h ↦ absurd h.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  refine ⟨Cs * Cb * (Cm * (Cu * βI) * βI + Cm * (Cu * βI) * βI), by positivity, ?_⟩
  intro B D τ hτ h Z hZ hZb hZs
  set I := Icc B.tIn τ with hI
  set K := Evolution.Raw.seedSupp Pr p B.toBackground D with hK
  have hn0 : n ≤ n + (2 * p.M + 1) := by omega
  have hom_pkg : PresPkg I K (Z j).om := hZ.om j le_rfl
  have hom_L : (Z j).om.L ≤ Lmax := hZb.om j le_rfl
  have hom_size : PresSize I (n + 2 * p.M + 1) βI (Z j).om := by
    have h1 := reg_aux_presSize_le (hZs.om j le_rfl) hββI
    rwa [← Nat.add_assoc] at h1
  have hS_pkg : ∀ m : ℕ, m ≤ j → PresPkg I K (sumTo Z m).th ∧
      PresPkg I K (sumTo Z m).om :=
    fun m hm ↦ reg_sumTo_pkg Z m (reg_aux_sumTo_hyp hZ hm)
  have hS_size : ∀ m : ℕ, m ≤ j →
      PresSize I (n + (2 * p.M + 1)) (m * β) (sumTo Z m).om :=
    fun m hm ↦ (reg_sumTo_size hβ Z m (reg_aux_sumTo_hyp hZ hm) (reg_aux_sumTo_hypS hZs hm)).2
  have hSj1_pkg : PresPkg I K (sumTo Z (j - 1)).om := (hS_pkg (j - 1) (Nat.sub_le j 1)).2
  have hSj1_L : (sumTo Z (j - 1)).om.L ≤ Lmax :=
    (reg_band_aux_sumTo hZb (j - 1) (Nat.sub_le j 1)).2
  have hSj1_size : PresSize I (n + 2 * p.M + 1) βI (sumTo Z (j - 1)).om := by
    have h1 := reg_aux_presSize_le (hS_size (j - 1) (Nat.sub_le j 1)) hjβI
    rwa [← Nat.add_assoc] at h1
  have hSj_pkg : PresPkg I K (omToTrig (sumTo Z j).om) :=
    reg_omToTrig_pkg (hS_pkg j le_rfl).2
  have hSj_L : (omToTrig (sumTo Z j).om).L ≤ Lmax := (reg_band_aux_sumTo hZb j le_rfl).2
  have hSj_size : PresSize I n βI (omToTrig (sumTo Z j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn0 (reg_aux_presSize_le (hS_size j le_rfl) hjβI'))
  have homT_pkg : PresPkg I K (omToTrig (Z j).om) := reg_omToTrig_pkg hom_pkg
  have homT_L : (omToTrig (Z j).om).L ≤ Lmax := hom_L
  have homT_size : PresSize I n βI (omToTrig (Z j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn0 (reg_aux_presSize_le (hZs.om j le_rfl) hββI))
  have hUsize : ∀ (P : Analysis.Pres), PresPkg I K P → P.L ≤ Lmax →
      PresSize I (n + 2 * p.M + 1) βI P →
      PresSize I n (Cu * βI) (Layer.vMpres g B.xc p.M D.X N P 1) := by
    intro P hP hPL hPs
    exact reg_FtOm_quad_size_aux_bands (reg_vMpres_pkg h N P hP 1) hPL Cf hCf0 βI hβI0
      (fun l hl q s hs ↦ hCf l B D τ hτ h P βI hβI0 hP hPs 1 q s hs)
  have hU1 := reg_vMpres_pkg h N _ hom_pkg (1 : Fin 2)
  have hU2 := reg_vMpres_pkg h N _ hSj1_pkg (1 : Fin 2)
  have hmul1 : PresSize I n (Cm * (Cu * βI) * βI)
      (Analysis.Pres.mul (Layer.vMpres g B.xc p.M D.X N (Z j).om 1)
        (omToTrig (sumTo Z j).om)) :=
    hCm I K _ _ (Cu * βI) βI (by positivity) hβI0 hom_L hSj_L hU1 hSj_pkg
      (hUsize _ hom_pkg hom_L hom_size) hSj_size
  have hmul2 : PresSize I n (Cm * (Cu * βI) * βI)
      (Analysis.Pres.mul (Layer.vMpres g B.xc p.M D.X N (sumTo Z (j - 1)).om 1)
        (omToTrig (Z j).om)) :=
    hCm I K _ _ (Cu * βI) βI (by positivity) hβI0 hSj1_L homT_L hU2 homT_pkg
      (hUsize _ hSj1_pkg hSj1_L hSj1_size)
      homT_size
  have hin_pkg := reg_add_pkg (reg_mul_pkg hU1 hSj_pkg) (reg_mul_pkg hU2 homT_pkg)
  have hin_size := reg_add_size (by positivity) (by positivity) (reg_mul_pkg hU1 hSj_pkg)
      (reg_mul_pkg hU2 homT_pkg)
    hmul1 hmul2
  obtain ⟨hinvfam, -⟩ := reg_bgJetsR_fam h 0
  have hinv_bd : ∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B.PMinvR p.M t x) ≤
      ENNReal.ofReal Cb :=
    fun t ht ↦ (hCb B D τ hτ h 0 t ht).1
  have hsm := hCs I K (fun t x ↦ -B.PMinvR p.M t x) _ Cb _ hCb0 (by positivity)
      (seedSupp_subset h.planar)
    hinvfam hinv_bd hin_pkg hin_size
  exact reg_Ppos_size hsm

/-- Lipschitz bound for the quadratic stretching term `FtO_stretchQuad`: for `δ`-close ring data and
pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtO_stretchQuad_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
        (Raw.Def46r.FtO_stretchQuad B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_stretchQuad B₂ κc D₂ N Z₂ j) := by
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
  have hU := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  have hUl := fun l : ℕ ↦ reg_vMpres_lip g Pr p κc N T R γ c r₀ l n
  choose Lf hLf0 hLf using hUl
  obtain ⟨Cmul, hCmul0, hCmul⟩ := reg_mul_size n Lmax
  obtain ⟨Cml, hCml0, hCml⟩ := reg_mul_lip n Lmax
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  obtain ⟨Cbl, hCbl0, hCbl⟩ := reg_bgJetsR_lip g Pr p κc T R γ c r₀ n
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l
  set Lu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Lf l
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  have hLu0 : 0 ≤ Lu := Finset.sum_nonneg (fun l _ ↦ hLf0 l)
  set jr : ℝ := (j : ℝ) + 1
  have hjr0 : 0 ≤ jr := by positivity
  set βI : ℝ := jr * β
  have hβI0 : 0 ≤ βI := by positivity
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ _ _ _ h₁ ↦ absurd h₁.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_lip n (γ * p.ell) r₀ hρr
  set Acoef : ℝ := Cs * Cb * (2 * Cml * (Cu * βI * jr + βI * Lu * jr))
  set Bcoef : ℝ := Cs * Cb * (2 * Cml * (βI * Lu * βI)) + Cs * Cbl * (2 * Cmul * (Cu * βI) * βI)
  have hA0 : 0 ≤ Acoef := by positivity
  have hB0 : 0 ≤ Bcoef := by positivity
  refine ⟨Acoef + Bcoef, by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
  have hβdI0 : 0 ≤ jr * βd := by positivity
  have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
  have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
  have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have p0 : 0 ≤ jr * βd + βI * δ := by positivity
  have p1 : 0 ≤ Cu * βI := by positivity
  have p3 : 0 ≤ Lu * (jr * βd + βI * δ) := by positivity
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
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) b P →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n ((Layer.vMpres g B₂.xc p.M D₂.X N P m).g l s t) ≤
          ENNReal.ofReal (Cf l * b) := by
    intro l
    have h1 := hCf l B₂ D₂ τ hτ2 h₂
    rw [hI2] at h1
    exact h1
  have hUfac : ∀ (P₁ P₂ : Analysis.Pres),
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P₂ →
      P₁.L ≤ Lmax → P₁.L = P₂.L →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI P₁ →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI P₂ →
      PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) P₁ P₂ →
      ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
        (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m) ∧
        PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
        (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) ∧
        PresSize (Icc B₁.tIn τ) n (Cu * βI) (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m) ∧
        PresSize (Icc B₁.tIn τ) n (Cu * βI) (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) ∧
        PresDiff (Icc B₁.tIn τ) n (Lu * (jr * βd + βI * δ)) (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m)
          (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) := by
    intro P₁ P₂ hP₁ hP₂ hL hLe hs₁ hs₂ hd m
    have pk₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
        (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m) := reg_vMpres_pkg h₁ N P₁ hP₁ m
    have pk₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
        (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) :=
      reg_aux_presPkg_era htIn (reg_vMpres_pkg h₂ N P₂ (reg_aux_presPkg_era htIn.symm hP₂) m)
    refine ⟨pk₁, pk₂, ?_, ?_, ?_⟩
    · exact reg_FtOm_quad_size_aux_bands pk₁ hL Cf hCf0 βI hβI0
        (fun l _ q s hs ↦ hCf l B₁ D₁ τ hτ h₁ P₁ βI hβI0 hP₁ hs₁ m q s hs)
    · exact reg_FtOm_quad_size_aux_bands pk₂ (hLe ▸ hL) Cf hCf0 βI hβI0
        (fun l _ q s hs ↦ hCf₂ l P₂ βI hβI0 hP₂ hs₂ m q s hs)
    · exact reg_FtOm_quad_lip_aux_bands pk₁ pk₂ hLe hL Lf hLf0 (jr * βd + βI * δ) p0
        (fun l _ q s hs ↦ hLf l B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl P₁ P₂ βI
          (jr * βd) hβI0 hβdI0
          hP₁ hP₂ hs₁ hs₂ hd m q s hs)
  have hA₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) (Z₁ j).om :=
    hZ₁.om j le_rfl
  have hA₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₂ j).om :=
    hZ₂.om j le_rfl
  have hAL : (Z₁ j).om.L ≤ Lmax := hZb.om j le_rfl
  have hALe : (Z₁ j).om.L = (Z₂ j).om.L := (hZd.om j le_rfl).1
  have hAs₁ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Z₁ j).om :=
    eo ▸ reg_aux_presSize_le (hZs₁.om j le_rfl) wβ
  have hAs₂ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Z₂ j).om :=
    eo ▸ reg_aux_presSize_le (hZs₂.om j le_rfl) wβ
  have hAd : PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) (Z₁ j).om (Z₂ j).om :=
    eo ▸ reg_aux_presDiff_le (hZd.om j le_rfl) wβd
  have hSp₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (sumTo Z₁ (j - 1)).om :=
    (reg_sumTo_pkg Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))).2
  have hSp₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (sumTo Z₂ (j - 1)).om :=
    (reg_sumTo_pkg Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))).2
  have hSL : (sumTo Z₁ (j - 1)).om.L ≤ Lmax :=
    (reg_band_aux_sumTo hZb (j - 1) (Nat.sub_le j 1)).2
  have hSlip := (reg_sumTo_lip hβd Z₁ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
    (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1)) (reg_aux_sumTo_hypD hZd (Nat.sub_le j 1))).2
  have hSLe : (sumTo Z₁ (j - 1)).om.L = (sumTo Z₂ (j - 1)).om.L := hSlip.1
  have hSs₁ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (sumTo Z₁ (j - 1)).om :=
    eo ▸ reg_aux_presSize_le (reg_sumTo_size hβ Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hZs₁ (Nat.sub_le j 1))).2 wj'
  have hSs₂ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (sumTo Z₂ (j - 1)).om :=
    eo ▸ reg_aux_presSize_le (reg_sumTo_size hβ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hZs₂ (Nat.sub_le j 1))).2 wj'
  have hSd : PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) (sumTo Z₁ (j - 1)).om
      (sumTo Z₂ (j - 1)).om :=
    eo ▸ reg_aux_presDiff_le hSlip wjd'
  have hTp₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (omToTrig (sumTo Z₁ j).om) :=
    reg_omToTrig_pkg (reg_sumTo_pkg Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)).2
  have hTp₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (omToTrig (sumTo Z₂ j).om) :=
    reg_omToTrig_pkg (reg_sumTo_pkg Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)).2
  have hTL : (omToTrig (sumTo Z₁ j).om).L ≤ Lmax := (reg_band_aux_sumTo hZb j le_rfl).2
  have hTlip :=
    (reg_sumTo_lip hβd Z₁ Z₂ j (reg_aux_sumTo_hyp hZ₁ le_rfl) (reg_aux_sumTo_hyp hZ₂ le_rfl)
    (reg_aux_sumTo_hypD hZd le_rfl)).2
  have hTLe : (omToTrig (sumTo Z₁ j).om).L = (omToTrig (sumTo Z₂ j).om).L := hTlip.1
  have hTs₁ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (sumTo Z₁ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le
      (reg_sumTo_size hβ Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)
        (reg_aux_sumTo_hypS hZs₁ le_rfl)).2 wj))
  have hTs₂ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (sumTo Z₂ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le
      (reg_sumTo_size hβ Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)
        (reg_aux_sumTo_hypS hZs₂ le_rfl)).2 wj))
  have hTd : PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) (omToTrig (sumTo Z₁ j).om)
      (omToTrig (sumTo Z₂ j).om) :=
    reg_omToTrig_lip (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le hTlip wjd))
  have hWp₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (omToTrig (Z₁ j).om) := reg_omToTrig_pkg hA₁
  have hWp₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (omToTrig (Z₂ j).om) := reg_omToTrig_pkg hA₂
  have hWL : (omToTrig (Z₁ j).om).L ≤ Lmax := hAL
  have hWLe : (omToTrig (Z₁ j).om).L = (omToTrig (Z₂ j).om).L := hALe
  have hWs₁ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Z₁ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs₁.om j le_rfl) wβ))
  have hWs₂ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Z₂ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs₂.om j le_rfl) wβ))
  have hWd : PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) (omToTrig (Z₁ j).om) (omToTrig (Z₂ j).om) :=
    reg_omToTrig_lip (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le (hZd.om j le_rfl) wβd))
  have hn01 : n ≤ n + 1 := by omega
  obtain ⟨pU₁, pU₂, sU₁, sU₂, dU⟩ := hUfac _ _ hA₁ hA₂ hAL hALe hAs₁ hAs₂ hAd (1 : Fin 2)
  obtain ⟨pU₁', pU₂', sU₁', sU₂', dU'⟩ := hUfac _ _ hSp₁ hSp₂ hSL hSLe hSs₁ hSs₂ hSd (1 : Fin 2)
  have sT₁ := reg_aux_presSize_order hn01 hTs₁
  have sT₂ := reg_aux_presSize_order hn01 hTs₂
  have dT := reg_aux_presDiff_order hn01 hTd
  have sW₁ := reg_aux_presSize_order hn01 hWs₁
  have sW₂ := reg_aux_presSize_order hn01 hWs₂
  have dW := reg_aux_presDiff_order hn01 hWd
  have hmul1 := hCml (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
    (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om 1) (omToTrig (sumTo Z₁ j).om)
      (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om 1) (omToTrig (sumTo Z₂ j).om) (Cu * βI) βI
      (Lu * (jr * βd + βI * δ)) (jr * βd) p1 hβI0 p3 hβdI0 hAL hTL
    pU₁ hTp₁ pU₂ hTp₂ sU₁ sU₂ sT₁ sT₂ dU dT
  have hmul2 := hCml (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
    (Layer.vMpres g B₁.xc p.M D₁.X N (sumTo Z₁ (j - 1)).om 1) (omToTrig (Z₁ j).om)
      (Layer.vMpres g B₂.xc p.M D₂.X N (sumTo Z₂ (j - 1)).om 1) (omToTrig (Z₂ j).om) (Cu * βI)
      βI (Lu * (jr * βd + βI * δ)) (jr * βd) p1 hβI0 p3 hβdI0 hSL hWL
    pU₁' hWp₁ pU₂' hWp₂ sU₁' sU₂' sW₁ sW₂ dU' dW
  have hms1 := hCmul (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om 1) (omToTrig (sumTo Z₁ j).om) (Cu * βI) βI p1
      hβI0 hAL hTL pU₁ hTp₁ sU₁ sT₁
  have hms1' := hCmul (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om 1) (omToTrig (sumTo Z₂ j).om)
      (Cu * βI) βI p1 hβI0
    (hALe ▸ hAL) (hTLe ▸ hTL) pU₂ hTp₂ sU₂ sT₂
  have hms2 := hCmul (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Layer.vMpres g B₁.xc p.M D₁.X N (sumTo Z₁ (j - 1)).om 1) (omToTrig (Z₁ j).om) (Cu * βI)
      βI p1 hβI0 hSL hWL pU₁' hWp₁ sU₁' sW₁
  have hms2' := hCmul (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Layer.vMpres g B₂.xc p.M D₂.X N (sumTo Z₂ (j - 1)).om 1) (omToTrig (Z₂ j).om)
      (Cu * βI) βI p1 hβI0
    (hSLe ▸ hSL) (hWLe ▸ hWL) pU₂' hWp₂ sU₂' sW₂
  have pin₁ := reg_add_pkg (reg_mul_pkg pU₁ hTp₁) (reg_mul_pkg pU₁' hWp₁)
  have pin₂ := reg_add_pkg (reg_mul_pkg pU₂ hTp₂) (reg_mul_pkg pU₂' hWp₂)
  have hY0 : 0 ≤ Cmul * (Cu * βI) * βI := mul_nonneg (mul_nonneg hCmul0 p1) hβI0
  have hX0 : 0 ≤ Cml * (Cu * βI * (jr * βd) + βI * (Lu * (jr * βd + βI * δ))) :=
    mul_nonneg hCml0 (add_nonneg (mul_nonneg p1 (mul_nonneg hjr0 hβd)) (mul_nonneg hβI0 p3))
  have sin₁ := reg_add_size hY0 hY0 (reg_mul_pkg pU₁ hTp₁) (reg_mul_pkg pU₁' hWp₁) hms1 hms2
  have sin₂ := reg_add_size hY0 hY0 (reg_mul_pkg pU₂ hTp₂) (reg_mul_pkg pU₂' hWp₂) hms1' hms2'
  have din := reg_add_lip hX0 hX0 (reg_mul_pkg pU₁ hTp₁) (reg_mul_pkg pU₁' hWp₁)
    (reg_mul_pkg pU₂ hTp₂) (reg_mul_pkg pU₂' hWp₂) hmul1 hmul2
  obtain ⟨ha₁, -⟩ := reg_bgJetsR_fam h₁ 0
  have ha₂ : SmoothFam (Icc B₁.tIn τ) univ (fun t x ↦ -B₂.PMinvR p.M t x) := by
    have h := (reg_bgJetsR_fam h₂ 0).1
    rwa [hI2] at h
  have ha₁α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B₁.PMinvR p.M t x) ≤
      ENNReal.ofReal Cb :=
    fun t ht ↦ (hCb B₁ D₁ τ hτ h₁ 0 t ht).1
  have ha₂α : ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B₂.PMinvR p.M t x) ≤
      ENNReal.ofReal Cb :=
    fun t ht ↦ (hCb B₂ D₂ τ hτ2 h₂ 0 t (by rw [hI2]; exact ht)).1
  have had : ∀ t ∈ Icc B₁.tIn τ, Analysis.cnormOn (ball (0 : R2) r₀) n
      (fun x ↦ -B₁.PMinvR p.M t x - -B₂.PMinvR p.M t x) ≤ ENNReal.ofReal (Cbl * δ) := by
    intro t ht
    have h1 := (hCbl B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl 0 t ht).1
    have e : (fun x ↦ -B₁.PMinvR p.M t x - -B₂.PMinvR p.M t x) =
        fun x ↦ (-1 : ℝ) * (B₁.PMinvR p.M t x - B₂.PMinvR p.M t x) := by
      funext x; ring
    rw [e]
    have h2 := cnormOn_const_mul_le (-1 : ℝ) h1
    simpa using h2
  have hK₁ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₁.toBackground D₁ t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h₁.planar
  have hK₂ : ∀ t ∈ Icc B₁.tIn τ, Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆
      closedBall (0 : R2) (γ * p.ell) :=
    fun t ht ↦ seedSupp_subset h₂.planar t (by rw [hI2]; exact ht)
  have hX : 0 ≤ Cml * (Cu * βI * (jr * βd) + βI * (Lu * (jr * βd + βI * δ))) :=
    mul_nonneg hCml0 (add_nonneg (mul_nonneg p1 (mul_nonneg hjr0 hβd)) (mul_nonneg hβI0 p3))
  have hY : 0 ≤ Cmul * (Cu * βI) * βI := mul_nonneg (mul_nonneg hCmul0 p1) hβI0
  have hsm := hCs (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
    (fun t x ↦ -B₁.PMinvR p.M t x) (fun t x ↦ -B₂.PMinvR p.M t x)
    (Analysis.Pres.add (Analysis.Pres.mul (Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om 1)
      (omToTrig (sumTo Z₁ j).om))
      (Analysis.Pres.mul (Layer.vMpres g B₁.xc p.M D₁.X N (sumTo Z₁ (j - 1)).om 1)
        (omToTrig (Z₁ j).om)))
    (Analysis.Pres.add (Analysis.Pres.mul (Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om 1)
      (omToTrig (sumTo Z₂ j).om))
      (Analysis.Pres.mul (Layer.vMpres g B₂.xc p.M D₂.X N (sumTo Z₂ (j - 1)).om 1)
        (omToTrig (Z₂ j).om)))
    Cb (Cbl * δ) (Cmul * (Cu * βI) * βI + Cmul * (Cu * βI) * βI)
    (Cml * (Cu * βI * (jr * βd) + βI * (Lu * (jr * βd + βI * δ))) +
      Cml * (Cu * βI * (jr * βd) + βI * (Lu * (jr * βd + βI * δ))))
    hCb0 (mul_nonneg hCbl0 hδ) (add_nonneg hY hY) (add_nonneg hX hX)
    hK₁ hK₂ ha₁ ha₂ ha₁α ha₂α had pin₁ pin₂ sin₁ sin₂ din
  refine reg_aux_presDiff_le (reg_Ppos_lip hsm) ?_
  have key : Cs * (Cb * (Cml * (Cu * βI * (jr * βd) + βI * (Lu * (jr * βd + βI * δ))) +
        Cml * (Cu * βI * (jr * βd) + βI * (Lu * (jr * βd + βI * δ)))) +
      Cbl * δ * (Cmul * (Cu * βI) * βI + Cmul * (Cu * βI) * βI)) = Acoef * βd + Bcoef * δ := by
    linarith
  rw [key]
  exact reg_FtOm_transport_lip_aux_arith hA0 hB0 hβd hδ

/-- Harmonic range of the node-line term `FtO_Hline`: its number of harmonics is bounded in terms of
the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_Hline_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_Hline B κc D N Z j).L ≤ 2 * Lmax := by
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46r.FtO_Hline, Analysis.Pres.add, Analysis.Pres.smulFun, uFrPres]
  omega

/-- Harmonic range of the background advection term `FtO_advectBg`: its number of harmonics is
bounded in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_advectBg_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_advectBg B κc D N Z j).L ≤ 2 * Lmax := by
  have h4 := hZ.om j le_rfl
  simp only [Raw.Def46r.FtO_advectBg, Analysis.Pres.add, Analysis.Pres.smulFun, Layer.vMpres]
  omega

/-- Harmonic range of the Taylor advection term `FtO_advTaylor`: its number of harmonics is bounded
in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_advTaylor_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_advTaylor B κc D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_FtO_advectBg_band B κc D N hZ
  have h2 := reg_FtO_Hline_band B κc D N hZ
  simp only [Raw.Def46r.FtO_advTaylor, Analysis.Pres.add, Analysis.Pres.neg]
  omega

/-- The vorticity transport term `FtO_transport` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_transport_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_transport B κc D N Z j) := by
  exact Evolution.reg_FtOm_transport_pkg h.planar hZ

/-- Harmonic range of the vorticity transport term `FtO_transport`: its number of harmonics is
bounded in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_transport_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_transport B κc D N Z j).L ≤ 2 * Lmax := by
  exact Evolution.reg_FtOm_transport_band (p := p) B.toBackground hZ

/-- Size bound for the vorticity transport term `FtO_transport`: its coefficients have `C^n` size at
most a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtO_transport_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_transport B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C, hC0, hC⟩ := Evolution.reg_FtOm_transport_size Pr p κc T R γ c r₀ Lmax j n β hβ
  exact ⟨C, hC0, fun B D τ hT h Z hZ hB hS ↦ hC B.toBackground D τ hT h.planar Z hZ hB hS⟩

/-- Lipschitz bound for the vorticity transport term `FtO_transport`: for `δ`-close ring data and
pieces within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtO_transport_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_transport B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_transport B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨Lc, hL0, hL⟩ := Evolution.reg_FtOm_transport_lip Pr p κc T R γ c r₀ Lmax j n β hβ
  exact ⟨Lc, hL0, fun B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦
    hL B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA h₁.planar h₂.planar δ hδ hcl.planar Z₁ Z₂
      βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD⟩

/-- The stretching term `FtO_stretchV` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_stretchV_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_stretchV B κc D N Z j) := by
  exact Evolution.reg_smulFun_pkg (reg_bgJetsR_fam h 0).2.1
      (Evolution.reg_omToTrig_pkg (hZ.om j le_rfl))

/-- Harmonic range of the stretching term `FtO_stretchV`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_stretchV_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_stretchV B κc D N Z j).L ≤ 2 * Lmax := by
  have h3 := hZ.om j le_rfl
  change ((Z j).om).L ≤ 2 * Lmax
  omega

/-- Harmonic range of the buoyancy-jet torque `FtO_torqueJet`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_torqueJet_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_torqueJet B κc D N Z j).L ≤ 2 * Lmax := by
  have hj := hZ.th j le_rfl
  change (Z j).th.L ≤ 2 * Lmax
  omega

/-- Harmonic range of the phase-curvature torque `FtO_torqueCurv`: its number of harmonics is
bounded in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_torqueCurv_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_torqueCurv B κc D N Z j).L ≤ 2 * Lmax := by
  have hj := hZ.th j le_rfl
  change (Z j).th.L ≤ 2 * Lmax
  omega

/-- The envelope torque `FtO_torqueEnv` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_torqueEnv_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_torqueEnv B κc D N Z j) := by
  have hth : Evolution.PresPkg (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th :=
    hZ.th j le_rfl
  obtain ⟨-, -, -, hκ, -⟩ := reg_bgJetsR_fam h 0
  have hA : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Analysis.Pres.neg (Analysis.Pres.smulFun (fun t x ↦ B.PMkappa p.M t x)
        (Layer.presGradCoeff 0 (Z j).th))) :=
    Evolution.reg_neg_pkg (Evolution.reg_smulFun_pkg hκ (Evolution.reg_presGradCoeff_pkg hth 0))
  have hB := reg_FtOm_torqueCurv_pkg_aux_zeroL (Icc B.tIn τ)
      (Evolution.Raw.seedSupp Pr p B.toBackground D) (Z j).th.L
  have key : Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Evolution.requadPres (Analysis.Pres.neg
        (Analysis.Pres.smulFun (fun t x ↦ B.PMkappa p.M t x) (Layer.presGradCoeff 0 (Z j).th)))
        (⟨(Z j).th.L, fun _ _ _ _ ↦ 0⟩ : Analysis.Pres)) := Evolution.reg_requadPres_pkg rfl hA hB
  exact key

/-- Harmonic range of the envelope torque `FtO_torqueEnv`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_torqueEnv_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_torqueEnv B κc D N Z j).L ≤ 2 * Lmax := by
  have hj := hZ.th j le_rfl
  change (Z j).th.L ≤ 2 * Lmax
  omega

/-- The nodal vertical-gradient term `FtO_gzNodal` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_gzNodal_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_gzNodal B κc D N Z j) := by
  obtain ⟨_, _, _, _, _, -, _, _, _, hgz, _, _, _⟩ := reg_bgJetsR_fam h 0
  have ha : SmoothFam (Icc B.tIn τ) univ (fun t (_ : R2) ↦ -B.gz t) := smoothFam_const univ hgz
  exact reg_smulFun_pkg ha (hZ.th j le_rfl)

/-- Harmonic range of the nodal vertical-gradient term `FtO_gzNodal`: its number of harmonics is
bounded in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_gzNodal_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_gzNodal B κc D N Z j).L ≤ 2 * Lmax := by
  have h1 := hZ.th j le_rfl
  change (Z j).th.L ≤ 2 * Lmax
  omega

/-- The Taylor vertical-gradient term `FtO_gzTaylor` stays in the regularity package `PresPkg`:
smooth coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_gzTaylor_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_gzTaylor B κc D N Z j) := by
  obtain ⟨_, _, _, _, _, ha, _, _, _, -, _, _, _⟩ := reg_bgJetsR_fam h 0
  exact reg_smulFun_pkg ha (hZ.th j le_rfl)

/-- Harmonic range of the Taylor vertical-gradient term `FtO_gzTaylor`: its number of harmonics is
bounded in terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_gzTaylor_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_gzTaylor B κc D N Z j).L ≤ 2 * Lmax := by
  have h1 := hZ.th j le_rfl
  change (Z j).th.L ≤ 2 * Lmax
  omega

/-- The bilinear torque `FtO_bilinear` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtO_bilinear_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtO_bilinear B κc D N Z j) := by
  have hs := reg_sumTo_pkg Z j (reg_aux_sumTo_hyp hZ le_rfl)
  have hs' := reg_sumTo_pkg Z (j - 1) (reg_aux_sumTo_hyp hZ (Nat.sub_le j 1))
  obtain ⟨_, _, _, _, _, _, hinv3, _⟩ := reg_bgJetsR_fam h 0
  exact reg_Ppos_pkg (reg_smulFun_pkg hinv3 (reg_presGrad_pkg h.planar N 0 _
    (reg_mul_pkg (hZ.th j le_rfl) (reg_add_pkg hs'.1 hs.1))))

/-- Harmonic range of the bilinear torque `FtO_bilinear`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtO_bilinear_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtO_bilinear B κc D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_band_aux_sumTo hZ j le_rfl
  have h2 := reg_band_aux_sumTo hZ (j - 1) (Nat.sub_le j 1)
  have h3 := hZ.th j le_rfl
  simp only [Raw.Def46r.FtO_bilinear, Analysis.Pres.Ppos, Analysis.Pres.smulFun,
      Analysis.Pres.add,
      Analysis.Pres.mul, presGrad]
  omega

/-- Size bound for the bilinear torque `FtO_bilinear`: its coefficients have `C^n` size at most a
constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtO_bilinear_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_bilinear B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  have hG := fun l : ℕ ↦ reg_presGrad_size Pr p κc N T R γ c r₀ l n
  choose Cg hCg0 hCg using hG
  obtain ⟨Cm, hCm0, hCm⟩ := reg_mul_size (n + 1) Lmax
  obtain ⟨Cb, hCb0, hCb⟩ := reg_bgJetsR_size g Pr p κc T R γ c r₀ n
  set Cgs : ℝ := ∑ l ∈ Finset.range (2 * Lmax + 1), Cg l
  have hCgs0 : 0 ≤ Cgs := Finset.sum_nonneg (fun l _ ↦ hCg0 l)
  set βI : ℝ := ((j : ℝ) + 1) * β
  have hβI0 : 0 ≤ βI := by positivity
  have hjβI : ((j - 1 : ℕ) : ℝ) * β ≤ βI := by
    apply mul_le_mul_of_nonneg_right _ hβ
    have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    linarith
  have hjβI' : (j : ℝ) * β ≤ βI := by linarith
  have hβm0 : 0 ≤ Cm * β * (βI + βI) := mul_nonneg (mul_nonneg hCm0 hβ) (add_nonneg hβI0 hβI0)
  by_cases hρr : γ * p.ell < r₀
  swap
  · exact ⟨0, le_rfl, fun B D τ _ h ↦ absurd h.planar.radii hρr⟩
  obtain ⟨Cs, hCs0, hCs⟩ := reg_smulFun_size n (γ * p.ell) r₀ hρr
  refine ⟨Cs * Cb * (Cgs * (Cm * β * (βI + βI))), by positivity, ?_⟩
  intro B D τ hτ h Z hZ hZb hZs
  set I := Icc B.tIn τ
  set K := Evolution.Raw.seedSupp Pr p B.toBackground D
  have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hth_pkg : PresPkg I K (Z j).th := hZ.th j le_rfl
  have hth_L : (Z j).th.L ≤ Lmax := hZb.th j le_rfl
  have hth_size : PresSize I (n + 1) β (Z j).th := reg_aux_presSize_order hn1 (hZs.th j le_rfl)
  have hS_pkg : ∀ m : ℕ, m ≤ j → PresPkg I K (sumTo Z m).th :=
    fun m hm ↦ (reg_sumTo_pkg Z m (reg_aux_sumTo_hyp hZ hm)).1
  have hS_size : ∀ m : ℕ, m ≤ j →
      PresSize I (n + (2 * p.M + 1)) (m * β) (sumTo Z m).th :=
    fun m hm ↦ (reg_sumTo_size hβ Z m (reg_aux_sumTo_hyp hZ hm) (reg_aux_sumTo_hypS hZs hm)).1
  have hS_L : ∀ m : ℕ, m ≤ j → (sumTo Z m).th.L ≤ Lmax :=
    fun m hm ↦ (reg_band_aux_sumTo hZb m hm).1
  have hadd_pkg := reg_add_pkg (hS_pkg (j - 1) (Nat.sub_le j 1)) (hS_pkg j le_rfl)
  have hadd_size : PresSize I (n + 1) (βI + βI)
      (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th) :=
    reg_add_size hβI0 hβI0 (hS_pkg (j - 1) (Nat.sub_le j 1)) (hS_pkg j le_rfl)
      (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hS_size (j - 1) (Nat.sub_le j 1)) hjβI))
      (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hS_size j le_rfl) hjβI'))
  have hL1 := hS_L (j - 1) (Nat.sub_le j 1)
  have hL2 := hS_L j le_rfl
  have hadd_L : (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th).L ≤
      Lmax := by
    change max _ _ ≤ Lmax
    exact max_le hL1 hL2
  have hmul_pkg := reg_mul_pkg hth_pkg hadd_pkg
  have hmul_size := hCm I K _ _ β (βI + βI) hβ (add_nonneg hβI0 hβI0) hth_L hadd_L hth_pkg hadd_pkg
      hth_size hadd_size
  have hmul_L :
      (Analysis.Pres.mul (Z j).th (Analysis.Pres.add (sumTo Z (j - 1)).th
        (sumTo Z j).th)).L ≤
      2 * Lmax := by
    change (Z j).th.L + max (sumTo Z (j - 1)).th.L (sumTo Z j).th.L ≤ 2 * Lmax
    omega
  have hgrad_pkg := reg_presGrad_pkg h.planar N 0 _ hmul_pkg
  have hgrad_size : PresSize I n (Cgs * (Cm * β * (βI + βI)))
      (presGrad D.X N 0 (Analysis.Pres.mul (Z j).th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th))) :=
    reg_FtOm_quad_size_aux_bands hgrad_pkg hmul_L Cg hCg0 (Cm * β * (βI + βI)) hβm0
      (fun l _ q s hs ↦ hCg l B.toBackground D τ hτ h.planar 0 _ (Cm * β * (βI + βI)) hβm0
        hmul_pkg hmul_size q s hs)
  obtain ⟨_, _, _, _, _, _, hinv3, _⟩ := reg_bgJetsR_fam h 0
  have haα : ∀ t ∈ I, Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ -B.PMinvR3 p.M t x) ≤
      ENNReal.ofReal Cb :=
    fun t ht ↦ (hCb B D τ hτ h 0 t ht).2.2.2.2.2.2.1
  have hsm := hCs I K (fun t x ↦ -B.PMinvR3 p.M t x) _ Cb _ hCb0 (mul_nonneg hCgs0 hβm0)
      (seedSupp_subset h.planar)
    hinv3 haα hgrad_pkg hgrad_size
  exact reg_Ppos_size hsm

/-- Harmonic range of the passed-on swirl error `FtG`: its number of harmonics is bounded in terms
of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtG_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtG B κc D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_FtG_quad_band B κc D N hZ
  have h2 := reg_FtG_taylor_band B κc D N hZ
  have h3 := reg_FtG_frozen_band B κc D N hZ
  have h4 := reg_FtG_transport_band B κc D N hZ
  simp only [Raw.Def46r.FtG, Analysis.Pres.add] at *
  omega

/-- The passed-on vorticity error `FtOTrig` stays in the regularity package `PresPkg`: smooth
coefficients supported in the seed support, when the pieces are. -/
private theorem reg_FtOTrig_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.FtOTrig B κc D N Z j) := by
  exact Evolution.reg_add_pkg (Evolution.reg_add_pkg
      (Evolution.reg_add_pkg (Evolution.reg_add_pkg
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (reg_FtO_quad_pkg h N hZ) (reg_FtO_stretchQuad_pkg h N hZ))
              (reg_FtO_Hline_pkg h N hZ)) (reg_FtO_advTaylor_pkg h N hZ))
            (reg_FtO_transport_pkg h N hZ)) (reg_FtO_stretchV_pkg h N hZ))
          (reg_FtO_torqueJet_pkg h N hZ)) (reg_FtO_torqueCurv_pkg h N hZ))
        (reg_FtO_torqueEnv_pkg h N hZ)) (reg_FtO_gzNodal_pkg h N hZ)) (reg_FtO_gzTaylor_pkg h N hZ))
      (reg_FtO_bilinear_pkg h N hZ)

/-- Harmonic range of the passed-on vorticity error `FtOTrig`: its number of harmonics is bounded in
terms of the harmonic range `Lmax` of the pieces. -/
private theorem reg_FtOTrig_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.FtOTrig B κc D N Z j).L ≤ 2 * Lmax := by
  have h1 := reg_FtO_quad_band B κc D N hZ
  have h2 := reg_FtO_stretchQuad_band B κc D N hZ
  have h3 := reg_FtO_Hline_band B κc D N hZ
  have h4 := reg_FtO_advTaylor_band B κc D N hZ
  have h5 := reg_FtO_transport_band B κc D N hZ
  have h6 := reg_FtO_stretchV_band B κc D N hZ
  have h7 := reg_FtO_torqueJet_band B κc D N hZ
  have h8 := reg_FtO_torqueCurv_band B κc D N hZ
  have h9 := reg_FtO_torqueEnv_band B κc D N hZ
  have h10 := reg_FtO_gzNodal_band B κc D N hZ
  have h11 := reg_FtO_gzTaylor_band B κc D N hZ
  have h12 := reg_FtO_bilinear_band B κc D N hZ
  simp only [Raw.Def46r.FtOTrig, Analysis.Pres.add] at *
  omega

/-- Size bound for the passed-on vorticity error `FtOTrig`: its coefficients have `C^n` size at most
a constant `C` when the pieces have size `β` in `C^(n + 2M + 1)`. -/
private theorem reg_FtOTrig_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtOTrig B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C1, hC1, h1⟩ := reg_FtO_quad_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C2, hC2, h2⟩ := reg_FtO_stretchQuad_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C3, hC3, h3⟩ := reg_FtO_Hline_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C4, hC4, h4⟩ := reg_FtO_advTaylor_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C5, hC5, h5⟩ := reg_FtO_transport_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C6, hC6, h6⟩ := reg_FtO_stretchV_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C7, hC7, h7⟩ := reg_FtO_torqueJet_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C8, hC8, h8⟩ := reg_FtO_torqueCurv_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C9, hC9, h9⟩ := reg_FtO_torqueEnv_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C10, hC10, h10⟩ := reg_FtO_gzNodal_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C11, hC11, h11⟩ := reg_FtO_gzTaylor_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C12, hC12, h12⟩ := reg_FtO_bilinear_size g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10 + C11 + C12, by positivity,
      fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have p1 := reg_FtO_quad_pkg h N hZ
  have p2 := reg_FtO_stretchQuad_pkg h N hZ
  have p3 := reg_FtO_Hline_pkg h N hZ
  have p4 := reg_FtO_advTaylor_pkg h N hZ
  have p5 := reg_FtO_transport_pkg h N hZ
  have p6 := reg_FtO_stretchV_pkg h N hZ
  have p7 := reg_FtO_torqueJet_pkg h N hZ
  have p8 := reg_FtO_torqueCurv_pkg h N hZ
  have p9 := reg_FtO_torqueEnv_pkg h N hZ
  have p10 := reg_FtO_gzNodal_pkg h N hZ
  have p11 := reg_FtO_gzTaylor_pkg h N hZ
  have p12 := reg_FtO_bilinear_pkg h N hZ
  have s1 := h1 B D τ hT h Z hZ hB hS
  have s2 := h2 B D τ hT h Z hZ hB hS
  have s3 := h3 B D τ hT h Z hZ hB hS
  have s4 := h4 B D τ hT h Z hZ hB hS
  have s5 := h5 B D τ hT h Z hZ hB hS
  have s6 := h6 B D τ hT h Z hZ hB hS
  have s7 := h7 B D τ hT h Z hZ hB hS
  have s8 := h8 B D τ hT h Z hZ hB hS
  have s9 := h9 B D τ hT h Z hZ hB hS
  have s10 := h10 B D τ hT h Z hZ hB hS
  have s11 := h11 B D τ hT h Z hZ hB hS
  have s12 := h12 B D τ hT h Z hZ hB hS
  exact Evolution.reg_add_size (by positivity) hC12
      (Evolution.reg_add_pkg (Evolution.reg_add_pkg
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4) p5) p6) p7)
          p8) p9) p10) p11) p12 (Evolution.reg_add_size (by positivity) hC11
      (Evolution.reg_add_pkg (Evolution.reg_add_pkg
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4)
              p5) p6) p7) p8) p9) p10)
      p11 (Evolution.reg_add_size (by positivity) hC10
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4) p5) p6) p7)
          p8) p9) p10 (Evolution.reg_add_size (by positivity) hC9
      (Evolution.reg_add_pkg (Evolution.reg_add_pkg
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4)
            p5) p6) p7) p8) p9
      (Evolution.reg_add_size (by positivity) hC8
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4) p5) p6) p7)
        p8 (Evolution.reg_add_size (by positivity) hC7
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4)
              p5) p6) p7
          (Evolution.reg_add_size (by positivity) hC6
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4) p5) p6
            (Evolution.reg_add_size (by positivity) hC5
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg
                (Evolution.reg_add_pkg (p1) p2) p3) p4) p5
              (Evolution.reg_add_size (by positivity) hC4
                (Evolution.reg_add_pkg (Evolution.reg_add_pkg (p1) p2) p3) p4
                (Evolution.reg_add_size (by positivity) hC3 (Evolution.reg_add_pkg (p1) p2) p3
                  (Evolution.reg_add_size (by positivity) hC2 (p1) p2 (s1) s2) s3) s4) s5)
                    s6) s7) s8) s9)
        s10) s11) s12

/-- Lipschitz bound for the passed-on vorticity error `FtOTrig`: for `δ`-close ring data and pieces
within `βd`, the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
private theorem reg_FtOTrig_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtOTrig B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtOTrig B₂ κc D₂ N Z₂ j) := by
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
  obtain ⟨L1, hL1, h1⟩ := reg_FtO_quad_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L2, hL2, h2⟩ := reg_FtO_stretchQuad_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L3, hL3, h3⟩ := reg_FtO_Hline_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L4, hL4, h4⟩ := reg_FtO_advTaylor_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L5, hL5, h5⟩ := reg_FtO_transport_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L6, hL6, h6⟩ := reg_FtO_stretchV_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L7, hL7, h7⟩ := reg_FtO_torqueJet_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L8, hL8, h8⟩ := reg_FtO_torqueCurv_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L9, hL9, h9⟩ := reg_FtO_torqueEnv_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L10, hL10, h10⟩ := reg_FtO_gzNodal_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L11, hL11, h11⟩ := reg_FtO_gzTaylor_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L12, hL12, h12⟩ := reg_FtO_bilinear_lip g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨L1 + L2 + L3 + L4 + L5 + L6 + L7 + L8 + L9 + L10 + L11 + L12, by positivity,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hZ₂' := Evolution.reg_aux_levelsPkg_era htIn hZ₂
  have a1 := reg_FtO_quad_pkg g₁ N hZ₁
  have b1 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_quad_pkg g₂ N hZ₂')
  have d1 := h1 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a2 := reg_FtO_stretchQuad_pkg g₁ N hZ₁
  have b2 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_stretchQuad_pkg g₂ N hZ₂')
  have d2 := h2 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a3 := reg_FtO_Hline_pkg g₁ N hZ₁
  have b3 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_Hline_pkg g₂ N hZ₂')
  have d3 := h3 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a4 := reg_FtO_advTaylor_pkg g₁ N hZ₁
  have b4 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_advTaylor_pkg g₂ N hZ₂')
  have d4 := h4 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a5 := reg_FtO_transport_pkg g₁ N hZ₁
  have b5 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_transport_pkg g₂ N hZ₂')
  have d5 := h5 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a6 := reg_FtO_stretchV_pkg g₁ N hZ₁
  have b6 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_stretchV_pkg g₂ N hZ₂')
  have d6 := h6 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a7 := reg_FtO_torqueJet_pkg g₁ N hZ₁
  have b7 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_torqueJet_pkg g₂ N hZ₂')
  have d7 := h7 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a8 := reg_FtO_torqueCurv_pkg g₁ N hZ₁
  have b8 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_torqueCurv_pkg g₂ N hZ₂')
  have d8 := h8 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a9 := reg_FtO_torqueEnv_pkg g₁ N hZ₁
  have b9 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_torqueEnv_pkg g₂ N hZ₂')
  have d9 := h9 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a10 := reg_FtO_gzNodal_pkg g₁ N hZ₁
  have b10 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_gzNodal_pkg g₂ N hZ₂')
  have d10 := h10 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a11 := reg_FtO_gzTaylor_pkg g₁ N hZ₁
  have b11 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_gzTaylor_pkg g₂ N hZ₂')
  have d11 := h11 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have a12 := reg_FtO_bilinear_pkg g₁ N hZ₁
  have b12 := Evolution.reg_aux_presPkg_era htIn (reg_FtO_bilinear_pkg g₂ N hZ₂')
  have d12 := h12 B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have e1 := mul_nonneg hL1 hnn
  have e2 := mul_nonneg hL2 hnn
  have e3 := mul_nonneg hL3 hnn
  have e4 := mul_nonneg hL4 hnn
  have e5 := mul_nonneg hL5 hnn
  have e6 := mul_nonneg hL6 hnn
  have e7 := mul_nonneg hL7 hnn
  have e8 := mul_nonneg hL8 hnn
  have e9 := mul_nonneg hL9 hnn
  have e10 := mul_nonneg hL10 hnn
  have e11 := mul_nonneg hL11 hnn
  have e12 := mul_nonneg hL12 hnn
  have hs :=
    Evolution.reg_add_lip (add_nonneg
        (add_nonneg
          (add_nonneg
            (add_nonneg
              (add_nonneg
                (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5) e6)
                e7) e8) e9) e10) e11) e12
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg
                (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4) a5) a6)
        a7) a8) a9) a10) a11) a12
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg
                (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4) b5) b6)
        b7) b8) b9) b10) b11) b12
        (Evolution.reg_add_lip (add_nonneg
          (add_nonneg
            (add_nonneg
              (add_nonneg
                (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5) e6)
                e7) e8) e9) e10) e11 (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg
                (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4) a5) a6)
        a7) a8) a9) a10) a11 (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg
                (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4) b5) b6)
        b7) b8) b9) b10) b11 (Evolution.reg_add_lip
          (add_nonneg
            (add_nonneg
              (add_nonneg
                (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5) e6)
                e7) e8) e9) e10 (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg
                (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3)
                  a4) a5) a6) a7) a8) a9)
          a10
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg
                (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4) b5) b6)
        b7) b8) b9) b10 (Evolution.reg_add_lip
        (add_nonneg
          (add_nonneg
            (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5) e6) e7)
          e8) e9
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4)
              a5) a6) a7) a8) a9
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4)
              b5) b6) b7) b8) b9
        (Evolution.reg_add_lip (add_nonneg
          (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5) e6) e7)
        e8
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4) a5) a6) a7)
        a8
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4) b5) b6) b7)
        b8
        (Evolution.reg_add_lip (add_nonneg
          (add_nonneg (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5) e6) e7
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4)
            a5) a6) a7
        (Evolution.reg_add_pkg (Evolution.reg_add_pkg
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4)
            b5) b6) b7
        (Evolution.reg_add_lip (add_nonneg
          (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5) e6
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4) a5) a6
          (Evolution.reg_add_pkg (Evolution.reg_add_pkg
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4) b5) b6
          (Evolution.reg_add_lip (add_nonneg (add_nonneg (add_nonneg (e1) e2) e3) e4) e5
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4) a5
            (Evolution.reg_add_pkg (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4) b5
            (Evolution.reg_add_lip (add_nonneg (add_nonneg (e1) e2) e3) e4
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg (a1) a2) a3) a4
              (Evolution.reg_add_pkg (Evolution.reg_add_pkg (b1) b2) b3) b4
              (Evolution.reg_add_lip (add_nonneg (e1) e2) e3 (Evolution.reg_add_pkg (a1) a2) a3
                (Evolution.reg_add_pkg (b1) b2) b3
                  (Evolution.reg_add_lip (e1) e2 (a1) a2 (b1) b2 (d1) d2) d3) d4)
            d5) d6) d7) d8) d9) d10) d11) d12
  exact Evolution.reg_aux_presDiff_le hs (le_of_eq (by ring))

/-- The passed-on error `Ft` stays in the regularity package `PresPkg`: smooth coefficients
supported in the seed support, when the pieces are. -/
theorem reg_Ft_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ} {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.Ft B κc D N Z j).th ∧
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (Raw.Def46r.Ft B κc D N Z j).om := by
  exact ⟨reg_FtG_pkg h N hZ, Evolution.reg_trigToOm_pkg (reg_FtOTrig_pkg h N hZ)⟩

/-- Harmonic range of the passed-on error `Ft`: its number of harmonics is bounded in terms of the
harmonic range `Lmax` of the pieces. -/
private theorem reg_Ft_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.Ft B κc D N Z j).th.L ≤ 2 * Lmax ∧
    (Raw.Def46r.Ft B κc D N Z j).om.L ≤ 2 * Lmax := by
  have h1 := reg_FtG_band B κc D N hZ
  have h2 := reg_FtOTrig_band B κc D N hZ
  simp only [Raw.Def46r.Ft, Layer.trigToOm] at *
  exact ⟨h1, h2⟩

/-- Size bound for the passed-on error `Ft`: its coefficients have `C^n` size at most a constant `C`
when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_Ft_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.Ft B κc D N Z j).th ∧
        Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.Ft B κc D N Z j).om := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C₁, hC₁, h₁⟩ := reg_FtG_size g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨C₂, _, h₂⟩ := reg_FtOTrig_size g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  exact ⟨Evolution.reg_aux_presSize_le (h₁ B D τ hT h Z hZ hB hS) (le_max_left _ _),
    Evolution.reg_aux_presSize_le (Evolution.reg_trigToOm_size (h₂ B D τ hT h Z hZ hB hS))
      (le_max_right _ _)⟩

/-- Lipschitz bound for the passed-on error `Ft`: for `δ`-close ring data and pieces within `βd`,
the two versions differ in `C^n` by at most `Lc (βd + δ)`. -/
theorem reg_Ft_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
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
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.Ft B₁ κc D₁ N Z₁ j).th
        (Raw.Def46r.Ft B₂ κc D₂ N Z₂ j).th ∧
        Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.Ft B₁ κc D₁ N Z₁ j).om
          (Raw.Def46r.Ft B₂ κc D₂ N Z₂ j).om := by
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
  obtain ⟨L₁, hL₁, h₁⟩ := reg_FtG_lip g Pr p κc N T R γ c r₀ Lmax j n β
  obtain ⟨L₂, _, h₂⟩ := reg_FtOTrig_lip g Pr p κc N T R γ c r₀ Lmax j n β
  refine ⟨max L₁ L₂, le_max_of_le_left hL₁,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD ↦ ?_⟩
  have hnn : 0 ≤ βd + δ := add_nonneg hβd hδ
  have d₁ := h₁ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  have d₂ := h₂ B₁ B₂ D₁ D₂ τ hT htIn hA g₁ g₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hB hS₁ hS₂ hD
  exact ⟨Evolution.reg_aux_presDiff_le d₁ (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn),
    Evolution.reg_aux_presDiff_le (Evolution.reg_trigToOm_lip d₂)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)⟩

/-- The next Duhamel piece stays in the regularity package `PresPkg`: smooth coefficients supported
in the seed support, when the pieces are. -/
theorem reg_nextPiece_pkg {Pr : Layer.Profiles} {p : Layer.LayerParams} {κc : ℝ}
    {g : RingGeom} {B : BgR g}
    {D : Evolution.KinData p.M} {τ R γ c r₀ : ℝ} (h : RegDataR Pr p κc B D τ R γ c r₀) (N : ℝ)
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j) :
    Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
      (Raw.Def46r.nextPiece B κc D N Z j).th ∧
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
        (Raw.Def46r.nextPiece B κc D N Z j).om := by
  have hF := reg_Ft_pkg h N hZ
  exact Evolution.reg_duhamel_pkg h.planar N (Layer.Pres2.neg (Raw.Def46r.Ft B κc D N Z j))
      (Evolution.reg_neg_pkg hF.1) (Evolution.reg_neg_pkg hF.2)

/-- Harmonic range of the next Duhamel piece: its number of harmonics is bounded in terms of the
harmonic range `Lmax` of the pieces. -/
theorem reg_nextPiece_band {p : Layer.LayerParams} {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (N : ℝ)
    {Lmax : ℕ} {Z : ℕ → Layer.Pres2} {j : ℕ} (hZ : Evolution.LevelsBand Lmax Z j) :
    (Raw.Def46r.nextPiece B κc D N Z j).th.L ≤ 2 * Lmax ∧
    (Raw.Def46r.nextPiece B κc D N Z j).om.L ≤ 2 * Lmax := by
  have h := reg_Ft_band B κc D N hZ
  simp only [Raw.Def46r.nextPiece, Evolution.Raw.duhamel, Layer.Pres2.neg, Analysis.Pres.neg]
  exact ⟨max_le h.1 h.2, max_le h.1 h.2⟩

/-- Size bound for the next Duhamel piece: its coefficients have `C^n` size at most a constant `C`
when the pieces have size `β` in `C^(n + 2M + 1)`. -/
theorem reg_nextPiece_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.nextPiece B κc D N Z j).th ∧
        Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.nextPiece B κc D N Z j).om := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C₁, hC₁, h₁⟩ := reg_Ft_size g Pr p κc N T R γ c r₀ Lmax j n β
  have hd := fun l : ℕ ↦ Evolution.reg_duhamel_size Pr p κc N T R γ c r₀ l n
  choose Cd hCd0 hCd using hd
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Cd l := Finset.sum_nonneg fun l _ ↦ hCd0 l
  refine ⟨(∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁, mul_nonneg hsum0 hC₁,
      fun B D τ hT h Z hZ hB hS ↦ ?_⟩
  have hF := reg_Ft_pkg h N hZ
  have hFs := h₁ B D τ hT h Z hZ hB hS
  have hnp := reg_nextPiece_pkg h N hZ
  have hnb := reg_nextPiece_band B κc D N hB
  have key : ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc B.tIn τ,
      Analysis.cnorm n ((Raw.Def46r.nextPiece B κc D N Z j).th.g l q s) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁) ∧
        Analysis.cnorm n ((Raw.Def46r.nextPiece B κc D N Z j).om.g l q s) ≤
          ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁) := by
    intro l q s hs
    by_cases hl : l ≤ 2 * Lmax
    · have hle : Cd l * C₁ ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun l _ ↦ hCd0 l)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))) hC₁
      have hb :=
        hCd l B.toBackground D τ hT h.planar (Layer.Pres2.neg (Raw.Def46r.Ft B κc D N Z j)) C₁ hC₁
        (Evolution.reg_neg_pkg hF.1) (Evolution.reg_neg_pkg hF.2) (Evolution.reg_neg_size hFs.1)
          (Evolution.reg_neg_size hFs.2) q s hs
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
    · push Not at hl
      have e1 : (Raw.Def46r.nextPiece B κc D N Z j).th.g l q s = fun _ ↦ 0 :=
        funext (hnp.1.clean l (lt_of_le_of_lt hnb.1 hl) q s hs)
      have e2 : (Raw.Def46r.nextPiece B κc D N Z j).om.g l q s = fun _ ↦ 0 :=
        funext (hnp.2.clean l (lt_of_le_of_lt hnb.2 hl) q s hs)
      have h0 := (Evolution.reg_zero (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) n
        ((∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁)).2.1 0 0 s hs
      rw [e1, e2]
      exact ⟨h0, h0⟩
  exact ⟨fun l q s hs ↦ (key l q s hs).1, fun l q s hs ↦ (key l q s hs).2⟩

end Evolution
end Ring
end EulerBlowup
