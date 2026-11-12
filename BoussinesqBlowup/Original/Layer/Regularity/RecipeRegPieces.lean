/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Analysis.SiteIntegrals

import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegDuhamel
public import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegFt
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Regularity of the pieces and the layer fields

The regularity facts of `BoussinesqBlowup.Layer.Regularity.RecipeReg` for whole layers. By induction
on the piece index, every piece of the raw family is packaged, has a bounded number of harmonics, is
bounded in `C^n` and is Lipschitz in the data (`reg_pieceFam_size`, `reg_pieceFam_lip`). Summing,
the layer temperature and vorticity of the pieces are smooth families supported in the ball of
radius `γ ell`, bounded in `C^n` and Lipschitz in the data. The same holds for the correction
coefficient (`reg_corrCoeff`), the layer vorticity (`reg_omegaLayer`) and, through Biot–Savart, the
layer velocity (`reg_uLayer`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- Under `RegData` every piece of the raw family is packaged with the transported seed support. -/
private theorem reg_pieceFam_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (Nprev : ℝ) (j i : ℕ) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.pieceFam Pr p B κ D Nprev j i).th ∧
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.pieceFam Pr p B κ D Nprev j i).om := by
  induction j generalizing i with
  | zero =>
    have h0 := (reg_zero (Icc B.tIn τ) (Raw.seedSupp Pr p B D) 0 0).1
    exact ⟨h0, h0⟩
  | succ j ih =>
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ih i
    · exact reg_mainPiece_pkg h Nprev
    · exact reg_nextPiece_pkg h p.N ⟨fun i _ ↦ (ih i).1, fun i _ ↦ (ih i).2⟩
    · have h0 := (reg_zero (Icc B.tIn τ) (Raw.seedSupp Pr p B D) 0 0).1
      exact ⟨h0, h0⟩

/-- Under `RegData` the raw piece family satisfies `LevelsPkg` up to any index. -/
theorem reg_pieceFam_levelsPkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (Nprev : ℝ) (j j' : ℕ) :
    LevelsPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.pieceFam Pr p B κ D Nprev j) j' :=
  ⟨fun i _ ↦ (reg_pieceFam_pkg h Nprev j i).1, fun i _ ↦ (reg_pieceFam_pkg h Nprev j i).2⟩

/-- Under `RegData` each piece and the error `Ftilde` it passes on are packaged, in temperature and
vorticity. -/
private theorem reg_piece_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M} {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (Nprev : ℝ) (j : ℕ) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.piece Pr p B κ D Nprev j).th ∧
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.piece Pr p B κ D Nprev j).om ∧
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Ftilde Pr p B κ D Nprev j).th ∧
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.Ftilde Pr p B κ D Nprev j).om := by
  have hP := reg_pieceFam_pkg h Nprev j j
  have hF := reg_Ft_pkg h p.N (reg_pieceFam_levelsPkg h Nprev j j)
  exact ⟨hP.1, hP.2, hF.1, hF.2⟩

/-- The main piece has top index `1`, in temperature and vorticity. -/
theorem reg_mainPiece_band (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ)
    (D : KinData p.M)
    (Nprev : ℝ) : (Raw.mainPiece Pr p B κ D Nprev).th.L = 1 ∧
    (Raw.mainPiece Pr p B κ D Nprev).om.L = 1 := by
  simp [Raw.mainPiece, Raw.solOp, Pres2.smulTime, Analysis.Pres.smulFun,
      seedMode, Analysis.Pres.zero]

/-- The number of harmonics of the pieces of the family `j` is bounded by some `Lb` that does not
depend on the background or the data. -/
private theorem reg_pieceFam_band (Pr : Profiles) (p : LayerParams) (j : ℕ) :
    ∃ Lb : ℕ, ∀ (κ : ℝ) (B : Background) (D : KinData p.M) (Nprev : ℝ) (i : ℕ),
      (Raw.pieceFam Pr p B κ D Nprev j i).th.L ≤ Lb ∧
      (Raw.pieceFam Pr p B κ D Nprev j i).om.L ≤ Lb := by
  induction j with
  | zero => exact ⟨0, fun κ B D Nprev i ↦ by simp [Raw.pieceFam, Pres2.zero, Analysis.Pres.zero]⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := ih
    refine ⟨max Lb (max 1 (2 * Lb)), fun κ B D Nprev i ↦ ?_⟩
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ⟨(hLb κ B D Nprev i).1.trans (le_max_left _ _),
          (hLb κ B D Nprev i).2.trans (le_max_left _ _)⟩
    · obtain ⟨e1, e2⟩ := reg_mainPiece_band Pr p B κ D Nprev
      exact ⟨e1 ▸ (le_max_left _ _).trans (le_max_right _ _),
          e2 ▸ (le_max_left _ _).trans (le_max_right _ _)⟩
    · have hb := reg_nextPiece_band κ B D p.N (Lmax := Lb)
          (Z := Raw.pieceFam Pr p B κ D Nprev j) (j := j)
        ⟨fun i _ ↦ (hLb κ B D Nprev i).1, fun i _ ↦ (hLb κ B D Nprev i).2⟩
      exact ⟨hb.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
        hb.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · simp [Pres2.zero, Analysis.Pres.zero]

/-- The pieces of the family `j` are bounded in `C^n`, uniformly over data with `RegData` on
intervals of length at most `T`. -/
private theorem reg_pieceFam_size (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ)
    (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ i : ℕ, i ≤ j →
      PresSize (Icc B.tIn τ) n C (Raw.pieceFam Pr p B κ D Nprev j i).th ∧
      PresSize (Icc B.tIn τ) n C (Raw.pieceFam Pr p B κ D Nprev j i).om := by
  induction j generalizing n with
  | zero =>
    refine ⟨0, le_rfl, fun B D τ _ _ i _ ↦ ?_⟩
    have h0 := (reg_zero (Icc B.tIn τ) (Raw.seedSupp Pr p B D) n 0).2.1
    simp only [Raw.pieceFam]
    exact ⟨h0, h0⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := reg_pieceFam_band Pr p j
    obtain ⟨C₀, hC₀, hC₀s⟩ := ih n
    obtain ⟨C₁, hC₁, hC₁s⟩ := ih (n + (2 * p.M + 1))
    obtain ⟨Cm, _, hCms⟩ := reg_mainPiece_size Pr p κ Nprev T R γ c r₀ n
    obtain ⟨Cn, _, hCns⟩ := reg_nextPiece_size Pr p κ p.N T R γ c r₀ Lb j n C₁ hC₁
    refine ⟨max C₀ (max Cm Cn), le_max_of_le_left hC₀, fun B D τ hT h i _ ↦ ?_⟩
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ⟨reg_aux_presSize_le (hC₀s B D τ hT h i h1).1 (le_max_left _ _),
          reg_aux_presSize_le (hC₀s B D τ hT h i h1).2 (le_max_left _ _)⟩
    · exact ⟨reg_aux_presSize_le (hCms B D τ hT h).1 ((le_max_left _ _).trans (le_max_right _ _)),
        reg_aux_presSize_le (hCms B D τ hT h).2 ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hs := hCns B D τ hT h (Raw.pieceFam Pr p B κ D Nprev j)
          (reg_pieceFam_levelsPkg h Nprev j j)
        ⟨fun i _ ↦ (hLb κ B D Nprev i).1, fun i _ ↦ (hLb κ B D Nprev i).2⟩
        ⟨fun i hi ↦ (hC₁s B D τ hT h i hi).1, fun i hi ↦ (hC₁s B D τ hT h i hi).2⟩
      exact ⟨reg_aux_presSize_le hs.1 ((le_max_right _ _).trans (le_max_right _ _)),
        reg_aux_presSize_le hs.2 ((le_max_right _ _).trans (le_max_right _ _))⟩
    · have h0 := (reg_zero (Icc B.tIn τ) (Raw.seedSupp Pr p B D) n (max C₀ (max Cm Cn))).2.1
      exact ⟨h0, h0⟩

/-- Each piece and its error `Ftilde` are bounded in `C^n`, uniformly over data with `RegData` on
intervals of length at most `T`. -/
private theorem reg_piece_size (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ)
    (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ →
      PresSize (Icc B.tIn τ) n C (Raw.piece Pr p B κ D Nprev j).th ∧
      PresSize (Icc B.tIn τ) n C (Raw.piece Pr p B κ D Nprev j).om ∧
      PresSize (Icc B.tIn τ) n C (Raw.Ftilde Pr p B κ D Nprev j).th ∧
      PresSize (Icc B.tIn τ) n C (Raw.Ftilde Pr p B κ D Nprev j).om := by
  obtain ⟨Lb, hLb⟩ := reg_pieceFam_band Pr p j
  obtain ⟨C₀, hC₀, hC₀s⟩ := reg_pieceFam_size Pr p κ Nprev T R γ c r₀ j n
  obtain ⟨C₁, hC₁, hC₁s⟩ := reg_pieceFam_size Pr p κ Nprev T R γ c r₀ j (n + (2 * p.M + 1))
  obtain ⟨Cf, _, hCfs⟩ := reg_Ft_size Pr p κ p.N T R γ c r₀ Lb j n C₁ hC₁
  refine ⟨max C₀ Cf, le_max_of_le_left hC₀, fun B D τ hT h ↦ ?_⟩
  have hP := hC₀s B D τ hT h j le_rfl
  have hF := hCfs B D τ hT h (Raw.pieceFam Pr p B κ D Nprev j) (reg_pieceFam_levelsPkg h Nprev j j)
    ⟨fun i _ ↦ (hLb κ B D Nprev i).1, fun i _ ↦ (hLb κ B D Nprev i).2⟩
    ⟨fun i hi ↦ (hC₁s B D τ hT h i hi).1, fun i hi ↦ (hC₁s B D τ hT h i hi).2⟩
  exact ⟨reg_aux_presSize_le hP.1 (le_max_left _ _), reg_aux_presSize_le hP.2 (le_max_left _ _),
      reg_aux_presSize_le hF.1 (le_max_right _ _),
    reg_aux_presSize_le hF.2 (le_max_right _ _)⟩

/-- The pieces of the family `j` are Lipschitz in the data: for `δ`-close data with `RegData` they
differ by at most `L δ` in `C^n`. -/
private theorem reg_pieceFam_lip (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ)
    (j n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ → ∀ i : ℕ, i ≤ j →
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.pieceFam Pr p B₁ κ D₁ Nprev j i).th
        (Raw.pieceFam Pr p B₂ κ D₂ Nprev j i).th ∧
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.pieceFam Pr p B₁ κ D₁ Nprev j i).om
        (Raw.pieceFam Pr p B₂ κ D₂ Nprev j i).om := by
  induction j generalizing n with
  | zero =>
    refine ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ _ _ _ _ _ δ _ _ i _ ↦ ?_⟩
    have h0 := (reg_zero (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) n (0 * δ)).2.2
    simp only [Raw.pieceFam]
    exact ⟨h0, h0⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := reg_pieceFam_band Pr p j
    obtain ⟨L₀, hL₀, hL₀s⟩ := ih n
    obtain ⟨L₁, hL₁, hL₁s⟩ := ih (n + (2 * p.M + 1))
    obtain ⟨C₂, hC₂, hC₂s⟩ := reg_pieceFam_size Pr p κ Nprev T R γ c r₀ j (n + (2 * p.M + 2))
    obtain ⟨Lm, _, hLms⟩ := reg_mainPiece_lip Pr p κ Nprev T R γ c r₀ n
    obtain ⟨Ln, _, hLns⟩ := reg_nextPiece_lip Pr p κ p.N T R γ c r₀ Lb j n C₂ hC₂
    refine ⟨max L₀ (max Lm (Ln * (L₁ + 1))), le_max_of_le_left hL₀,
      fun B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i _ ↦ ?_⟩
    have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
    have eI : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [htIn]
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · have hd := hL₀s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i h1
      exact ⟨reg_aux_presDiff_le hd.1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ),
        reg_aux_presDiff_le hd.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)⟩
    · have hd := hLms B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl
      exact ⟨reg_aux_presDiff_le hd.1
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ),
        reg_aux_presDiff_le hd.2 (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) hδ)⟩
    · have hpk₂ : LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
          (Raw.pieceFam Pr p B₂ κ D₂ Nprev j) j :=
        eI ▸ reg_pieceFam_levelsPkg h₂ Nprev j j
      have hsz₂ : LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) C₂
          (Raw.pieceFam Pr p B₂ κ D₂ Nprev j) j :=
        eI ▸ ⟨fun i hi ↦ (hC₂s B₂ D₂ τ hT₂ h₂ i hi).1, fun i hi ↦ (hC₂s B₂ D₂ τ hT₂ h₂ i hi).2⟩
      have hd := hLns B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl (Raw.pieceFam Pr p B₁ κ D₁ Nprev j)
        (Raw.pieceFam Pr p B₂ κ D₂ Nprev j) (L₁ * δ) (mul_nonneg hL₁ hδ)
          (reg_pieceFam_levelsPkg h₁ Nprev j j)
        hpk₂ ⟨fun i _ ↦ (hLb κ B₁ D₁ Nprev i).1, fun i _ ↦ (hLb κ B₁ D₁ Nprev i).2⟩
        ⟨fun i hi ↦ (hC₂s B₁ D₁ τ hT h₁ i hi).1, fun i hi ↦ (hC₂s B₁ D₁ τ hT h₁ i hi).2⟩ hsz₂
        ⟨fun i hi ↦ (hL₁s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i hi).1,
          fun i hi ↦ (hL₁s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i hi).2⟩
      have hle : Ln * (L₁ * δ + δ) ≤ max L₀ (max Lm (Ln * (L₁ + 1))) * δ := by
        have : Ln * (L₁ * δ + δ) = Ln * (L₁ + 1) * δ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ
      exact ⟨reg_aux_presDiff_le hd.1 hle, reg_aux_presDiff_le hd.2 hle⟩
    · have h0 := (reg_zero (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) n
        (max L₀ (max Lm (Ln * (L₁ + 1))) * δ)).2.2
      exact ⟨h0, h0⟩

/-- Each piece and its error `Ftilde` are Lipschitz in the data, with bound `L δ` in `C^n`. -/
private theorem reg_piece_lip (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ) (j n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.piece Pr p B₁ κ D₁ Nprev j).th
        (Raw.piece Pr p B₂ κ D₂ Nprev j).th ∧
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.piece Pr p B₁ κ D₁ Nprev j).om
        (Raw.piece Pr p B₂ κ D₂ Nprev j).om ∧
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.Ftilde Pr p B₁ κ D₁ Nprev j).th
        (Raw.Ftilde Pr p B₂ κ D₂ Nprev j).th ∧
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.Ftilde Pr p B₁ κ D₁ Nprev j).om
        (Raw.Ftilde Pr p B₂ κ D₂ Nprev j).om := by
  obtain ⟨Lb, hLb⟩ := reg_pieceFam_band Pr p j
  obtain ⟨L₀, hL₀, hL₀s⟩ := reg_pieceFam_lip Pr p κ Nprev T R γ c r₀ j n
  obtain ⟨L₁, hL₁, hL₁s⟩ := reg_pieceFam_lip Pr p κ Nprev T R γ c r₀ j (n + (2 * p.M + 1))
  obtain ⟨C₁, hC₁, hC₁s⟩ := reg_pieceFam_size Pr p κ Nprev T R γ c r₀ j (n + (2 * p.M + 1))
  obtain ⟨Lf, _, hLfs⟩ := reg_Ft_lip Pr p κ p.N T R γ c r₀ Lb j n C₁ hC₁
  refine ⟨max L₀ (Lf * (L₁ + 1)), le_max_of_le_left hL₀,
      fun B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl ↦ ?_⟩
  have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
  have eI : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [htIn]
  have hP := hL₀s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl j le_rfl
  have hpk₂ : LevelsPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (Raw.pieceFam Pr p B₂ κ D₂ Nprev j) j :=
    eI ▸ reg_pieceFam_levelsPkg h₂ Nprev j j
  have hsz₂ : LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) C₁
      (Raw.pieceFam Pr p B₂ κ D₂ Nprev j) j :=
    eI ▸ ⟨fun i hi ↦ (hC₁s B₂ D₂ τ hT₂ h₂ i hi).1, fun i hi ↦ (hC₁s B₂ D₂ τ hT₂ h₂ i hi).2⟩
  have hF := hLfs B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl (Raw.pieceFam Pr p B₁ κ D₁ Nprev j)
    (Raw.pieceFam Pr p B₂ κ D₂ Nprev j) (L₁ * δ) (mul_nonneg hL₁ hδ)
      (reg_pieceFam_levelsPkg h₁ Nprev j j) hpk₂
    ⟨fun i _ ↦ (hLb κ B₁ D₁ Nprev i).1, fun i _ ↦ (hLb κ B₁ D₁ Nprev i).2⟩
    ⟨fun i hi ↦ (hC₁s B₁ D₁ τ hT h₁ i hi).1, fun i hi ↦ (hC₁s B₁ D₁ τ hT h₁ i hi).2⟩ hsz₂
    ⟨fun i hi ↦ (hL₁s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i hi).1,
      fun i hi ↦ (hL₁s B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl i hi).2⟩
  have hle : Lf * (L₁ * δ + δ) ≤ max L₀ (Lf * (L₁ + 1)) * δ := by
    have : Lf * (L₁ * δ + δ) = Lf * (L₁ + 1) * δ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have hle₀ : L₀ * δ ≤ max L₀ (Lf * (L₁ + 1)) * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ
  exact ⟨reg_aux_presDiff_le hP.1 hle₀, reg_aux_presDiff_le hP.2 hle₀, reg_aux_presDiff_le hF.1 hle,
      reg_aux_presDiff_le hF.2 hle⟩

/-- The support of a sum lies in the union of the supports. -/
theorem reg_thetaLayer_pkg_aux1 (f g : R2 → ℝ) : tsupport (fun x ↦ f x + g x) ⊆
    tsupport f ∪ tsupport g := by
  norm_num

/-- A finite sum of smooth families with slices supported in `T` is again smooth, with slices
supported in `T`. -/
private theorem smoothFam_sum_of_tsupport {I : Set ℝ} {T : Set R2} (M : ℕ) (G : ℕ → ℝ → R2 → ℝ)
    (hG : ∀ j, SmoothFam I univ (G j) ∧ ∀ t ∈ I, tsupport (G j t) ⊆ T) :
    SmoothFam I univ (fun t x ↦ ∑ j ∈ Finset.range (M + 1), G j t x) ∧
      ∀ t ∈ I, tsupport (fun x ↦ ∑ j ∈ Finset.range (M + 1), G j t x) ⊆ T :=
  ⟨smoothFam_sum isOpen_univ _ G fun j _ ↦ (hG j).1,
    fun t ht ↦ tsupport_finset_sum_subset _ (fun j ↦ G j t) T fun j _ ↦ (hG j).2 t ht⟩

/-- The layer temperature is a continuous family of smooth functions supported in the closed ball of
radius `γ ell`. -/
theorem reg_thetaLayer_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (Nprev : ℝ) :
    SmoothFam (Icc B.tIn τ) univ (Raw.thetaLayer Pr p B κ D Nprev) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (Raw.thetaLayer Pr p B κ D Nprev t) ⊆
        closedBall (0 : R2) (γ * p.ell) := by
  exact smoothFam_sum_of_tsupport p.M (fun j ↦ Pres2.realTh D.X p.N (Raw.piece Pr p B κ D Nprev j))
    fun j ↦ reg_realTh_pkg h p.N _ (reg_piece_pkg h Nprev j).1

/-- The layer temperature is bounded in `C^n`, uniformly over data with `RegData` on intervals of
length at most `T`. -/
theorem reg_thetaLayer_size (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n (Raw.thetaLayer Pr p B κ D Nprev t) ≤ ENNReal.ofReal C := by
  choose Cp hCp0 hCp using fun j ↦ reg_piece_size Pr p κ Nprev T R γ c r₀ j n
  choose Lb hLb using fun j ↦ reg_pieceFam_band Pr p j
  choose Cr hCr0 hCr using fun j ↦ reg_realTh_size Pr p κ p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), Cr j * Cp j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCr0 j) (hCp0 j), ?_⟩
  intro B D τ hT h t ht
  change Analysis.cnorm n
    (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
      Pres2.realTh D.X p.N (Raw.piece Pr p B κ D Nprev j) t x) ≤ _
  rw [← Analysis.cnormOn_univ]
  refine cnormOn_sum_le isOpen_univ _ (fun j ↦
      Pres2.realTh D.X p.N (Raw.piece Pr p B κ D Nprev j) t)
    (fun j _ ↦ (reg_realTh_pkg h p.N _ (reg_piece_pkg h Nprev j).1).1.smooth t ht) _
    (fun j _ ↦ mul_nonneg (hCr0 j) (hCp0 j)) fun j _ ↦ ?_
  rw [Analysis.cnormOn_univ]
  exact hCr j B D τ hT h _ (Cp j) (hCp0 j) (hLb j κ B D Nprev j).1 (reg_piece_pkg h Nprev j).1
    (hCp j B D τ hT h).1 t ht

/-- The layer temperature is Lipschitz in the data, with bound `L δ` in `C^n`. -/
theorem reg_thetaLayer_lip (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ Raw.thetaLayer Pr p B₁ κ D₁ Nprev t x -
          Raw.thetaLayer Pr p B₂ κ D₂ Nprev t x) ≤
          ENNReal.ofReal (L * δ) := by
  choose Cp hCp0 hCp using fun j ↦ reg_piece_size Pr p κ Nprev T R γ c r₀ j n
  choose Lp hLp0 hLp using fun j ↦ reg_piece_lip Pr p κ Nprev T R γ c r₀ j n
  choose Lb hLb using fun j ↦ reg_pieceFam_band Pr p j
  choose Lr hLr0 hLr using fun j ↦ reg_realTh_lip Pr p κ p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), Lr j * (Lp j + Cp j),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hLr0 j) (add_nonneg (hLp0 j) (hCp0 j)), ?_⟩
  intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
  have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
  have heq : (fun x ↦ Raw.thetaLayer Pr p B₁ κ D₁ Nprev t x -
      Raw.thetaLayer Pr p B₂ κ D₂ Nprev t x) =
      fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        (Pres2.realTh D₁.X p.N (Raw.piece Pr p B₁ κ D₁ Nprev j) t x -
        Pres2.realTh D₂.X p.N (Raw.piece Pr p B₂ κ D₂ Nprev j) t x) := by
    funext x; simp only [Raw.thetaLayer, Finset.sum_sub_distrib]
  rw [heq, ← Analysis.cnormOn_univ, Finset.sum_mul]
  refine cnormOn_sum_le isOpen_univ _
    (fun j x ↦ Pres2.realTh D₁.X p.N (Raw.piece Pr p B₁ κ D₁ Nprev j) t x -
      Pres2.realTh D₂.X p.N (Raw.piece Pr p B₂ κ D₂ Nprev j) t x)
    (fun j _ ↦ ((reg_realTh_pkg h₁ p.N _ (reg_piece_pkg h₁ Nprev j).1).1.smooth t ht).sub
      ((reg_realTh_pkg h₂ p.N _ (reg_piece_pkg h₂ Nprev j).1).1.smooth t ht₂)) _
    (fun j _ ↦ mul_nonneg (mul_nonneg (hLr0 j) (add_nonneg (hLp0 j) (hCp0 j))) hδ) fun j _ ↦ ?_
  rw [Analysis.cnormOn_univ]
  have hpk₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (Raw.piece Pr p B₂ κ D₂ Nprev j).th := by
    rw [htIn]; exact (reg_piece_pkg h₂ Nprev j).1
  have hsz₂ : PresSize (Icc B₁.tIn τ) n (Cp j) (Raw.piece Pr p B₂ κ D₂ Nprev j).th := by grind
  have key := hLr j B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose _ _ (Cp j) (Lp j * δ) (hCp0 j)
    (mul_nonneg (hLp0 j) hδ) (hLb j κ B₁ D₁ Nprev j).1 (reg_piece_pkg h₁ Nprev j).1 hpk₂
    (hCp j B₁ D₁ τ hT h₁).1 hsz₂ (hLp j B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose).1 t ht
  have e : Lr j * (Lp j + Cp j) * δ = Lr j * (Lp j * δ + Cp j * δ) := by ring
  rw [e]
  exact key

/-- The vorticity of the pieces is a continuous family of smooth functions supported in the closed
ball of radius `γ ell`. -/
theorem reg_omegaPieces_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (Nprev : ℝ) :
    SmoothFam (Icc B.tIn τ) univ (Raw.omegaPieces Pr p B κ D Nprev) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (Raw.omegaPieces Pr p B κ D Nprev t) ⊆
        closedBall (0 : R2) (γ * p.ell) := by
  exact smoothFam_sum_of_tsupport p.M (fun j ↦ Pres2.realOm D.X p.N (Raw.piece Pr p B κ D Nprev j))
    fun j ↦ reg_realOm_pkg h p.N _ (reg_piece_pkg h Nprev j).2.1

/-- The vorticity of the pieces is bounded in `C^n`, uniformly over data with `RegData` on intervals
of length at most `T`. -/
private theorem reg_omegaPieces_size (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n (Raw.omegaPieces Pr p B κ D Nprev t) ≤ ENNReal.ofReal C := by
  choose Cp hCp0 hCp using fun j ↦ reg_piece_size Pr p κ Nprev T R γ c r₀ j n
  choose Lb hLb using fun j ↦ reg_pieceFam_band Pr p j
  choose Cr hCr0 hCr using fun j ↦ reg_realOm_size Pr p κ p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), Cr j * Cp j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCr0 j) (hCp0 j), ?_⟩
  intro B D τ hT h t ht
  change Analysis.cnorm n
    (fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
      Pres2.realOm D.X p.N (Raw.piece Pr p B κ D Nprev j) t x) ≤ _
  rw [← Analysis.cnormOn_univ]
  refine cnormOn_sum_le isOpen_univ _ (fun j ↦
      Pres2.realOm D.X p.N (Raw.piece Pr p B κ D Nprev j) t)
    (fun j _ ↦ (reg_realOm_pkg h p.N _ (reg_piece_pkg h Nprev j).2.1).1.smooth t ht) _
    (fun j _ ↦ mul_nonneg (hCr0 j) (hCp0 j)) fun j _ ↦ ?_
  rw [Analysis.cnormOn_univ]
  exact hCr j B D τ hT h _ (Cp j) (hCp0 j) (hLb j κ B D Nprev j).2 (reg_piece_pkg h Nprev j).2.1
    (hCp j B D τ hT h).2.1 t ht

/-- The vorticity of the pieces is Lipschitz in the data, with bound `L δ` in `C^n`. -/
private theorem reg_omegaPieces_lip (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ)
    (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ Raw.omegaPieces Pr p B₁ κ D₁ Nprev t x -
          Raw.omegaPieces Pr p B₂ κ D₂ Nprev t x) ≤
          ENNReal.ofReal (L * δ) := by
  choose Cp hCp0 hCp using fun j ↦ reg_piece_size Pr p κ Nprev T R γ c r₀ j n
  choose Lp hLp0 hLp using fun j ↦ reg_piece_lip Pr p κ Nprev T R γ c r₀ j n
  choose Lb hLb using fun j ↦ reg_pieceFam_band Pr p j
  choose Lr hLr0 hLr using fun j ↦ reg_realOm_lip Pr p κ p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), Lr j * (Lp j + Cp j),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hLr0 j) (add_nonneg (hLp0 j) (hCp0 j)), ?_⟩
  intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
  have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
  have heq : (fun x ↦ Raw.omegaPieces Pr p B₁ κ D₁ Nprev t x -
      Raw.omegaPieces Pr p B₂ κ D₂ Nprev t x) =
      fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
        (Pres2.realOm D₁.X p.N (Raw.piece Pr p B₁ κ D₁ Nprev j) t x -
        Pres2.realOm D₂.X p.N (Raw.piece Pr p B₂ κ D₂ Nprev j) t x) := by
    funext x; simp only [Raw.omegaPieces, Finset.sum_sub_distrib]
  rw [heq, ← Analysis.cnormOn_univ, Finset.sum_mul]
  refine cnormOn_sum_le isOpen_univ _
    (fun j x ↦ Pres2.realOm D₁.X p.N (Raw.piece Pr p B₁ κ D₁ Nprev j) t x -
      Pres2.realOm D₂.X p.N (Raw.piece Pr p B₂ κ D₂ Nprev j) t x)
    (fun j _ ↦ ((reg_realOm_pkg h₁ p.N _ (reg_piece_pkg h₁ Nprev j).2.1).1.smooth t ht).sub
      ((reg_realOm_pkg h₂ p.N _ (reg_piece_pkg h₂ Nprev j).2.1).1.smooth t ht₂)) _
    (fun j _ ↦ mul_nonneg (mul_nonneg (hLr0 j) (add_nonneg (hLp0 j) (hCp0 j))) hδ) fun j _ ↦ ?_
  rw [Analysis.cnormOn_univ]
  have hpk₂ : PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂)
      (Raw.piece Pr p B₂ κ D₂ Nprev j).om := by
    rw [htIn]; exact (reg_piece_pkg h₂ Nprev j).2.1
  have hsz₂ : PresSize (Icc B₁.tIn τ) n (Cp j) (Raw.piece Pr p B₂ κ D₂ Nprev j).om := by grind
  have key := hLr j B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose _ _ (Cp j) (Lp j * δ) (hCp0 j)
    (mul_nonneg (hLp0 j) hδ) (hLb j κ B₁ D₁ Nprev j).2 (reg_piece_pkg h₁ Nprev j).2.1 hpk₂
    (hCp j B₁ D₁ τ hT h₁).2.1 hsz₂ (hLp j B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose).2.1 t ht
  have e : Lr j * (Lp j + Cp j) * δ = Lr j * (Lp j * δ + Cp j * δ) := by ring
  rw [e]
  exact key

/-- A function supported in the closed ball of radius `ρ` vanishes outside it. -/
theorem reg_corrCoeff_aux1 {f : R2 → ℝ} {ρ : ℝ} (h : tsupport f ⊆ closedBall (0 : R2) ρ) :
    ∀ x : R2, ρ < ‖x‖ → f x = 0 := by
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hx'
  have := h hx'
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- A continuous function with support in a closed ball is integrable. -/
theorem reg_corrCoeff_aux2 {f : R2 → ℝ} {ρ : ℝ} (hf : Continuous f)
    (h : tsupport f ⊆ closedBall (0 : R2) ρ) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport f) h)

/-- A `C^0` bound is a pointwise bound. -/
theorem reg_corrCoeff_aux3 {f : R2 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : Analysis.cnorm 0 f ≤ ENNReal.ofReal C) (x : R2) :
    |f x| ≤ C := by
  simpa [iteratedPartialDeriv_word] using Analysis.abs_iterPartial_le_of_cnorm_le hC
      h [] (by simp) x

/-- Each member of a `SmoothFam` is continuous. -/
theorem reg_corrCoeff_aux4 {α : Type*} [TopologicalSpace α] {P : Set α} {f : α → R2 → ℝ}
    (hf : SmoothFam P univ f)
    {q : α} (hq : q ∈ P) : Continuous (f q) :=
  (contDiffOn_univ.1 (hf.smooth q hq)).continuous

/-- The correction coefficient is continuous and bounded by `C` under `RegData`, and Lipschitz in
the data: for `δ`-close data the coefficients differ by at most `L δ`. -/
private theorem reg_corrCoeff (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      (∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T → RegData Pr p κ B D τ R γ c r₀ →
        ContinuousOn (Raw.corrCoeff Pr p B κ D Nprev) (Icc B.tIn τ) ∧
        ∀ t ∈ Icc B.tIn τ, |Raw.corrCoeff Pr p B κ D Nprev t| ≤ C) ∧
      (∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
        B₁.Aflat = B₂.Aflat → RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
        ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
          |Raw.corrCoeff Pr p B₁ κ D₁ Nprev t - Raw.corrCoeff Pr p B₂ κ D₂ Nprev t| ≤ L * δ) := by
  obtain ⟨C0, hC0, hS⟩ := reg_omegaPieces_size Pr p κ Nprev T R γ c r₀ 0
  obtain ⟨L0, hL0, hLip⟩ := reg_omegaPieces_lip Pr p κ Nprev T R γ c r₀ 0
  set V : ℝ := (volume (Metric.closedBall (0 : R2) (γ * p.ell))).toReal
  refine ⟨V * C0, V * L0, mul_nonneg ENNReal.toReal_nonneg hC0,
      mul_nonneg ENNReal.toReal_nonneg hL0, ?_, ?_⟩
  · intro B D τ hT h
    obtain ⟨hfam, hsup⟩ := reg_omegaPieces_pkg h Nprev
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change ContinuousOn (fun t ↦ -(∫ x, Raw.omegaPieces Pr p B κ D Nprev t x)) (Icc B.tIn τ)
      exact (continuousOn_integral_fam (γ * p.ell) hfam
        (fun t ht ↦ reg_corrCoeff_aux1 (hsup t ht))).neg
    · change |-(∫ x, Raw.omegaPieces Pr p B κ D Nprev t x)| ≤ V * C0
      rw [abs_neg]
      exact abs_integral_le_of_support _ _ _ (reg_corrCoeff_aux1 (hsup t ht))
        (fun x ↦ reg_corrCoeff_aux3 hC0 (hS B D τ hT h t ht) x)
  · intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    obtain ⟨hfam₁, hsup₁⟩ := reg_omegaPieces_pkg h₁ Nprev
    obtain ⟨hfam₂, hsup₂⟩ := reg_omegaPieces_pkg h₂ Nprev
    have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
    have c₁ := reg_corrCoeff_aux4 hfam₁ ht
    have c₂ := reg_corrCoeff_aux4 hfam₂ ht₂
    change |-(∫ x, Raw.omegaPieces Pr p B₁ κ D₁ Nprev t x) -
        -(∫ x, Raw.omegaPieces Pr p B₂ κ D₂ Nprev t x)|
      ≤ V * L0 * δ
    rw [neg_sub_neg, ← integral_sub (reg_corrCoeff_aux2 c₂ (hsup₂ t ht₂))
        (reg_corrCoeff_aux2 c₁ (hsup₁ t ht)),
      mul_assoc]
    refine abs_integral_le_of_support _ _ _ (fun x hx ↦ ?_) (fun x ↦ ?_)
    · simp only [reg_corrCoeff_aux1 (hsup₁ t ht) x hx,
          reg_corrCoeff_aux1 (hsup₂ t ht₂) x hx, sub_zero]
    · rw [abs_sub_comm]
      exact reg_corrCoeff_aux3 (mul_nonneg hL0 hδ)
          (hLip B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht) x

/-- A corrector bump has finite `C^n` norm on the whole plane. -/
private theorem reg_omegaLayer_aux2 {χ : R2 → ℝ} (hχ : IsCorrectorBump χ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ Analysis.cnormOn univ n χ ≤ ENNReal.ofReal K := by
  have h : Analysis.cnorm n χ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχ.smooth.of_le (by exact_mod_cast le_top)) hχ.compact).ne
  exact ⟨(Analysis.cnorm n χ).toReal, ENNReal.toReal_nonneg,
      by rw [Analysis.cnormOn_univ, ENNReal.ofReal_toReal h]⟩

/-- The layer vorticity is a continuous family of smooth functions supported in the ball of radius
`γ ell` together with the support of the corrector. It is bounded in `C^n` by `C` and Lipschitz in
the data with bound `L δ`. -/
theorem reg_omegaLayer (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      (∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T → RegData Pr p κ B D τ R γ c r₀ →
        SmoothFam (Icc B.tIn τ) univ (Raw.omegaLayer Pr p B κ D Nprev) ∧
        ∀ t ∈ Icc B.tIn τ, tsupport (Raw.omegaLayer Pr p B κ D Nprev t) ⊆
            closedBall (0 : R2) (γ * p.ell) ∪ tsupport Pr.χc ∧
          Analysis.cnorm n (Raw.omegaLayer Pr p B κ D Nprev t) ≤ ENNReal.ofReal C) ∧
      (∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
        B₁.Aflat = B₂.Aflat → RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
        ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
          Analysis.cnorm n (fun x ↦ Raw.omegaLayer Pr p B₁ κ D₁ Nprev t x -
            Raw.omegaLayer Pr p B₂ κ D₂ Nprev t x) ≤
            ENNReal.ofReal (L * δ)) := by
  obtain ⟨Cp, hCp, hSp⟩ := reg_omegaPieces_size Pr p κ Nprev T R γ c r₀ n
  obtain ⟨Lp, hLp, hLipp⟩ := reg_omegaPieces_lip Pr p κ Nprev T R γ c r₀ n
  obtain ⟨Cc, Lc, hCc, hLc, hc1, hc2⟩ := reg_corrCoeff Pr p κ Nprev T R γ c r₀
  obtain ⟨K, hK, hχK⟩ := reg_omegaLayer_aux2 Pr.hχc n
  have hχs : ContDiffOn ℝ ∞ Pr.χc univ := Pr.hχc.smooth.contDiffOn
  refine ⟨Cp + Cc * K, Lp + Lc * K, by positivity, by positivity, ?_, ?_⟩
  · intro B D τ hT h
    obtain ⟨hfam, hsup⟩ := reg_omegaPieces_pkg h Nprev
    obtain ⟨hcont, hcbd⟩ := hc1 B D τ hT h
    refine ⟨?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · change SmoothFam (Icc B.tIn τ) univ
        (fun t x ↦ Raw.omegaPieces Pr p B κ D Nprev t x +
          Raw.corrCoeff Pr p B κ D Nprev t * Pr.χc x)
      exact smoothFam_add isOpen_univ hfam
        (smoothFam_mul isOpen_univ (smoothFam_const univ hcont) (smoothFam_fixed _ _ Pr.hχc.smooth))
    · change tsupport (fun x ↦ Raw.omegaPieces Pr p B κ D Nprev t x +
          Raw.corrCoeff Pr p B κ D Nprev t * Pr.χc x)
        ⊆ _
      exact (reg_thetaLayer_pkg_aux1 _ _).trans
          (union_subset_union (hsup t ht) tsupport_mul_subset_right)
    · change Analysis.cnorm n
        (fun x ↦ Raw.omegaPieces Pr p B κ D Nprev t x +
          Raw.corrCoeff Pr p B κ D Nprev t * Pr.χc x) ≤ _
      rw [← Analysis.cnormOn_univ]
      have h1 : Analysis.cnormOn univ n (Raw.omegaPieces Pr p B κ D Nprev t) ≤
          ENNReal.ofReal Cp := by
        rw [Analysis.cnormOn_univ]; exact hSp B D τ hT h t ht
      have h2 := cnormOn_const_mul_le (Raw.corrCoeff Pr p B κ D Nprev t) hχK
      refine (cnormOn_add_le isOpen_univ (hfam.smooth t ht) (contDiffOn_const.mul hχs) hCp
        (mul_nonneg (abs_nonneg _) hK) h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [hcbd t ht]
  · intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    obtain ⟨hfam₁, -⟩ := reg_omegaPieces_pkg h₁ Nprev
    obtain ⟨hfam₂, -⟩ := reg_omegaPieces_pkg h₂ Nprev
    have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
    have heq : (fun x ↦ Raw.omegaLayer Pr p B₁ κ D₁ Nprev t x -
        Raw.omegaLayer Pr p B₂ κ D₂ Nprev t x) =
        fun x ↦ (Raw.omegaPieces Pr p B₁ κ D₁ Nprev t x - Raw.omegaPieces Pr p B₂ κ D₂ Nprev t x) +
          (Raw.corrCoeff Pr p B₁ κ D₁ Nprev t - Raw.corrCoeff Pr p B₂ κ D₂ Nprev t) * Pr.χc x := by
      funext x; simp only [Raw.omegaLayer]; ring
    rw [heq, ← Analysis.cnormOn_univ]
    have h1 : Analysis.cnormOn univ n
        (fun x ↦ Raw.omegaPieces Pr p B₁ κ D₁ Nprev t x - Raw.omegaPieces Pr p B₂ κ D₂ Nprev t x) ≤
          ENNReal.ofReal (Lp * δ) := by
      rw [Analysis.cnormOn_univ]; exact hLipp B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    have h2 := cnormOn_const_mul_le
      (Raw.corrCoeff Pr p B₁ κ D₁ Nprev t - Raw.corrCoeff Pr p B₂ κ D₂ Nprev t) hχK
    refine (cnormOn_add_le isOpen_univ ((hfam₁.smooth t ht).sub (hfam₂.smooth t ht₂))
      (contDiffOn_const.mul hχs) (mul_nonneg hLp hδ) (mul_nonneg (abs_nonneg _) hK) h1 h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := hc2 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht
    nlinarith

/-- The Biot–Savart law is additive on smooth compactly supported vorticities. -/
private theorem reg_uLayer_aux1 {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : R2) (i : Fin 2) :
    biotSavart (fun y ↦ f y - g y) x i = biotSavart f x i - biotSavart g x i := by
  have hP := Lit.potential_theory_R2
  have hint : ∀ {h : R2 → ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      Integrable (fun y ↦ h y • Kker (x - y)) := by
    intro h hh hhc
    have := (hhc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] R2 →L[ℝ] R2)
      hh.continuous biotSavart_kernel_aux6.2 x).integrable
    simpa only [ContinuousLinearMap.lsmul_apply] using this
  rw [biotSavart_kernel hP _ (hf.sub hg) (hfc.sub hgc) x, biotSavart_kernel hP f hf hfc x,
    biotSavart_kernel hP g hg hgc x]
  simp only [sub_smul]
  rw [integral_sub (hint hf hfc) (hint hg hgc), PiLp.sub_apply]

/-- The support of a difference lies in the union of the supports. -/
theorem reg_uLayer_aux2 (f g : R2 → ℝ) : tsupport (fun x ↦ f x - g x) ⊆
    tsupport f ∪ tsupport g := by
  rw [tsupport, tsupport, tsupport, ← closure_union]
  exact closure_mono (Function.support_sub f g)

/-- Both components of the layer velocity are continuous families of smooth functions, bounded in
`C^n` by `C` and Lipschitz in the data with bound `L δ`. -/
theorem reg_uLayer (Pr : Profiles) (p : LayerParams)
    (κ Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      (∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T → RegData Pr p κ B D τ R γ c r₀ →
        ∀ i : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t x ↦ Raw.uLayer Pr p B κ D Nprev t x i) ∧
          ∀ t ∈ Icc B.tIn τ, Analysis.cnorm n (fun x ↦ Raw.uLayer Pr p B κ D Nprev t x i) ≤
            ENNReal.ofReal C) ∧
      (∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
        B₁.Aflat = B₂.Aflat → RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
        ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ, ∀ i : Fin 2,
          Analysis.cnorm n (fun x ↦ Raw.uLayer Pr p B₁ κ D₁ Nprev t x i -
            Raw.uLayer Pr p B₂ κ D₂ Nprev t x i) ≤
            ENNReal.ofReal (L * δ)) := by
  obtain ⟨Cw, Lw, hCw, hLw, hw1, hw2⟩ := reg_omegaLayer Pr p κ Nprev T R γ c r₀ n
  obtain ⟨rχ, hrχ⟩ : ∃ r, tsupport Pr.χc ⊆ closedBall (0 : R2) r :=
    Pr.hχc.compact.isBounded.subset_closedBall 0
  set ρ : ℝ := max (max (γ * p.ell) rχ) 0 + 1
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (le_max_right _ _))
  have hγρ : γ * p.ell < ρ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hrρ : rχ < ρ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hsub : closedBall (0 : R2) (γ * p.ell) ∪ tsupport Pr.χc ⊆ ball (0 : R2) ρ :=
    union_subset (closedBall_subset_ball hγρ) (hrχ.trans (closedBall_subset_ball hrρ))
  refine ⟨2 * ρ * Cw, 2 * ρ * Lw, by positivity, by positivity, ?_, ?_⟩
  · intro B D τ hT h i
    obtain ⟨hfam, hrest⟩ := hw1 B D τ hT h
    have hsB : ∀ t ∈ Icc B.tIn τ, tsupport (Raw.omegaLayer Pr p B κ D Nprev t) ⊆ ball (0 : R2) ρ :=
      fun t ht ↦ (hrest t ht).1.trans hsub
    refine ⟨smoothFam_biotSavart ρ hfam hsB i, fun t ht ↦ ?_⟩
    change Analysis.cnorm n (fun x ↦ biotSavart (Raw.omegaLayer Pr p B κ D Nprev t) x i) ≤ _
    exact Analysis.cnorm_le_of_forall_le fun w hw x ↦
      biotSavart_iterPartial_bound _ ρ Cw n (contDiffOn_univ.1 (hfam.smooth t ht))
        (hsB t ht) hρ0 hCw
        (hrest t ht).2 w hw x i
  · intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht i
    obtain ⟨hfam₁, hrest₁⟩ := hw1 B₁ D₁ τ hT h₁
    obtain ⟨hfam₂, hrest₂⟩ := hw1 B₂ D₂ τ (htIn ▸ hT) h₂
    have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
    have hs₁ := (hrest₁ t ht).1.trans hsub
    have hs₂ := (hrest₂ t ht₂).1.trans hsub
    have hd₁ := contDiffOn_univ.1 (hfam₁.smooth t ht)
    have hd₂ := contDiffOn_univ.1 (hfam₂.smooth t ht₂)
    have heq : (fun x ↦ Raw.uLayer Pr p B₁ κ D₁ Nprev t x i - Raw.uLayer Pr p B₂ κ D₂ Nprev t x i) =
        fun x ↦ biotSavart (fun y ↦ Raw.omegaLayer Pr p B₁ κ D₁ Nprev t y -
          Raw.omegaLayer Pr p B₂ κ D₂ Nprev t y) x i := by
      funext x
      exact (reg_uLayer_aux1 hd₁ hd₂ (hasCompactSupport_of_tsupport_subset_ball hs₁)
          (hasCompactSupport_of_tsupport_subset_ball hs₂) x i).symm
    rw [heq, mul_assoc]
    exact Analysis.cnorm_le_of_forall_le fun w hw x ↦
      biotSavart_iterPartial_bound _ ρ (Lw * δ) n (hd₁.sub hd₂)
        ((reg_uLayer_aux2 _ _).trans (union_subset hs₁ hs₂)) hρ0 (mul_nonneg hLw hδ)
        (hw2 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose t ht) w hw x i

end Evolution
end BoussinesqBlowup
