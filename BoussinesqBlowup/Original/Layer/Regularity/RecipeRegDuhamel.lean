/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Analysis.LinearComp
import BoussinesqBlowup.Original.Analysis.TimeIntegral
import BoussinesqBlowup.Original.Analysis.PolyFam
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Regularity of the main piece, the Duhamel integral and the realised fields

The facts of `BoussinesqBlowup.Layer.Regularity.RecipeReg` for the solution operator, carried to the
other steps of the raw recipe. The seed mode is packaged and bounded (`reg_seedMode_pkg`,
`reg_seedMode_size`). The main piece, the Duhamel integral and the realised temperature and
vorticity are each packaged (`_pkg`), bounded in `C^n` (`_size`) and Lipschitz in the data and the
input (`_lip`). The realised fields `Pres2.realTh` and `Pres2.realOm` are supported in the closed
ball of radius `γ ell`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- The seed mode is packaged on any time set, with supports in the support of the seed profile
`Pr.f (y / ell)`. -/
theorem reg_seedMode_pkg (Pr : Profiles) (p : LayerParams) (I : Set ℝ) :
    PresPkg I (fun _ ↦ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))) (seedMode Pr p).th ∧
      PresPkg I (fun _ ↦ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))) (seedMode Pr p).om := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
    (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
  have hz : SmoothFam I univ (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) :=
    smoothFam_fixed I univ (g := fun _ ↦ (0 : ℝ)) contDiff_const
  have hts0 : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := tsupport_zero
  constructor
  · refine ⟨fun l q ↦ ?_, fun l q s _ ↦ ?_, fun l hl q s _ x ↦ ?_⟩
    · by_cases hc : l = 1 ∧ q = 0
      · have e : (seedMode Pr p).th.g l q = fun _ x ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) := by
          funext t x; simp [seedMode, hc]
        rw [e]; exact smoothFam_fixed I univ hf
      · have e : (seedMode Pr p).th.g l q = fun _ _ ↦ (0 : ℝ) := by
          funext t x; simp [seedMode, hc]
        rw [e]; exact hz
    · by_cases hc : l = 1 ∧ q = 0
      · have e : (seedMode Pr p).th.g l q s = fun x ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) := by
          funext x; simp [seedMode, hc]
        rw [e]
        refine closure_mono fun x hx ↦ ?_
        rw [Function.mem_support] at hx ⊢
        contrapose! hx
        simp [hx]
      · have e : (seedMode Pr p).th.g l q s = fun _ ↦ (0 : ℝ) := by
          funext x; simp [seedMode, hc]
        rw [e, hts0]; exact Set.empty_subset _
    · change 1 < l at hl
      have hl1 : l ≠ 1 := by omega
      simp [seedMode, hl1]
  · refine ⟨fun _ _ ↦ hz, fun l q s _ ↦ ?_, fun l _ q s _ x ↦ rfl⟩
    change tsupport (fun _ : R2 ↦ (0 : ℝ)) ⊆ _
    rw [hts0]; exact Set.empty_subset _

/-- The seed mode has bounded coefficients in `C^n`, with a constant independent of the time set. -/
theorem reg_seedMode_size (Pr : Profiles) (p : LayerParams) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Set ℝ, PresSize I n C (seedMode Pr p).th ∧
    PresSize I n C (seedMode Pr p).om := by
  set g : R2 → ℝ := fun x ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) with hg
  have hf : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
  have hNpos : 0 < p.N := p.N_pos
  have hell : p.ell ≠ 0 := by unfold LayerParams.ell; exact (Real.rpow_pos_of_pos hNpos _).ne'
  have hc : HasCompactSupport g := by
    have h1 : HasCompactSupport (fun x : R2 ↦ Pr.f (p.ell⁻¹ • x)) :=
      Pr.hf.smooth.compact.comp_smul (inv_ne_zero hell)
    have h2 : HasCompactSupport (fun x : R2 ↦ p.thetaSeed * Pr.f (p.ell⁻¹ • x)) := h1.mul_left
    exact h2.neg
  have hfin : Analysis.cnorm n g ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hf.of_le (by exact_mod_cast le_top)) hc).ne
  have hzero : Analysis.cnorm n (fun _ : R2 ↦ (0 : ℝ)) ≤
      ENNReal.ofReal (Analysis.cnorm n g).toReal :=
    Analysis.cnorm_le_of_forall_le fun w _ x ↦ by
      rw [Analysis.iterPartial_zero w]; simp
  have hgle : Analysis.cnorm n g ≤ ENNReal.ofReal (Analysis.cnorm n g).toReal :=
    (ENNReal.ofReal_toReal hfin).ge
  refine ⟨(Analysis.cnorm n g).toReal, ENNReal.toReal_nonneg, fun I ↦
      ⟨fun l q s _ ↦ ?_, fun _ _ s _ ↦ ?_⟩⟩
  · by_cases hcs : l = 1 ∧ q = 0
    · have e : (seedMode Pr p).th.g l q s = g := by funext x; simp [seedMode, hcs, hg]
      rw [e]; exact hgle
    · have e : (seedMode Pr p).th.g l q s = fun _ ↦ (0 : ℝ) := by funext x; simp [seedMode, hcs]
      rw [e]; exact hzero
  · exact hzero

/-- The coefficients of a packaged presentation are smooth at every time of `I`. -/
theorem reg_mainPiece_pkg_aux_coef {I : Set ℝ} {K : ℝ → Set R2} {Pq : Analysis.Pres}
    (hQ : PresPkg I K Pq)
    (l : ℕ) (q : Fin 2) {s : ℝ} (hsI : s ∈ I) : ContDiff ℝ ∞ (Pq.coef l q s) := by
  by_cases hl : l ≤ Pq.L
  · have he : Pq.coef l q s = Pq.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
    rw [he]; exact contDiffOn_univ.1 ((hQ.fam l q).smooth s hsI)
  · have he : Pq.coef l q s = fun _ ↦ (0 : ℝ) := by funext x; simp [Analysis.Pres.coef, hl]
    rw [he]; exact contDiff_const

/-- The main piece written out: the ramp times the entries of `R̂(t, tIn)` applied to the seed
coefficients at the back label `Φ(tIn, t) x`, with the vorticity scaled by `ν l`. -/
theorem reg_mainPiece_pkg_aux_eq (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ) {M : ℕ}
    (D : KinData M) (Nprev : ℝ) (l : ℕ) (q : Fin 2) :
    (Raw.mainPiece Pr p B κ D Nprev).th.g l q = (fun t x ↦ ramp Pr B Nprev t *
      (D.Rhat t B.tIn (e 0) 0 * (seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x) +
        D.Rhat t B.tIn (e 1) 0 * ((seedMode Pr p).om.coef l q B.tIn
          (D.Phi B.tIn t x) / (B.nu κ p.N * l)))) ∧
    (Raw.mainPiece Pr p B κ D Nprev).om.g l q = (fun t x ↦ ramp Pr B Nprev t *
      ((B.nu κ p.N * l) * (D.Rhat t B.tIn (e 0) 1 * (seedMode Pr p).th.coef l q B.tIn
        (D.Phi B.tIn t x) +
        D.Rhat t B.tIn (e 1) 1 * ((seedMode Pr p).om.coef l q B.tIn
          (D.Phi B.tIn t x) / (B.nu κ p.N * l))))) := by
  constructor
  · funext t x
    simp only [Raw.mainPiece, Pres2.smulTime, Analysis.Pres.smulFun, Raw.solOp, Raw.solOpPair,
        KinData.backLabel,
      reg_solOp_pkg_aux_lin]
  · funext t x
    simp only [Raw.mainPiece, Pres2.smulTime, Analysis.Pres.smulFun, Raw.solOp, Raw.solOpPair,
        KinData.backLabel,
      reg_solOp_pkg_aux_lin]

/-- Under `RegData` the main piece is packaged on `[tIn, τ]` with the transported seed support. -/
theorem reg_mainPiece_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (Nprev : ℝ) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.mainPiece Pr p B κ D Nprev).th ∧
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.mainPiece Pr p B κ D Nprev).om := by
  set I := Icc B.tIn τ
  have htin : B.tIn ∈ I := ⟨le_rfl, h.tIn_le⟩
  have hA : ContinuousOn (fun t : ℝ ↦ D.Phi B.tIn t) I :=
    h.Phi_cont.comp (f := fun t : ℝ ↦ (B.tIn, t)) (continuousOn_const.prodMk continuousOn_id)
      (fun t ht ↦ Set.mk_mem_prod htin ht)
  have hR : ∀ i j : Fin 2, ContinuousOn (fun t : ℝ ↦ D.Rhat t B.tIn (e j) i) I := by
    intro i j
    have h1 : ContinuousOn (fun t : ℝ ↦ D.Rhat t B.tIn) I :=
      h.Rhat_cont.comp (f := fun t : ℝ ↦ (t, B.tIn)) (continuousOn_id.prodMk continuousOn_const)
        (fun t ht ↦ Set.mk_mem_prod ht htin)
    exact (Analysis.differentiable_coord i).continuous.comp_continuousOn
        (h1.clm_apply continuousOn_const)
  have hw : ContinuousOn (ramp Pr B Nprev) I := by
    have : Continuous (ramp Pr B Nprev) := by
      change Continuous fun t ↦ Pr.wb (Nprev * (t - B.tIn))
      exact Pr.hw.smooth.continuous.comp (by fun_prop)
    exact this.continuousOn
  obtain ⟨hsθ, hsω⟩ := reg_seedMode_pkg Pr p I
  have hcθ : ∀ (l : ℕ) (q : Fin 2),
      SmoothFam I univ (fun (_ : ℝ) x ↦ (seedMode Pr p).th.coef l q B.tIn x) :=
    fun l q ↦ smoothFam_fixed I univ (reg_mainPiece_pkg_aux_coef hsθ l q htin)
  have hcω : ∀ (l : ℕ) (q : Fin 2),
      SmoothFam I univ (fun (_ : ℝ) x ↦ (seedMode Pr p).om.coef l q B.tIn x) :=
    fun l q ↦ smoothFam_fixed I univ (reg_mainPiece_pkg_aux_coef hsω l q htin)
  have hcl : ∀ t : ℝ, IsClosed (Raw.seedSupp Pr p B D t) := fun t ↦
    (isClosed_tsupport _).preimage (D.Phi B.tIn t).continuous
  have key : ∀ (l : ℕ) (q : Fin 2) (t : ℝ) (x : R2), x ∉ Raw.seedSupp Pr p B D t →
      (seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x) = 0 ∧
        (seedMode Pr p).om.coef l q B.tIn (D.Phi B.tIn t x) = 0 := by
    intro l q t x hx
    have hy : D.Phi B.tIn t x ∉ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) := hx
    constructor
    · by_contra h1
      exact hy ((hsθ.supp l q B.tIn htin) (subset_tsupport _ (reg_solOp_pkg_aux_coef_ne h1)))
    · by_contra h1
      exact hy ((hsω.supp l q B.tIn htin) (subset_tsupport _ (reg_solOp_pkg_aux_coef_ne h1)))
  have hLθ : ∀ l : ℕ, (Raw.mainPiece Pr p B κ D Nprev).th.L < l →
      ¬ l ≤ (seedMode Pr p).th.L ∧ ¬ l ≤ (seedMode Pr p).om.L := by
    intro l hl
    change max 1 0 < l at hl
    exact ⟨by change ¬ l ≤ 1; omega, by change ¬ l ≤ 0; omega⟩
  have hLω : ∀ l : ℕ, (Raw.mainPiece Pr p B κ D Nprev).om.L < l →
      ¬ l ≤ (seedMode Pr p).th.L ∧ ¬ l ≤ (seedMode Pr p).om.L := by
    intro l hl
    change max 1 0 < l at hl
    exact ⟨by change ¬ l ≤ 1; omega, by change ¬ l ≤ 0; omega⟩
  constructor
  · refine ⟨fun l q ↦ ?_, fun l q t _ ↦ ?_, fun l hl q t _ x ↦ ?_⟩
    · rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).1]
      exact smoothFam_mul isOpen_univ (smoothFam_const univ hw)
        (smoothFam_add isOpen_univ (reg_solOp_pkg_aux_fam (hcθ l q) hA (hR 0 0))
          (reg_solOp_pkg_aux_famdiv (hcω l q) hA (hR 0 1) _))
    · rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).1]
      refine closure_minimal (fun x hx ↦ ?_) (hcl t)
      by_contra hy
      obtain ⟨h1, h2⟩ := key l q t x hy
      apply hx
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := hLθ l hl
      rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).1]
      simp [Analysis.Pres.coef, h1, h2]
  · refine ⟨fun l q ↦ ?_, fun l q t _ ↦ ?_, fun l hl q t _ x ↦ ?_⟩
    · rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).2]
      exact smoothFam_mul isOpen_univ (smoothFam_const univ hw)
        (smoothFam_mul isOpen_univ (smoothFam_const univ continuousOn_const)
          (smoothFam_add isOpen_univ (reg_solOp_pkg_aux_fam (hcθ l q) hA (hR 1 0))
            (reg_solOp_pkg_aux_famdiv (hcω l q) hA (hR 1 1) _)))
    · rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).2]
      refine closure_minimal (fun x hx ↦ ?_) (hcl t)
      by_contra hy
      obtain ⟨h1, h2⟩ := key l q t x hy
      apply hx
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := hLω l hl
      rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).2]
      simp [Analysis.Pres.coef, h1, h2]

/-- The seed mode has zero vorticity coefficients and temperature only in harmonic `1`. -/
theorem reg_mainPiece_size_aux_seed (Pr : Profiles) (p : LayerParams) (l : ℕ) (q : Fin 2) (s : ℝ) :
    ((seedMode Pr p).om.coef l q s = fun _ ↦ 0) ∧
    (l ≠ 1 → (seedMode Pr p).th.coef l q s = fun _ ↦ 0) := by
  constructor
  · funext y; simp [seedMode, Analysis.Pres.coef, Analysis.Pres.zero]
  · intro hl; funext y; simp [seedMode, Analysis.Pres.coef, hl]

/-- The main piece is bounded in `C^n`, uniformly over data with `RegData` on intervals of length at
most `T`. -/
theorem reg_mainPiece_size (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ →
      PresSize (Icc B.tIn τ) n C (Raw.mainPiece Pr p B κ D Nprev).th ∧
      PresSize (Icc B.tIn τ) n C (Raw.mainPiece Pr p B κ D Nprev).om := by
  obtain ⟨C₁, hC₁, hcomp⟩ := cnorm_compLinear_le n
  obtain ⟨Cs, hCs0, hsize⟩ := reg_seedMode_size Pr p n
  set W : ℝ := |p.N| * Real.sqrt |κ| with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨|R| * (1 + W) * (C₁ * (1 + |γ|) ^ n * Cs), by positivity, ?_⟩
  intro B D τ _ h
  set I := Icc B.tIn τ
  have htin : B.tIn ∈ I := ⟨le_rfl, h.tIn_le⟩
  obtain ⟨hsθ, -⟩ := reg_seedMode_pkg Pr p I
  have hR0 : 0 ≤ R := h.R_nonneg
  have hRabs : |R| = R := abs_of_nonneg hR0
  have hγ0 : (0 : ℝ) ≤ γ := zero_le_one.trans h.γ_one
  have hγabs : |γ| = γ := abs_of_nonneg hγ0
  have hν : |B.nu κ p.N| ≤ W := by
    rw [hW]
    unfold Background.nu
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((div_le_self h.κ_pos.le h.Aflat).trans (le_abs_self κ))) (abs_nonneg _)
  set K : ℝ := C₁ * (1 + |γ|) ^ n * Cs with hK
  have hK0 : 0 ≤ K := by positivity
  have hGΦ : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ I,
      Analysis.cnorm n (fun x ↦ (seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x)) ≤
        ENNReal.ofReal K := by
    intro l q t ht
    obtain ⟨hGs, hGb⟩ := reg_solOp_size_aux_coef hsθ (hsize I).1 hCs0 l q htin
    refine (hcomp _ hGs (D.Phi B.tIn t) Cs hCs0 hGb).trans (ENNReal.ofReal_le_ofReal ?_)
    have hA : ‖D.Phi B.tIn t‖ ≤ γ := h.Phi_bd B.tIn htin t ht
    rw [hK, hγabs]
    gcongr
  have hfinal : ∀ (a : ℝ), |a| ≤ R * (1 + W) → ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ I,
      Analysis.cnorm n (fun x ↦ a * (seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x)) ≤
        ENNReal.ofReal (|R| * (1 + W) * (C₁ * (1 + |γ|) ^ n * Cs)) := by
    intro a ha l q t ht
    refine (Layer.cnorm_const_mul_le_of_le hK0 (hGΦ l q t ht) a).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hRabs, ← hK]
    exact mul_le_mul_of_nonneg_right ha hK0
  constructor
  · intro l q t ht
    obtain ⟨hr0, hr1⟩ := ramp_mem_Icc Pr B Nprev t
    have e1 : (Raw.mainPiece Pr p B κ D Nprev).th.g l q t = fun x ↦
        (ramp Pr B Nprev t * D.Rhat t B.tIn (e 0) 0) * (seedMode Pr p).th.coef l q B.tIn
          (D.Phi B.tIn t x) := by
      rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).1]
      funext x
      rw [(reg_mainPiece_size_aux_seed Pr p l q B.tIn).1]
      ring
    rw [e1]
    refine hfinal _ ?_ l q t ht
    have h00 : |D.Rhat t B.tIn (e 0) 0| ≤ R :=
      (cnorm_compLinear_le_aux_entry (D.Rhat t B.tIn) 0 0).trans (h.Rhat_bd t ht B.tIn htin)
    rw [abs_mul, abs_of_nonneg hr0]
    calc ramp Pr B Nprev t * |D.Rhat t B.tIn (e 0) 0| ≤ 1 * R := by gcongr
      _ ≤ R * (1 + W) := by nlinarith
  · intro l q t ht
    obtain ⟨hr0, hr1⟩ := ramp_mem_Icc Pr B Nprev t
    have e2 : (Raw.mainPiece Pr p B κ D Nprev).om.g l q t = fun x ↦
        (ramp Pr B Nprev t * (B.nu κ p.N * l) * D.Rhat t B.tIn (e 0) 1) *
          (seedMode Pr p).th.coef l q B.tIn (D.Phi B.tIn t x) := by
      rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).2]
      funext x
      rw [(reg_mainPiece_size_aux_seed Pr p l q B.tIn).1]
      ring
    rw [e2]
    by_cases hl : l = 1
    · subst hl
      refine hfinal _ ?_ 1 q t ht
      have h01 : |D.Rhat t B.tIn (e 0) 1| ≤ R :=
        (cnorm_compLinear_le_aux_entry (D.Rhat t B.tIn) 0 1).trans (h.Rhat_bd t ht B.tIn htin)
      rw [abs_mul, abs_mul, abs_of_nonneg hr0, Nat.cast_one, mul_one]
      calc ramp Pr B Nprev t * |B.nu κ p.N| * |D.Rhat t B.tIn (e 0) 1| ≤ 1 * W * R := by gcongr
        _ ≤ R * (1 + W) := by nlinarith
    · rw [(reg_mainPiece_size_aux_seed Pr p l q B.tIn).2 hl]
      refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
      have e0 : (fun x : R2 ↦ ramp Pr B Nprev t * (B.nu κ p.N * ↑l) * D.Rhat t B.tIn (e 0) 1 *
          (fun _ : R2 ↦ (0 : ℝ)) x) = fun _ ↦ 0 := by funext y; simp
      rw [e0, Analysis.iterPartial_zero w]
      simp only [abs_zero]
      positivity

/-- The seed profile `Pr.f (y / ell)` is supported in the closed ball of radius `ell`. -/
theorem reg_mainPiece_lip_aux_seedBall (Pr : Profiles) (p : LayerParams) :
    tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) ⊆ Metric.closedBall (0 : R2) p.ell := by
  have hNpos : 0 < p.N := p.N_pos
  have hell : 0 < p.ell := by unfold LayerParams.ell; exact Real.rpow_pos_of_pos hNpos _
  intro y hy
  have hsub : tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) ⊆
      (fun y : R2 ↦ p.ell⁻¹ • y) ⁻¹' tsupport Pr.f :=
    closure_minimal (fun y hy ↦ subset_closure (by simpa using hy))
      ((isClosed_tsupport _).preimage (continuous_const_smul _))
  have h1 := Pr.hf.smooth.support_subset (hsub hy)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hell,
    inv_mul_lt_iff₀ hell, mul_one] at h1
  exact mem_closedBall_zero_iff.2 h1.le

/-- The support of a coefficient `coef` lies in the support of the underlying function `g`. -/
theorem reg_mainPiece_lip_aux_coefSupp (Pq : Analysis.Pres) (l : ℕ) (q : Fin 2) (s : ℝ) :
    tsupport (Pq.coef l q s) ⊆ tsupport (Pq.g l q s) := by
  by_cases hl : l ≤ Pq.L
  · have he : Pq.coef l q s = Pq.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
    rw [he]
  · have he : Pq.coef l q s = fun _ ↦ (0 : ℝ) := by funext x; simp [Analysis.Pres.coef, hl]
    rw [he]
    have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := tsupport_zero
    rw [this]; exact Set.empty_subset _

/-- Under `RegData`, `‖x‖ ≤ γ ‖Φ(tIn, t) x‖`. -/
theorem reg_mainPiece_lip_aux_inv {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) {t : ℝ} (ht : t ∈ Icc B.tIn τ) (x : R2) :
    ‖x‖ ≤ γ * ‖D.Phi B.tIn t x‖ := by
  have htin : B.tIn ∈ Icc B.tIn τ := ⟨le_rfl, h.tIn_le⟩
  have hc := h.Phi_cocycle t ht B.tIn htin t ht
  have hx : D.Phi t B.tIn (D.Phi B.tIn t x) = x := by
    have := DFunLike.congr_fun hc x
    rw [ContinuousLinearMap.comp_apply, h.Phi_id t ht] at this
    simpa using this
  calc ‖x‖ = ‖D.Phi t B.tIn (D.Phi B.tIn t x)‖ := by rw [hx]
    _ ≤ ‖D.Phi t B.tIn‖ * ‖D.Phi B.tIn t x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ γ * ‖D.Phi B.tIn t x‖ :=
      mul_le_mul_of_nonneg_right (h.Phi_bd t ht B.tIn htin) (norm_nonneg _)

/-- A telescoping `C^n` bound for `a₁ G(A₁ x) - a₂ G(A₂ x)`: at most `|a₁ - a₂| K₁ + |a₂| K₂`, where
`K₁` bounds `G ∘ A₁` and `K₂` bounds `G ∘ A₁ - G ∘ A₂`. -/
theorem reg_mainPiece_lip_aux_tele {n : ℕ} {G : R2 → ℝ} (hG : ContDiff ℝ ∞ G) (A₁ A₂ : R2 →L[ℝ] R2)
    (a₁ a₂ K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h1 : Analysis.cnorm n (fun x ↦ G (A₁ x)) ≤ ENNReal.ofReal K₁)
    (h2 : Analysis.cnorm n (fun x ↦ G (A₁ x) - G (A₂ x)) ≤ ENNReal.ofReal K₂) :
    Analysis.cnorm n (fun x ↦ a₁ * G (A₁ x) - a₂ * G (A₂ x)) ≤
      ENNReal.ofReal (|a₁ - a₂| * K₁ + |a₂| * K₂) := by
  have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (n : ℕ∞) f := fun hf ↦
    hf.of_le (by exact_mod_cast le_top)
  have hs1 : ContDiff ℝ ∞ (fun x ↦ G (A₁ x)) := hG.comp A₁.contDiff
  have hs2 : ContDiff ℝ ∞ (fun x ↦ G (A₂ x)) := hG.comp A₂.contDiff
  have e : (fun x ↦ a₁ * G (A₁ x) - a₂ * G (A₂ x)) =
      fun x ↦ (a₁ - a₂) * G (A₁ x) + a₂ * (G (A₁ x) - G (A₂ x)) := by grind
  rw [e]
  refine (Analysis.cnorm_add_le (hcast (contDiff_const.mul hs1))
      (hcast (contDiff_const.mul (hs1.sub hs2)))).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (Layer.cnorm_const_mul_le_of_le hK₁ h1 _)
    (Layer.cnorm_const_mul_le_of_le hK₂ h2 _)

/-- The main piece is Lipschitz in the data. There is `L` such that for two data sets with `RegData`
that are `δ`-close, the main pieces differ by at most `L δ` in `C^n`. -/
theorem reg_mainPiece_lip (Pr : Profiles) (p : LayerParams) (κ Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.mainPiece Pr p B₁ κ D₁ Nprev).th
        (Raw.mainPiece Pr p B₂ κ D₂ Nprev).th ∧
      PresDiff (Icc B₁.tIn τ) n (L * δ) (Raw.mainPiece Pr p B₁ κ D₁ Nprev).om
        (Raw.mainPiece Pr p B₂ κ D₂ Nprev).om := by
  obtain ⟨C₁, hC₁, hcomp⟩ := cnorm_compLinear_le n
  obtain ⟨C₂, hC₂, hsub⟩ := cnorm_compLinear_sub_le n
  obtain ⟨Cs, hCs0, hsize⟩ := reg_seedMode_size Pr p n
  obtain ⟨Cs', hCs0', hsize'⟩ := reg_seedMode_size Pr p (n + 1)
  have hNpos : 0 < p.N := p.N_pos
  have hell : 0 < p.ell := by unfold LayerParams.ell; exact Real.rpow_pos_of_pos hNpos _
  set W : ℝ := |p.N| * Real.sqrt |κ| with hW
  have hW0 : 0 ≤ W := by positivity
  set K₁ : ℝ := C₁ * (1 + |γ|) ^ n * Cs with hK₁
  set K₂ : ℝ := C₂ * (1 + |γ| + |γ|) ^ n * (1 + |γ| * p.ell) * Cs' with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨(1 + W) * K₁ + |R| * (1 + W) * K₂, by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ _ htin hAf h₁ h₂ δ hδ hcl
  set I := Icc B₁.tIn τ
  have htin₁ : B₁.tIn ∈ I := ⟨le_rfl, h₁.tIn_le⟩
  have htin₂ : B₂.tIn ∈ Icc B₂.tIn τ := ⟨le_rfl, h₂.tIn_le⟩
  have hI₂ : ∀ {s : ℝ}, s ∈ I → s ∈ Icc B₂.tIn τ := fun hs ↦ by rw [← htin]; exact hs
  have hR0 : 0 ≤ R := h₁.R_nonneg
  have hRabs : |R| = R := abs_of_nonneg hR0
  have hγ0 : (0 : ℝ) ≤ γ := zero_le_one.trans h₁.γ_one
  have hγabs : |γ| = γ := abs_of_nonneg hγ0
  have hν : |B₁.nu κ p.N| ≤ W := by
    rw [hW]
    unfold Background.nu
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((div_le_self h₁.κ_pos.le h₁.Aflat).trans (le_abs_self κ))) (abs_nonneg _)
  have hν₂ : B₂.nu κ p.N = B₁.nu κ p.N := by simp only [Background.nu, hAf]
  have hramp : ∀ t, ramp Pr B₂ Nprev t = ramp Pr B₁ Nprev t := fun t ↦ by simp only [ramp, htin]
  obtain ⟨hsθ, -⟩ := reg_seedMode_pkg Pr p I
  set G : ℕ → Fin 2 → R2 → ℝ := fun l q ↦ (seedMode Pr p).th.coef l q B₁.tIn with hGdef
  have hGs : ∀ l q, ContDiff ℝ ∞ (G l q) :=
    fun l q ↦ (reg_solOp_size_aux_coef hsθ (hsize I).1 hCs0 l q htin₁).1
  have hGb : ∀ l q, Analysis.cnorm n (G l q) ≤ ENNReal.ofReal Cs := fun l q ↦
    (reg_solOp_size_aux_coef hsθ (hsize I).1 hCs0 l q htin₁).2
  have hGb' : ∀ l q, Analysis.cnorm (n + 1) (G l q) ≤ ENNReal.ofReal Cs' := fun l q ↦
    (reg_solOp_size_aux_coef hsθ (hsize' I).1 hCs0' l q htin₁).2
  have hGsupp : ∀ l q, tsupport (G l q) ⊆ Metric.closedBall (0 : R2) p.ell := fun l q ↦
    ((reg_mainPiece_lip_aux_coefSupp _ l q _).trans (hsθ.supp l q B₁.tIn htin₁)).trans
      (reg_mainPiece_lip_aux_seedBall Pr p)
  have hmain : ∀ (a₁ a₂ : ℝ), |a₁ - a₂| ≤ (1 + W) * δ → |a₂| ≤ R * (1 + W) →
      ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ I,
      Analysis.cnorm n (fun x ↦ a₁ * G l q (D₁.Phi B₁.tIn t x) - a₂ * G l q (D₂.Phi B₁.tIn t x)) ≤
        ENNReal.ofReal (((1 + W) * K₁ + |R| * (1 + W) * K₂) * δ) := by
    intro a₁ a₂ ha hb l q t ht
    have hA₁ : ‖D₁.Phi B₁.tIn t‖ ≤ γ := h₁.Phi_bd B₁.tIn htin₁ t ht
    have hA₂ : ‖D₂.Phi B₁.tIn t‖ ≤ γ := by
      have := h₂.Phi_bd B₂.tIn htin₂ t (hI₂ ht); rwa [← htin] at this
    have hdA : ‖D₁.Phi B₁.tIn t - D₂.Phi B₁.tIn t‖ ≤ δ := hcl.Phi B₁.tIn htin₁ t ht
    have hinv₁ : ∀ x : R2, ‖x‖ ≤ γ * ‖D₁.Phi B₁.tIn t x‖ :=
      fun x ↦ reg_mainPiece_lip_aux_inv h₁ ht x
    have hinv₂ : ∀ x : R2, ‖x‖ ≤ γ * ‖D₂.Phi B₁.tIn t x‖ := fun x ↦ by
      have := reg_mainPiece_lip_aux_inv h₂ (hI₂ ht) x; rwa [← htin] at this
    have hvan : ∀ x : R2, γ * p.ell < ‖x‖ → G l q (D₁.Phi B₁.tIn t x) = 0 ∧
        G l q (D₂.Phi B₁.tIn t x) = 0 :=
      fun x hx ↦ ⟨comp_eq_zero_of_support hγ0 (hGsupp l q) hinv₁ x hx,
        comp_eq_zero_of_support hγ0 (hGsupp l q) hinv₂ x hx⟩
    have h1 : Analysis.cnorm n (fun x ↦ G l q (D₁.Phi B₁.tIn t x)) ≤ ENNReal.ofReal K₁ := by
      refine (hcomp _ (hGs l q) (D₁.Phi B₁.tIn t) Cs hCs0 (hGb l q)).trans
          (ENNReal.ofReal_le_ofReal ?_)
      rw [hK₁, hγabs]; gcongr
    have h2 : Analysis.cnorm n (fun x ↦ G l q (D₁.Phi B₁.tIn t x) - G l q (D₂.Phi B₁.tIn t x)) ≤
        ENNReal.ofReal (K₂ * δ) := by
      refine (hsub _ (hGs l q) (D₁.Phi B₁.tIn t) (D₂.Phi B₁.tIn t) (γ * p.ell) Cs'
          (by positivity) hCs0'
        (hGb' l q) hvan).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hK₂, hγabs]
      have : C₂ * (1 + ‖D₁.Phi B₁.tIn t‖ + ‖D₂.Phi B₁.tIn t‖) ^ n * (1 + γ * p.ell) * Cs' ≤
          C₂ * (1 + γ + γ) ^ n * (1 + γ * p.ell) * Cs' := by gcongr
      exact mul_le_mul this hdA (norm_nonneg _) (by positivity)
    refine (reg_mainPiece_lip_aux_tele (hGs l q) _ _ a₁ a₂ K₁ (K₂ * δ) hK₁0
        (by positivity) h1 h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hRabs]
    calc |a₁ - a₂| * K₁ + |a₂| * (K₂ * δ) ≤ (1 + W) * δ * K₁ + R * (1 + W) * (K₂ * δ) := by gcongr
      _ = ((1 + W) * K₁ + R * (1 + W) * K₂) * δ := by ring
  constructor
  · refine ⟨rfl, fun l q t ht ↦ ?_⟩
    obtain ⟨hr0, hr1⟩ := ramp_mem_Icc Pr B₁ Nprev t
    have e1 : (fun x ↦ (Raw.mainPiece Pr p B₁ κ D₁ Nprev).th.g l q t x -
        (Raw.mainPiece Pr p B₂ κ D₂ Nprev).th.g l q t x) =
        fun x ↦ (ramp Pr B₁ Nprev t * D₁.Rhat t B₁.tIn (e 0) 0) * G l q (D₁.Phi B₁.tIn t x) -
          (ramp Pr B₁ Nprev t * D₂.Rhat t B₁.tIn (e 0) 0) * G l q (D₂.Phi B₁.tIn t x) := by
      rw [(reg_mainPiece_pkg_aux_eq Pr p B₁ κ D₁ Nprev l q).1,
          (reg_mainPiece_pkg_aux_eq Pr p B₂ κ D₂ Nprev l q).1]
      funext x
      beta_reduce
      rw [(reg_mainPiece_size_aux_seed Pr p l q B₁.tIn).1,
          (reg_mainPiece_size_aux_seed Pr p l q B₂.tIn).1,
        hramp, ← htin]
      simp only [hGdef]
      ring
    rw [e1]
    refine hmain _ _ ?_ ?_ l q t ht
    · rw [← mul_sub, abs_mul, abs_of_nonneg hr0]
      have hd : |D₁.Rhat t B₁.tIn (e 0) 0 - D₂.Rhat t B₁.tIn (e 0) 0| ≤ δ :=
        (reg_solOp_lip_aux_entrysub _ _ 0 0).trans (hcl.Rhat t ht B₁.tIn htin₁)
      calc ramp Pr B₁ Nprev t * |D₁.Rhat t B₁.tIn (e 0) 0 - D₂.Rhat t B₁.tIn (e 0) 0| ≤
            1 * δ := by gcongr
        _ ≤ (1 + W) * δ := by nlinarith
    · have h00 : |D₂.Rhat t B₁.tIn (e 0) 0| ≤ R := by
        have := (cnorm_compLinear_le_aux_entry (D₂.Rhat t B₂.tIn) 0 0).trans
            (h₂.Rhat_bd t (hI₂ ht) B₂.tIn htin₂)
        rwa [← htin] at this
      rw [abs_mul, abs_of_nonneg hr0]
      calc ramp Pr B₁ Nprev t * |D₂.Rhat t B₁.tIn (e 0) 0| ≤ 1 * R := by gcongr
        _ ≤ R * (1 + W) := by nlinarith
  · refine ⟨rfl, fun l q t ht ↦ ?_⟩
    obtain ⟨hr0, hr1⟩ := ramp_mem_Icc Pr B₁ Nprev t
    have e2 : (fun x ↦ (Raw.mainPiece Pr p B₁ κ D₁ Nprev).om.g l q t x -
        (Raw.mainPiece Pr p B₂ κ D₂ Nprev).om.g l q t x) =
        fun x ↦ (ramp Pr B₁ Nprev t * (B₁.nu κ p.N * l) * D₁.Rhat t B₁.tIn (e 0) 1) *
          G l q (D₁.Phi B₁.tIn t x) -
          (ramp Pr B₁ Nprev t * (B₁.nu κ p.N * l) * D₂.Rhat t B₁.tIn (e 0) 1) *
            G l q (D₂.Phi B₁.tIn t x) := by
      rw [(reg_mainPiece_pkg_aux_eq Pr p B₁ κ D₁ Nprev l q).2,
          (reg_mainPiece_pkg_aux_eq Pr p B₂ κ D₂ Nprev l q).2]
      funext x
      beta_reduce
      rw [(reg_mainPiece_size_aux_seed Pr p l q B₁.tIn).1,
          (reg_mainPiece_size_aux_seed Pr p l q B₂.tIn).1,
        hramp, hν₂, ← htin]
      simp only [hGdef]
      ring
    rw [e2]
    by_cases hl : l = 1
    · subst hl
      refine hmain _ _ ?_ ?_ 1 q t ht
      · rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hr0, Nat.cast_one, mul_one]
        have hd : |D₁.Rhat t B₁.tIn (e 0) 1 - D₂.Rhat t B₁.tIn (e 0) 1| ≤ δ :=
          (reg_solOp_lip_aux_entrysub _ _ 0 1).trans (hcl.Rhat t ht B₁.tIn htin₁)
        calc ramp Pr B₁ Nprev t * |B₁.nu κ p.N| * |D₁.Rhat t B₁.tIn (e 0) 1 -
              D₂.Rhat t B₁.tIn (e 0) 1|
            ≤ 1 * W * δ := by gcongr
          _ ≤ (1 + W) * δ := by nlinarith
      · have h01 : |D₂.Rhat t B₁.tIn (e 0) 1| ≤ R := by
          have := (cnorm_compLinear_le_aux_entry (D₂.Rhat t B₂.tIn) 0 1).trans
            (h₂.Rhat_bd t (hI₂ ht) B₂.tIn htin₂)
          rwa [← htin] at this
        rw [abs_mul, abs_mul, abs_of_nonneg hr0, Nat.cast_one, mul_one]
        calc ramp Pr B₁ Nprev t * |B₁.nu κ p.N| * |D₂.Rhat t B₁.tIn (e 0) 1| ≤
              1 * W * R := by gcongr
          _ ≤ R * (1 + W) := by nlinarith
    · have hG0 : G l q = fun _ ↦ 0 := (reg_mainPiece_size_aux_seed Pr p l q B₁.tIn).2 hl
      rw [hG0]
      refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
      have e0 : (fun x : R2 ↦ ramp Pr B₁ Nprev t * (B₁.nu κ p.N * ↑l) * D₁.Rhat t B₁.tIn (e 0) 1 *
            (fun _ : R2 ↦ (0 : ℝ)) (D₁.Phi B₁.tIn t x) -
          ramp Pr B₁ Nprev t * (B₁.nu κ p.N * ↑l) * D₂.Rhat t B₁.tIn (e 0) 1 *
            (fun _ : R2 ↦ (0 : ℝ)) (D₂.Phi B₁.tIn t x)) = fun _ ↦ 0 := by norm_num
      rw [e0, Analysis.iterPartial_zero w]
      simp only [abs_zero]
      positivity

/-- Swapping the two times keeps a continuous family on `I × I`. -/
theorem reg_duhamel_pkg_aux_swap {I : Set ℝ} {F : ℝ × ℝ → R2 → ℝ} (hF : SmoothFam (I ×ˢ I) univ F) :
    SmoothFam (I ×ˢ I) univ (fun z x ↦ F z.swap x) :=
  hF.comp_param Prod.swap continuous_swap.continuousOn (fun _z hz ↦ ⟨hz.2, hz.1⟩)

/-- The integral over `[a, t]` of a function that vanishes there is zero. -/
private theorem reg_duhamel_pkg_aux_int0 {f : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hf : ∀ s ∈ Icc a t, f s = 0) :
    ∫ s in a..t, f s = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ by
    rw [uIcc_of_le hat] at hs; exact hf s hs)]
  exact intervalIntegral.integral_zero

/-- Under `RegData` the Duhamel integral of a packaged source is packaged. -/
theorem reg_duhamel_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (H : Pres2)
    (hth : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) H.th)
    (hom : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) H.om) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.duhamel B κ D N H).th ∧
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (Raw.duhamel B κ D N H).om := by
  set I := Icc B.tIn τ
  have hsol := reg_solOp_pkg h N H hth hom
  have hcl : ∀ t : ℝ, IsClosed (Raw.seedSupp Pr p B D t) := fun t ↦
    (isClosed_tsupport _).preimage (D.Phi B.tIn t).continuous
  have hsub : ∀ t ∈ I, ∀ s ∈ Icc B.tIn t, s ∈ I := fun t ht s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · refine ⟨fun l q ↦ ?_, fun l q t ht ↦ ?_, fun l hl q t ht x ↦ ?_⟩
    · have hF := reg_duhamel_pkg_aux_swap (hsol l q).1
      exact (smoothFam_primitive (F := fun t s x ↦
          (Raw.solOp B κ D N s H).th.g l q t x) h.tIn_le hF).1
    · refine closure_minimal (fun x hx ↦ ?_) (hcl t)
      by_contra hy
      apply hx
      change ∫ s in B.tIn..t, (Raw.solOp B κ D N s H).th.g l q t x = 0
      refine reg_duhamel_pkg_aux_int0 ht.1 fun s hs ↦ ?_
      exact image_eq_zero_of_notMem_tsupport fun hm ↦
          hy (((hsol l q).2.2.1 s (hsub t ht s hs) t ht).1 hm)
    · change ∫ s in B.tIn..t, (Raw.solOp B κ D N s H).th.g l q t x = 0
      exact reg_duhamel_pkg_aux_int0 ht.1 fun s hs ↦
          ((hsol l q).2.2.2 hl s (hsub t ht s hs) t ht x).1
  · refine ⟨fun l q ↦ ?_, fun l q t ht ↦ ?_, fun l hl q t ht x ↦ ?_⟩
    · have hF := reg_duhamel_pkg_aux_swap (hsol l q).2.1
      exact (smoothFam_primitive (F := fun t s x ↦
          (Raw.solOp B κ D N s H).om.g l q t x) h.tIn_le hF).1
    · refine closure_minimal (fun x hx ↦ ?_) (hcl t)
      by_contra hy
      apply hx
      change ∫ s in B.tIn..t, (Raw.solOp B κ D N s H).om.g l q t x = 0
      refine reg_duhamel_pkg_aux_int0 ht.1 fun s hs ↦ ?_
      exact image_eq_zero_of_notMem_tsupport fun hm ↦
          hy (((hsol l q).2.2.1 s (hsub t ht s hs) t ht).2 hm)
    · change ∫ s in B.tIn..t, (Raw.solOp B κ D N s H).om.g l q t x = 0
      exact reg_duhamel_pkg_aux_int0 ht.1 fun s hs ↦
          ((hsol l q).2.2.2 hl s (hsub t ht s hs) t ht x).2

/-- The Duhamel integral is bounded in `C^n`. There is `C` such that, for a packaged source of size
`β` on an interval of length at most `T`, each coefficient of the Duhamel integral has `C^n` norm at
most `C β`. -/
theorem reg_duhamel_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (H : Pres2) (β : ℝ), 0 ≤ β →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) H.th →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) H.om →
      PresSize (Icc B.tIn τ) n β H.th → PresSize (Icc B.tIn τ) n β H.om →
      ∀ (q : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n ((Raw.duhamel B κ D N H).th.g l q t) ≤ ENNReal.ofReal (C * β) ∧
        Analysis.cnorm n ((Raw.duhamel B κ D N H).om.g l q t) ≤ ENNReal.ofReal (C * β) := by
  obtain ⟨C₁, hC₁, hsz⟩ := reg_solOp_size Pr p κ N T R γ c r₀ l n
  refine ⟨max T 0 * C₁, by positivity, ?_⟩
  intro B D τ hT h H β hβ hth hom hsth hsom q t ht
  set I := Icc B.tIn τ
  have hsol := reg_solOp_pkg h N H hth hom l q
  have hb := hsz B D τ hT h H β hβ hth hom hsth hsom q
  have htT : t - B.tIn ≤ max T 0 := (sub_le_sub_right ht.2 _).trans (hT.trans (le_max_left _ _))
  have hfin : (t - B.tIn) * (C₁ * β) ≤ max T 0 * C₁ * β := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htT hC₁) hβ
  constructor
  · have hF := reg_duhamel_pkg_aux_swap hsol.1
    have hbd : ∀ t' ∈ I, ∀ s ∈ Icc B.tIn t',
        Analysis.cnormOn univ n ((fun t s x ↦ (Raw.solOp B κ D N s H).th.g l q t x) t' s) ≤
          ENNReal.ofReal (C₁ * β) := by
      intro t' ht' s hs
      rw [Analysis.cnormOn_univ]
      exact (hb s ⟨hs.1, hs.2.trans ht'.2⟩ t' ht').1
    have key := cnormOn_primitive_le (F := fun t s x ↦
        (Raw.solOp B κ D N s H).th.g l q t x) h.tIn_le hF
      (by positivity) hbd t ht
    rw [Analysis.cnormOn_univ] at key
    exact key.trans (ENNReal.ofReal_le_ofReal hfin)
  · have hF := reg_duhamel_pkg_aux_swap hsol.2.1
    have hbd : ∀ t' ∈ I, ∀ s ∈ Icc B.tIn t',
        Analysis.cnormOn univ n ((fun t s x ↦ (Raw.solOp B κ D N s H).om.g l q t x) t' s) ≤
          ENNReal.ofReal (C₁ * β) := by
      intro t' ht' s hs
      rw [Analysis.cnormOn_univ]
      exact (hb s ⟨hs.1, hs.2.trans ht'.2⟩ t' ht').2
    have key := cnormOn_primitive_le (F := fun t s x ↦
        (Raw.solOp B κ D N s H).om.g l q t x) h.tIn_le hF
      (by positivity) hbd t ht
    rw [Analysis.cnormOn_univ] at key
    exact key.trans (ENNReal.ofReal_le_ofReal hfin)

/-- A continuous family on `I × I` is interval integrable in its first time for each fixed second
time and point. -/
theorem reg_duhamel_lip_aux_ii {I : Set ℝ} {F : ℝ × ℝ → R2 → ℝ}
    (hF : SmoothFam (I ×ˢ I) univ F) {a t : ℝ}
    (hat : a ≤ t) (hsub : Icc a t ⊆ I) (x : R2) :
    IntervalIntegrable (fun s ↦ F (s, t) x) volume a t := by
  have ht : t ∈ I := by aesop
  have hc : ContinuousOn (fun s : ℝ ↦ F (s, t) x) (Icc a t) := by
    have hj := hF.joint []
    have hmap : ContinuousOn (fun s : ℝ ↦ ((s, t), x)) (Icc a t) := by fun_prop
    exact hj.comp hmap (fun s hs ↦ ⟨⟨hsub hs, ht⟩, mem_univ _⟩)
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hat]
  exact hc

/-- The Duhamel integral is Lipschitz. For `δ`-close data with `RegData` and packaged sources of
size `β'` in `C^{n+1}` that differ by `βd` in `C^n`, the integrals differ by at most `L (βd + β' δ)`
in `C^n`. -/
theorem reg_duhamel_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (H₁ H₂ : Pres2) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) H₁.th →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) H₁.om →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) H₂.th →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) H₂.om →
      PresSize (Icc B₁.tIn τ) (n + 1) β' H₁.th → PresSize (Icc B₁.tIn τ) (n + 1) β' H₁.om →
      PresSize (Icc B₁.tIn τ) (n + 1) β' H₂.th → PresSize (Icc B₁.tIn τ) (n + 1) β' H₂.om →
      PresDiff (Icc B₁.tIn τ) n βd H₁.th H₂.th → PresDiff (Icc B₁.tIn τ) n βd H₁.om H₂.om →
      ∀ (q : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (Raw.duhamel B₁ κ D₁ N H₁).th.g l q t x -
          (Raw.duhamel B₂ κ D₂ N H₂).th.g l q t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) ∧
        Analysis.cnorm n (fun x ↦ (Raw.duhamel B₁ κ D₁ N H₁).om.g l q t x -
          (Raw.duhamel B₂ κ D₂ N H₂).om.g l q t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  obtain ⟨L₁, hL₁, hlip⟩ := reg_solOp_lip Pr p κ N T R γ c r₀ l n
  refine ⟨max T 0 * L₁, by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hT htin hAf h₁ h₂ δ hδ hcl H₁ H₂ β' βd hβ' hβd hth₁ hom₁ hth₂ hom₂ hs₁ hso₁
      hs₂ hso₂ hd hdo q t ht
  set I := Icc B₁.tIn τ with hI
  have hI₂ : Icc B₂.tIn τ = I := by rw [hI, ← htin]
  have hth₂' : PresPkg (Icc B₂.tIn τ) (Raw.seedSupp Pr p B₂ D₂) H₂.th := by rw [hI₂]; exact hth₂
  have hom₂' : PresPkg (Icc B₂.tIn τ) (Raw.seedSupp Pr p B₂ D₂) H₂.om := by rw [hI₂]; exact hom₂
  have hF₁ := reg_solOp_pkg h₁ N H₁ hth₁ hom₁ l q
  have hF₂ := reg_solOp_pkg h₂ N H₂ hth₂' hom₂' l q
  rw [hI₂] at hF₂
  have hb := hlip B₁ B₂ D₁ D₂ τ hT htin hAf h₁ h₂ δ hδ hcl H₁ H₂ β' βd hβ' hβd hth₁ hom₁ hth₂ hom₂
    hs₁ hso₁ hs₂ hso₂ hd hdo q
  have hpos : 0 ≤ L₁ * (βd + β' * δ) := by positivity
  have htT : t - B₁.tIn ≤ max T 0 := (sub_le_sub_right ht.2 _).trans (hT.trans (le_max_left _ _))
  have hfin : (t - B₁.tIn) * (L₁ * (βd + β' * δ)) ≤ max T 0 * L₁ * (βd + β' * δ) := by nlinarith
  have hsub : Icc B₁.tIn t ⊆ I := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · have hG := reg_duhamel_pkg_aux_swap (smoothFam_sub isOpen_univ hF₁.1 hF₂.1)
    have hbd : ∀ t' ∈ I, ∀ s ∈ Icc B₁.tIn t', Analysis.cnormOn univ n
        ((fun t s x ↦ (Raw.solOp B₁ κ D₁ N s H₁).th.g l q t x -
          (Raw.solOp B₂ κ D₂ N s H₂).th.g l q t x) t' s) ≤
        ENNReal.ofReal (L₁ * (βd + β' * δ)) := by
      intro t' ht' s hs
      rw [Analysis.cnormOn_univ]
      exact (hb s ⟨hs.1, hs.2.trans ht'.2⟩ t' ht').1
    have key := cnormOn_primitive_le
      (F := fun t s x ↦ (Raw.solOp B₁ κ D₁ N s H₁).th.g l q t x -
        (Raw.solOp B₂ κ D₂ N s H₂).th.g l q t x)
      h₁.tIn_le hG hpos hbd t ht
    rw [Analysis.cnormOn_univ] at key
    have e : (fun x ↦ (Raw.duhamel B₁ κ D₁ N H₁).th.g l q t x -
        (Raw.duhamel B₂ κ D₂ N H₂).th.g l q t x) =
        fun x ↦ ∫ s in B₁.tIn..t,
          ((Raw.solOp B₁ κ D₁ N s H₁).th.g l q t x - (Raw.solOp B₂ κ D₂ N s H₂).th.g l q t x) := by
      funext x
      change (∫ s in B₁.tIn..t, (Raw.solOp B₁ κ D₁ N s H₁).th.g l q t x) -
          (∫ s in B₂.tIn..t, (Raw.solOp B₂ κ D₂ N s H₂).th.g l q t x) = _
      rw [← htin, intervalIntegral.integral_sub (reg_duhamel_lip_aux_ii hF₁.1 ht.1 hsub x)
        (reg_duhamel_lip_aux_ii hF₂.1 ht.1 hsub x)]
    rw [e]
    exact key.trans (ENNReal.ofReal_le_ofReal hfin)
  · have hG := reg_duhamel_pkg_aux_swap (smoothFam_sub isOpen_univ hF₁.2.1 hF₂.2.1)
    have hbd : ∀ t' ∈ I, ∀ s ∈ Icc B₁.tIn t', Analysis.cnormOn univ n
        ((fun t s x ↦ (Raw.solOp B₁ κ D₁ N s H₁).om.g l q t x -
          (Raw.solOp B₂ κ D₂ N s H₂).om.g l q t x) t' s) ≤
        ENNReal.ofReal (L₁ * (βd + β' * δ)) := by
      intro t' ht' s hs
      rw [Analysis.cnormOn_univ]
      exact (hb s ⟨hs.1, hs.2.trans ht'.2⟩ t' ht').2
    have key := cnormOn_primitive_le
      (F := fun t s x ↦ (Raw.solOp B₁ κ D₁ N s H₁).om.g l q t x -
        (Raw.solOp B₂ κ D₂ N s H₂).om.g l q t x)
      h₁.tIn_le hG hpos hbd t ht
    rw [Analysis.cnormOn_univ] at key
    have e : (fun x ↦ (Raw.duhamel B₁ κ D₁ N H₁).om.g l q t x -
        (Raw.duhamel B₂ κ D₂ N H₂).om.g l q t x) =
        fun x ↦ ∫ s in B₁.tIn..t,
          ((Raw.solOp B₁ κ D₁ N s H₁).om.g l q t x - (Raw.solOp B₂ κ D₂ N s H₂).om.g l q t x) := by
      funext x
      change (∫ s in B₁.tIn..t, (Raw.solOp B₁ κ D₁ N s H₁).om.g l q t x) -
          (∫ s in B₂.tIn..t, (Raw.solOp B₂ κ D₂ N s H₂).om.g l q t x) = _
      rw [← htin, intervalIntegral.integral_sub (reg_duhamel_lip_aux_ii hF₁.2.1 ht.1 hsub x)
        (reg_duhamel_lip_aux_ii hF₂.2.1 ht.1 hsub x)]
    rw [e]
    exact key.trans (ENNReal.ofReal_le_ofReal hfin)

/-- The slot phase `N l X(t, x) + slotPhase q` is a continuous family of smooth functions. -/
private theorem reg_realTh_pkg_aux_phase {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (l : ℕ) (q : Fin 2) :
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ N * l * D.X t x + Analysis.slotPhase q) := by
  have hX : SmoothFam (Icc B.tIn τ) univ (fun t x ↦ Analysis.Poly.eval (D.Xt t) x) :=
    smoothFam_polyEval (Icc B.tIn τ) D.Xt h.Xt_cont
  exact smoothFam_add isOpen_univ
      (smoothFam_mul isOpen_univ (smoothFam_const univ continuousOn_const) hX)
    (smoothFam_const univ continuousOn_const)

/-- A slot sum `∑ g_{l,q}(t, x) φ(N l X(t, x) + slotPhase q)` of a packaged presentation, with `φ`
smooth, is a continuous family supported in the closed ball of radius `γ ell`. -/
theorem reg_realTh_pkg_aux_slot {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (Q : Analysis.Pres)
    (hQ : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Q) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
        Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (fun x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
        Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) ⊆ closedBall (0 :
          R2) (γ * p.ell) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact smoothFam_sum isOpen_univ (Finset.range (Q.L + 1))
      (fun l t x ↦ ∑ q : Fin 2, Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q))
      (fun l _ ↦ smoothFam_sum isOpen_univ Finset.univ
        (fun q t x ↦ Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q))
        (fun q _ ↦ smoothFam_mul isOpen_univ (hQ.fam l q)
          (smoothFam_comp_smooth isOpen_univ (reg_realTh_pkg_aux_phase h N l q) hφ)))
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    by_contra hx'
    apply hx
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h' ↦
        hx' (seedSupp_subset h t ht (hQ.supp l q t ht h'))),
      zero_mul]

/-- The realised temperature of a packaged presentation is a continuous family of smooth functions
supported in the closed ball of radius `γ ell`. -/
theorem reg_realTh_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (P : Pres2)
    (hth : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.th) :
    SmoothFam (Icc B.tIn τ) univ (Pres2.realTh D.X N P) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (Pres2.realTh D.X N P t) ⊆ closedBall (0 : R2) (γ * p.ell) := by
  exact reg_realTh_pkg_aux_slot h N P.th hth Real.contDiff_sin

/-- The slot phase shift is at most `2` in absolute value. -/
private theorem reg_realTh_size_aux_slotPhase (q : Fin 2) : |Analysis.slotPhase q| ≤ 2 := by
  unfold Analysis.slotPhase
  have hq : ((q : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
  rw [abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_le_four, Real.pi_pos]

/-- On a ball, the `C^n` norm of the slot phase is at most `|N| l CX ‖Xt‖ + 2`, where `CX` is the
polynomial evaluation constant. -/
private theorem reg_realTh_size_aux_phase {M : ℕ} (n : ℕ) (r₀ CX : ℝ) (hCX0 : 0 ≤ CX)
    (hCX : ∀ G : Analysis.Poly M, Analysis.cnormOn (ball (0 : R2) r₀) n (Analysis.Poly.eval G) ≤
      ENNReal.ofReal (CX * ‖G‖))
    (D : KinData M) (N : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ N * l * D.X t x + Analysis.slotPhase q) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ N * l * D.X t x + Analysis.slotPhase q) ≤
        ENNReal.ofReal (|N| * l * (CX * ‖D.Xt t‖) + 2) := by
  have hsm : ContDiff ℝ ∞ (fun x ↦ N * l * D.X t x) :=
    contDiff_const.mul (Analysis.D3_2_equiv_aux2 (D.Xt t))
  refine ⟨hsm.add contDiff_const, ?_⟩
  have h1 : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ N * l * D.X t x) ≤
      ENNReal.ofReal (|N * l| * (CX * ‖D.Xt t‖)) :=
    cnormOn_const_mul_le (N * l) (hCX (D.Xt t))
  have h2 := cnormOn_const_le (ball (0 : R2) r₀) n (Analysis.slotPhase q)
  have h := cnormOn_add_le isOpen_ball hsm.contDiffOn contDiff_const.contDiffOn
      (by positivity) (abs_nonneg _)
    h1 h2
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_mul, Nat.abs_cast]
  linarith [reg_realTh_size_aux_slotPhase q]

/-- A slot sum of a packaged presentation of size `β` with at most `Lmax` harmonics has `C^n` norm
at most `C β`. -/
private theorem reg_realTh_size_aux_slot (Pr : Profiles) (p : LayerParams)
    (κ N R γ c r₀ : ℝ) (Lmax n : ℕ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ),
      RegData Pr p κ B D τ R γ c r₀ → ∀ (Q : Analysis.Pres) (β : ℝ), 0 ≤ β → Q.L ≤ Lmax →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) Q → PresSize (Icc B.tIn τ) n β Q →
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm n (fun x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
        Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) ≤ ENNReal.ofReal (C * β) := by
  obtain ⟨CX, hCX0, hCX⟩ := cnormOn_polyEval_le p.M n r₀
  obtain ⟨RY, hRY⟩ : ∃ RY : ℝ, RY = |N| * Lmax * (CX * |R|) + 2 := ⟨_, rfl⟩
  have hRY0 : 0 ≤ RY := by rw [hRY]; positivity
  obtain ⟨Bs, Ls, hBs0, _, hloc⟩ := localOp_bound (fun y : Fin 1 → ℝ ↦ φ (y 0)) isOpen_univ
    (isCompact_closedBall (0 : Fin 1 → ℝ) RY) (convex_closedBall (0 : Fin 1 → ℝ) RY) (subset_univ _)
    ((hφ.comp (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1))).contDiffOn) n RY
  refine ⟨2 * (Lmax + 1) * (2 ^ n * Bs), by positivity, ?_⟩
  intro B D τ h Q β hβ hL hQ hsize t ht
  have hterm : ∀ l ∈ Finset.range (Q.L + 1), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q))
        (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) ≤
        ENNReal.ofReal (2 ^ n * β * Bs) := by
    intro l hl q
    have hlL : l ≤ Lmax := by have := Finset.mem_range.mp hl; omega
    obtain ⟨hYs, hYb⟩ := reg_realTh_size_aux_phase n r₀ CX hCX0 hCX D N l q t
    have hYR : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        N * l * D.X t x + Analysis.slotPhase q) ≤
        ENNReal.ofReal RY := by
      refine hYb.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (l : ℝ) ≤ Lmax := by exact_mod_cast hlL
      have h2 : ‖D.Xt t‖ ≤ |R| := (h.Xt_bd t ht).trans (le_abs_self R)
      have h3 : |N| * l * (CX * ‖D.Xt t‖) ≤ |N| * Lmax * (CX * |R|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg N)) (mul_le_mul_of_nonneg_left h2 hCX0)
          (by positivity) (by positivity)
      linarith
    have hg : ContDiffOn ℝ ∞ (Q.g l q t) (ball (0 : R2) r₀) :=
      ((hQ.fam l q).smooth t ht).mono (subset_univ _)
    have hgb : Analysis.cnormOn (ball (0 : R2) r₀) n (Q.g l q t) ≤ ENNReal.ofReal β :=
      (Analysis.cnormOn_mono_set (subset_univ _) n _).trans
        ((Analysis.cnormOn_univ n _).le.trans (hsize l q t ht))
    have hmem : ∀ x ∈ ball (0 : R2) r₀,
        (fun _ : Fin 1 ↦ N * l * D.X t x + Analysis.slotPhase q) ∈
          closedBall (0 : Fin 1 → ℝ) RY := by
      intro x hx
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRY0]
      intro _
      rw [Real.norm_eq_abs]
      exact abs_iterPartial_le_of_cnormOn hRY0 hYR [] (by simp) x hx
    have hφY : ContDiffOn ℝ ∞ (fun x ↦ φ (N * l * D.X t x + Analysis.slotPhase q))
        (ball (0 : R2) r₀) :=
      (hφ.comp hYs).contDiffOn
    have hsin : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        φ (N * l * D.X t x + Analysis.slotPhase q)) ≤
        ENNReal.ofReal Bs :=
      (hloc (ball (0 : R2) r₀) isOpen_ball (fun _ ↦ fun x ↦ N * l * D.X t x + Analysis.slotPhase q)
        (fun _ ↦ fun x ↦ N * l * D.X t x + Analysis.slotPhase q) (fun _ ↦ hYs.contDiffOn)
        (fun _ ↦ hYs.contDiffOn) hmem hmem (fun _ ↦ hYR) (fun _ ↦ hYR)).1
    exact ⟨hg.mul hφY, cnormOn_mul_le isOpen_ball hg hφY hβ hBs0 hgb hsin⟩
  have hflat : (fun x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
      Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) =
      fun x ↦ ∑ z ∈ Finset.range (Q.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        Q.g z.1 z.2 t x * φ (N * z.1 * D.X t x + Analysis.slotPhase z.2) := by
    funext x; rw [Finset.sum_product]
  have hvan : ∀ x : R2, γ * p.ell < ‖x‖ → (∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
      Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fun x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
        Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) := fun h' ↦
      (not_le.mpr hx) (mem_closedBall_zero_iff.mp ((reg_realTh_pkg_aux_slot h N Q hQ hφ).2 t ht h'))
    exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
      Q.g l q t y * φ (N * l * D.X t y + Analysis.slotPhase q)) hx'
  rw [cnorm_eq_cnormOn_ball_of_vanish h.radii hvan n, hflat]
  have hsum := cnormOn_sum_le isOpen_ball (Finset.range (Q.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)))
    (fun z x ↦ Q.g z.1 z.2 t x * φ (N * z.1 * D.X t x + Analysis.slotPhase z.2))
    (fun z hz ↦ (hterm z.1 (Finset.mem_product.mp hz).1 z.2).1) (fun _ ↦ 2 ^ n * β * Bs)
    (fun _ _ ↦ by positivity) (fun z hz ↦ (hterm z.1 (Finset.mem_product.mp hz).1 z.2).2)
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_fin]
  have hL' : (((Q.L + 1) * 2 : ℕ) : ℝ) ≤ ((Lmax + 1) * 2 : ℕ) := by
    exact_mod_cast (by omega : (Q.L + 1) * 2 ≤ (Lmax + 1) * 2)
  have hK : 0 ≤ 2 ^ n * β * Bs := by positivity
  push_cast at hL' ⊢
  nlinarith [mul_le_mul_of_nonneg_right hL' hK]

/-- The realised temperature is bounded in `C^n` by `C β` for packaged presentations of size `β`
with at most `Lmax` harmonics. -/
theorem reg_realTh_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (P : Pres2) (β : ℝ), 0 ≤ β → P.th.L ≤ Lmax →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.th → PresSize (Icc B.tIn τ) n β P.th →
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm n (Pres2.realTh D.X N P t) ≤ ENNReal.ofReal (C * β) := by
  obtain ⟨C, hC0, hC⟩ := reg_realTh_size_aux_slot Pr p κ N R γ c r₀ Lmax n Real.contDiff_sin
  exact ⟨C, hC0, fun B D τ _ h P β hβ hL hth hsize t ht ↦ hC B D τ h P.th β hβ hL hth hsize t ht⟩

/-- A slot sum moves by at most `L * (βd + β' * δ)` when its coefficients move by `βd` and its phase
by `δ`. -/
theorem slot_sum_cnorm_sub_le (M : ℕ) (N R r₀ : ℝ) (Lmax n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ L : ℝ, 0 ≤ L ∧
    ∀ (K : ℕ) (g₁ g₂ : ℕ → Fin 2 → R2 → ℝ) (D₁ D₂ : KinData M) (t₁ t₂ ρ β' βd δ : ℝ),
      0 ≤ β' → 0 ≤ βd → 0 ≤ δ → K ≤ Lmax → ρ < r₀ → ‖D₁.Xt t₁‖ ≤ R → ‖D₂.Xt t₂‖ ≤ R →
      ‖D₁.Xt t₁ - D₂.Xt t₂‖ ≤ δ → (∀ l q, ContDiffOn ℝ ∞ (g₁ l q) univ) →
      (∀ l q, ContDiffOn ℝ ∞ (g₂ l q) univ) →
      (∀ l q, Analysis.cnorm n (g₂ l q) ≤ ENNReal.ofReal β') →
      (∀ l q, Analysis.cnorm n (fun x ↦ g₁ l q x - g₂ l q x) ≤ ENNReal.ofReal βd) →
      tsupport (fun x ↦ ∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q)) ⊆ closedBall (0 : R2) ρ →
      tsupport (fun x ↦ ∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q)) ⊆ closedBall (0 : R2) ρ →
      Analysis.cnorm n (fun x ↦ (∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
          g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q)) -
        (∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
          g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q))) ≤
        ENNReal.ofReal (L * (βd + β' * δ)) := by
  obtain ⟨CX, hCX0, hCX⟩ := cnormOn_polyEval_le M n r₀
  obtain ⟨RY, hRY⟩ : ∃ RY : ℝ, RY = |N| * Lmax * (CX * |R|) + 2 := ⟨_, rfl⟩
  have hRY0 : 0 ≤ RY := by rw [hRY]; positivity
  obtain ⟨Bs, Ls, hBs0, hLs0, hloc⟩ := localOp_bound (fun y : Fin 1 → ℝ ↦ φ (y 0)) isOpen_univ
    (isCompact_closedBall (0 : Fin 1 → ℝ) RY) (convex_closedBall (0 : Fin 1 → ℝ) RY) (subset_univ _)
    ((hφ.comp (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1))).contDiffOn) n RY
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = 2 ^ n * (Bs + Ls * (|N| * Lmax * CX)) := ⟨_, rfl⟩
  have hL00 : 0 ≤ L0 := by rw [hL0]; positivity
  refine ⟨2 * (Lmax + 1) * L0, by positivity, ?_⟩
  intro K g₁ g₂ D₁ D₂ t₁ t₂ ρ β' βd δ hβ' hβd hδ hL hρ hR₁ hR₂ hXδ hg₁s hg₂s hsize₂
      hdiff hsupp₁ hsupp₂
  have hY : ∀ (D : KinData M) (t : ℝ), ‖D.Xt t‖ ≤ R → ∀ l ∈ Finset.range (K + 1), ∀ q : Fin 2,
      ContDiff ℝ ∞ (fun x ↦ N * l * D.X t x + Analysis.slotPhase q) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ N * l * D.X t x + Analysis.slotPhase q) ≤
        ENNReal.ofReal RY ∧
      ∀ x ∈ ball (0 : R2) r₀,
        (fun _ : Fin 1 ↦ N * l * D.X t x + Analysis.slotPhase q) ∈
          closedBall (0 : Fin 1 → ℝ) RY := by
    intro D t hD l hl q
    have hlL : l ≤ Lmax := by have := Finset.mem_range.mp hl; omega
    obtain ⟨hYs, hYb⟩ := reg_realTh_size_aux_phase n r₀ CX hCX0 hCX D N l q t
    have hYR : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        N * l * D.X t x + Analysis.slotPhase q) ≤
        ENNReal.ofReal RY := by
      refine hYb.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (l : ℝ) ≤ Lmax := by exact_mod_cast hlL
      have h2 : ‖D.Xt t‖ ≤ |R| := hD.trans (le_abs_self R)
      have h3 : |N| * l * (CX * ‖D.Xt t‖) ≤ |N| * Lmax * (CX * |R|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg N)) (mul_le_mul_of_nonneg_left h2 hCX0)
          (by positivity) (by positivity)
      linarith
    refine ⟨hYs, hYR, fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRY0]
    intro _
    rw [Real.norm_eq_abs]
    exact abs_iterPartial_le_of_cnormOn hRY0 hYR [] (by simp) x hx
  have hterm : ∀ l ∈ Finset.range (K + 1), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q) -
        g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q)) (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q) -
        g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q)) ≤
          ENNReal.ofReal (L0 * (βd + β' * δ)) := by
    intro l hl q
    have hlL : l ≤ Lmax := by have := Finset.mem_range.mp hl; omega
    obtain ⟨hY₁s, hY₁R, hmem₁⟩ := hY D₁ t₁ hR₁ l hl q
    obtain ⟨hY₂s, hY₂R, hmem₂⟩ := hY D₂ t₂ hR₂ l hl q
    have hg₁ : ContDiffOn ℝ ∞ (g₁ l q) (ball (0 : R2) r₀) := (hg₁s l q).mono (subset_univ _)
    have hg₂ : ContDiffOn ℝ ∞ (g₂ l q) (ball (0 : R2) r₀) := (hg₂s l q).mono (subset_univ _)
    have hg₂b : Analysis.cnormOn (ball (0 : R2) r₀) n (g₂ l q) ≤ ENNReal.ofReal β' :=
      (Analysis.cnormOn_mono_set (subset_univ _) n _).trans
        ((Analysis.cnormOn_univ n _).le.trans (hsize₂ l q))
    have hgd : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ g₁ l q x - g₂ l q x) ≤
        ENNReal.ofReal βd :=
      (Analysis.cnormOn_mono_set (subset_univ _) n _).trans
        ((Analysis.cnormOn_univ n _).le.trans (hdiff l q))
    have hφY₁ : ContDiffOn ℝ ∞ (fun x ↦ φ (N * l * D₁.X t₁ x + Analysis.slotPhase q))
        (ball (0 : R2) r₀) :=
      (hφ.comp hY₁s).contDiffOn
    have hφY₂ : ContDiffOn ℝ ∞ (fun x ↦ φ (N * l * D₂.X t₂ x + Analysis.slotPhase q))
        (ball (0 : R2) r₀) :=
      (hφ.comp hY₂s).contDiffOn
    have hlocq := hloc (ball (0 : R2) r₀) isOpen_ball (fun _ ↦ fun x ↦
        N * l * D₁.X t₁ x + Analysis.slotPhase q)
      (fun _ ↦ fun x ↦ N * l * D₂.X t₂ x + Analysis.slotPhase q) (fun _ ↦ hY₁s.contDiffOn)
      (fun _ ↦ hY₂s.contDiffOn) hmem₁ hmem₂ (fun _ ↦ hY₁R) (fun _ ↦ hY₂R)
    have hsin₁ : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        φ (N * l * D₁.X t₁ x + Analysis.slotPhase q)) ≤
        ENNReal.ofReal Bs := hlocq.1
    have hYd : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        (N * l * D₁.X t₁ x + Analysis.slotPhase q) -
        (N * l * D₂.X t₂ x + Analysis.slotPhase q)) ≤ ENNReal.ofReal (|N| * Lmax * CX * δ) := by
      have hfun : (fun x ↦ (N * l * D₁.X t₁ x + Analysis.slotPhase q) -
          (N * l * D₂.X t₂ x + Analysis.slotPhase q)) =
          fun x ↦ (N * l) * Analysis.Poly.eval (D₁.Xt t₁ - D₂.Xt t₂) x := by
        funext x
        rw [← polyEval_sub]
        change N * l * Analysis.Poly.eval (D₁.Xt t₁) x + Analysis.slotPhase q -
          (N * l * Analysis.Poly.eval (D₂.Xt t₂) x + Analysis.slotPhase q) = _
        ring
      rw [hfun]
      refine (cnormOn_const_mul_le (N * l) (hCX (D₁.Xt t₁ - D₂.Xt t₂))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_mul, Nat.abs_cast]
      have h1 : (l : ℝ) ≤ Lmax := by exact_mod_cast hlL
      have h2 : ‖D₁.Xt t₁ - D₂.Xt t₂‖ ≤ δ := hXδ
      calc |N| * l * (CX * ‖D₁.Xt t₁ - D₂.Xt t₂‖) ≤ |N| * Lmax * (CX * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg N))
              (mul_le_mul_of_nonneg_left h2 hCX0)
              (by positivity) (by positivity)
        _ = |N| * Lmax * CX * δ := by ring
    have hd0 : 0 ≤ |N| * Lmax * CX * δ := by positivity
    have hsind : Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        φ (N * l * D₁.X t₁ x + Analysis.slotPhase q) -
        φ (N * l * D₂.X t₂ x + Analysis.slotPhase q)) ≤
          ENNReal.ofReal (Ls * (|N| * Lmax * CX * δ)) :=
      hlocq.2 _ hd0 (fun _ ↦ hYd)
    have hA := cnormOn_mul_le isOpen_ball (hg₁.sub hg₂) hφY₁ hβd hBs0 hgd hsin₁
    have hB := cnormOn_mul_le isOpen_ball hg₂ (hφY₁.sub hφY₂) hβ' (by positivity) hg₂b hsind
    have hsplit : (fun x ↦ g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q) -
        g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q)) =
        fun x ↦ (g₁ l q x - g₂ l q x) * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q) +
          g₂ l q x * (φ (N * l * D₁.X t₁ x + Analysis.slotPhase q) -
            φ (N * l * D₂.X t₂ x + Analysis.slotPhase q)) := by
      funext x; ring
    refine ⟨(hg₁.mul hφY₁).sub (hg₂.mul hφY₂), ?_⟩
    rw [hsplit]
    refine (cnormOn_add_le isOpen_ball ((hg₁.sub hg₂).mul hφY₁) (hg₂.mul (hφY₁.sub hφY₂))
        (by positivity)
      (by positivity) hA hB).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hL0]
    have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith [mul_nonneg (mul_nonneg h2n hBs0) (mul_nonneg hβ' hδ),
      mul_nonneg (mul_nonneg h2n (mul_nonneg hLs0 (by positivity : (0 : ℝ) ≤ |N| * Lmax * CX))) hβd]
  have hflat : (fun x ↦ (∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q)) -
      (∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q))) =
      fun x ↦ ∑ z ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        (g₁ z.1 z.2 x * φ (N * z.1 * D₁.X t₁ x + Analysis.slotPhase z.2) -
          g₂ z.1 z.2 x * φ (N * z.1 * D₂.X t₂ x + Analysis.slotPhase z.2)) := by
    funext x
    rw [Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hvan : ∀ x : R2, ρ < ‖x‖ → ((∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q)) -
      (∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q))) = 0 := by
    intro x hx
    have hx₁ : x ∉ tsupport (fun x ↦ ∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₁ l q x * φ (N * l * D₁.X t₁ x + Analysis.slotPhase q)) := fun h' ↦
      (not_le.mpr hx) (mem_closedBall_zero_iff.mp (hsupp₁ h'))
    have hx₂ : x ∉ tsupport (fun x ↦ ∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
        g₂ l q x * φ (N * l * D₂.X t₂ x + Analysis.slotPhase q)) := fun h' ↦
      (not_le.mpr hx) (mem_closedBall_zero_iff.mp (hsupp₂ h'))
    rw [image_eq_zero_of_notMem_tsupport (f := fun y ↦ ∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
      g₁ l q y * φ (N * l * D₁.X t₁ y + Analysis.slotPhase q)) hx₁,
      image_eq_zero_of_notMem_tsupport (f := fun y ↦ ∑ l ∈ Finset.range (K + 1), ∑ q : Fin 2,
      g₂ l q y * φ (N * l * D₂.X t₂ y + Analysis.slotPhase q)) hx₂, sub_zero]
  rw [cnorm_eq_cnormOn_ball_of_vanish hρ hvan n, hflat]
  have hsum := cnormOn_sum_le isOpen_ball (Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)))
    (fun z x ↦ g₁ z.1 z.2 x * φ (N * z.1 * D₁.X t₁ x + Analysis.slotPhase z.2) -
      g₂ z.1 z.2 x * φ (N * z.1 * D₂.X t₂ x + Analysis.slotPhase z.2))
    (fun z hz ↦ (hterm z.1 (Finset.mem_product.mp hz).1 z.2).1) (fun _ ↦ L0 * (βd + β' * δ))
    (fun _ _ ↦ by positivity) (fun z hz ↦ (hterm z.1 (Finset.mem_product.mp hz).1 z.2).2)
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_fin]
  have hL' : (((K + 1) * 2 : ℕ) : ℝ) ≤ ((Lmax + 1) * 2 : ℕ) := by cas
  have hK : 0 ≤ L0 * (βd + β' * δ) := by positivity
  push_cast at hL' ⊢
  nlinarith [mul_le_mul_of_nonneg_right hL' hK]

/-- Slot sums are Lipschitz: for `δ`-close data and presentations that differ by `βd`, they differ
by at most `L (βd + β' δ)` in `C^n`. -/
private theorem reg_realTh_lip_aux_slot (Pr : Profiles) (p : LayerParams)
    (κ N R γ c r₀ : ℝ) (Lmax n : ℕ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), B₁.tIn = B₂.tIn →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (Q₁ Q₂ : Analysis.Pres) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd → Q₁.L ≤ Lmax →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) Q₁ →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Q₂ →
      PresSize (Icc B₁.tIn τ) n β' Q₁ → PresSize (Icc B₁.tIn τ) n β' Q₂ →
      PresDiff (Icc B₁.tIn τ) n βd Q₁ Q₂ →
      ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (∑ l ∈ Finset.range (Q₁.L + 1), ∑ q : Fin 2,
            Q₁.g l q t x * φ (N * l * D₁.X t x + Analysis.slotPhase q)) -
          (∑ l ∈ Finset.range (Q₂.L + 1), ∑ q : Fin 2,
            Q₂.g l q t x * φ (N * l * D₂.X t x + Analysis.slotPhase q))) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  obtain ⟨L, hL0, hL⟩ := slot_sum_cnorm_sub_le p.M N R r₀ Lmax n hφ
  refine ⟨L, hL0,
      fun B₁ B₂ D₁ D₂ τ htIn h₁ h₂ δ hδ hclose Q₁ Q₂ β' βd hβ' hβd hL' hQ₁ hQ₂ _
      hsize₂ hdiff t ht ↦ ?_⟩
  have ht₂ : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  have hQ₂' : PresPkg (Icc B₂.tIn τ) (Raw.seedSupp Pr p B₂ D₂) Q₂ := by rw [← htIn]; exact hQ₂
  have hs₂ := (reg_realTh_pkg_aux_slot h₂ N Q₂ hQ₂' hφ).2 t ht₂
  rw [hdiff.1.symm] at hs₂ ⊢
  exact hL Q₁.L (fun l q ↦ Q₁.g l q t) (fun l q ↦ Q₂.g l q t) D₁ D₂ t t (γ * p.ell) β' βd δ hβ' hβd
      hδ hL' h₁.radii
    (h₁.Xt_bd t ht) (h₂.Xt_bd t ht₂) (hclose.Xt t ht) (fun l q ↦ (hQ₁.fam l q).smooth t ht)
    (fun l q ↦ (hQ₂.fam l q).smooth t ht) (fun l q ↦ hsize₂ l q t ht) (fun l q ↦ hdiff.2 l q t ht)
    ((reg_realTh_pkg_aux_slot h₁ N Q₁ hQ₁ hφ).2 t ht) hs₂

/-- The realised temperature is Lipschitz in the data and the presentation, with bound
`L (βd + β' δ)` in `C^n`. -/
theorem reg_realTh_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (P₁ P₂ : Pres2) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd → P₁.th.L ≤ Lmax →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁.th →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂.th →
      PresSize (Icc B₁.tIn τ) n β' P₁.th → PresSize (Icc B₁.tIn τ) n β' P₂.th →
      PresDiff (Icc B₁.tIn τ) n βd P₁.th P₂.th →
      ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ Pres2.realTh D₁.X N P₁ t x - Pres2.realTh D₂.X N P₂ t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  obtain ⟨L, hL0, hL⟩ := reg_realTh_lip_aux_slot Pr p κ N R γ c r₀ Lmax n Real.contDiff_sin
  exact ⟨L, hL0,
      fun B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hclose P₁ P₂ β' βd hβ' hβd hLm hp₁ hp₂ hs₁ hs₂ hd t ht ↦
    hL B₁ B₂ D₁ D₂ τ htIn h₁ h₂ δ hδ hclose P₁.th P₂.th β' βd hβ' hβd hLm hp₁ hp₂ hs₁ hs₂ hd t ht⟩

/-- The realised vorticity of a packaged presentation is a continuous family of smooth functions
supported in the closed ball of radius `γ ell`. -/
theorem reg_realOm_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (P : Pres2)
    (hom : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.om) :
    SmoothFam (Icc B.tIn τ) univ (Pres2.realOm D.X N P) ∧
      ∀ t ∈ Icc B.tIn τ, tsupport (Pres2.realOm D.X N P t) ⊆ closedBall (0 : R2) (γ * p.ell) := by
  exact reg_realTh_pkg_aux_slot h N P.om hom Real.contDiff_cos

/-- The realised vorticity is bounded in `C^n` by `C β` for packaged presentations of size `β` with
at most `Lmax` harmonics. -/
theorem reg_realOm_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (P : Pres2) (β : ℝ), 0 ≤ β → P.om.L ≤ Lmax →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P.om → PresSize (Icc B.tIn τ) n β P.om →
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm n (Pres2.realOm D.X N P t) ≤ ENNReal.ofReal (C * β) := by
  obtain ⟨C, hC0, hC⟩ := reg_realTh_size_aux_slot Pr p κ N R γ c r₀ Lmax n Real.contDiff_cos
  exact ⟨C, hC0, fun B D τ _ h P β hβ hL hom hsize t ht ↦ hC B D τ h P.om β hβ hL hom hsize t ht⟩

/-- The realised vorticity is Lipschitz in the data and the presentation, with bound `L (βd + β' δ)`
in `C^n`. -/
theorem reg_realOm_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (Lmax n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (P₁ P₂ : Pres2) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd → P₁.om.L ≤ Lmax →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁.om →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂.om →
      PresSize (Icc B₁.tIn τ) n β' P₁.om → PresSize (Icc B₁.tIn τ) n β' P₂.om →
      PresDiff (Icc B₁.tIn τ) n βd P₁.om P₂.om →
      ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ Pres2.realOm D₁.X N P₁ t x - Pres2.realOm D₂.X N P₂ t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  obtain ⟨L, hL0, hL⟩ := reg_realTh_lip_aux_slot Pr p κ N R γ c r₀ Lmax n Real.contDiff_cos
  exact ⟨L, hL0,
      fun B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hclose P₁ P₂ β' βd hβ' hβd hLm hp₁ hp₂ hs₁ hs₂ hd t ht ↦
    hL B₁ B₂ D₁ D₂ τ htIn h₁ h₂ δ hδ hclose P₁.om P₂.om β' βd hβ' hβd hLm hp₁ hp₂ hs₁ hs₂ hd t ht⟩

end Evolution
end BoussinesqBlowup
