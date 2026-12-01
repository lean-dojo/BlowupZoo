/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Layer.Stage.LayerSizes
import BoussinesqBlowup.Kit.SmoothODE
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Sup bound and flat start of the pieces

The temperature of a layer is at most `3 θ_park` everywhere (`layer_sup_bound`), since the main
piece is at most `2 θ_park` (`layer_sup_bound_aux_main`) and the Duhamel pieces are much smaller.
Every piece vanishes to infinite order in time at `t_in` (`pieces_flat_at_tIn`), because the ramp
`w` does. The many `pieces_flat_at_tIn_aux*` lemmas say that the error terms of Definition 4.6
commute with multiplication by a function of time, which turns the flatness of the ramp into
flatness of every piece.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Under `AmpBound`, the realised temperature of the main piece (piece 1) is at most `2 θ_park` in
absolute value at every point of the stage. -/
private theorem layer_sup_bound_aux_main (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ) (hA : AmpBound p R) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    |Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t x| ≤ 2 * p.thetaPark := by
  obtain ⟨h10, -, hrest⟩ := mainPiece_coef Pr p R Nprev t x
  have hL : (piece Pr p R Nprev 1).th.L = 1 := by rfl
  have hsum : Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t x =
      (piece Pr p R Nprev 1).th.g 1 0 t x * Real.sin (Pres2.phase R.X p.N 1 0 t x) := by
    unfold Pres2.realTh
    rw [hL, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Fin.sum_univ_two, Fin.sum_univ_two, (hrest 0 0 (by simp)).1, (hrest 0 1 (by simp)).1,
      (hrest 1 1 (by simp)).1]
    ring
  rw [hsum, h10]
  obtain ⟨hg0, hamp⟩ := hA t ht
  have hw := wb_mem_Icc Pr (Nprev * (t - B.tIn))
  have hf := Pr.hf.range (p.ell⁻¹ • R.backLabel t B.tIn x)
  have hseed : 0 ≤ p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_nonneg (Real.exp_pos _).le _
  have hsin := Real.abs_sin_le_one (Pres2.phase R.X p.N 1 0 t x)
  rw [abs_mul, abs_neg]
  have h1 : |ramp Pr B Nprev t *
      (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)| ≤
      2 * p.thetaPark := by
    rw [abs_of_nonneg
        (by unfold ramp; exact mul_nonneg hw.1 (mul_nonneg (mul_nonneg hseed hf.1) hg0))]
    have hP : 0 ≤ p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t :=
      mul_nonneg (mul_nonneg hseed hf.1) hg0
    calc ramp Pr B Nprev t * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)
        ≤ 1 * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t) :=
          mul_le_mul_of_nonneg_right (by unfold ramp; exact hw.2) hP
      _ = p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t := one_mul _
      _ ≤ p.thetaSeed * 1 * R.growth t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.2 hseed) hg0
      _ = R.growth t * p.thetaSeed := by ring
      _ ≤ 2 * p.thetaPark := hamp
  have h2 : 0 ≤ 2 * p.thetaPark := (abs_nonneg _).trans h1
  calc |ramp Pr B Nprev t * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)| *
        |Real.sin (Pres2.phase R.X p.N 1 0 t x)| ≤ 2 * p.thetaPark * 1 := by gcongr
    _ = 2 * p.thetaPark := mul_one _

/-- For `N` above a threshold depending only on the profiles, `β` and `Cg`, the temperature of a
layer satisfies `|thetaLayer| ≤ 3 θ_park` everywhere on the stage, under the gauge, stage and
amplitude hypotheses. -/
theorem layer_sup_bound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ x, |thetaLayer Pr p R Nprev t x| ≤ 3 * p.thetaPark := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨N0, h0⟩ := piece_size_th Pr β Cg
  choose C hC using h0 0
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Ct : ℝ := ∑ j ∈ Finset.range (Mβ + 1), (if h : 1 ≤ j then max (C j h) 0 else 0) with hCt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp
  have hCj : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C j h) 0 ≤ Ct := by
    intro j h hj
    have := Finset.single_le_sum (f := fun j ↦ if h : 1 ≤ j then max (C j h) 0 else 0)
      (fun j _ ↦ by split_ifs <;> simp) hj
    simpa [h] using this
  obtain ⟨N1, hN1⟩ := polylog_absorb Ct Ct (2 * β) (by linarith)
  refine ⟨max N0 N1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht x
  have hN0 : N0 ≤ p.N := (le_max_left _ _).trans hpN
  have hN1' : N1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hNone : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hTP : 0 ≤ p.thetaPark := by unfold LayerParams.thetaPark; exact Real.rpow_nonneg hNpos.le _
  have htail : ∀ j ∈ Finset.range (p.M + 1), 2 ≤ j →
      |Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x| ≤
        (if h : 1 ≤ j then max (C j h) 0 else 0) * Real.log p.N ^ Ct *
          (p.thetaPark * p.N ^ (-(2 * p.β))) := by
    intro j hj hj2
    have hpos : 1 ≤ j := by omega
    have hsize := hC j hpos p hpβ hN0 R K Nprev hG hH hA t ht
    set r : ℝ := C j hpos * Real.log p.N ^ C j hpos * p.N ^ (-1 + p.β) * p.N ^ ((0 : ℕ) : ℝ) *
      p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) with hr
    have hsize' : Analysis.cnorm 0 (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
        ENNReal.ofReal (max r 0) :=
      hsize.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have habs := Analysis.abs_iterPartial_le_of_cnorm_le (le_max_right _ _) hsize' [] (by simp) x
    simp only [iteratedPartialDeriv_word] at habs
    refine habs.trans ?_
    rw [dite_eq_left hpos]
    have he0 : 0 < p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := Real.rpow_pos_of_pos hNpos _
    have hej : p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) ≤ p.N ^ (-(2 * p.β)) := by
      apply Real.rpow_le_rpow_of_exponent_le hNone
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
      have := p.β_pos
      nlinarith
    have hmem : j ∈ Finset.range (Mβ + 1) := by rwa [← hM]
    have hCle := hCj j hpos hmem
    have hP0 : 0 ≤ p.thetaPark * p.N ^ (-(2 * p.β)) := mul_nonneg hTP (Real.rpow_nonneg hNpos.le _)
    have hR : 0 ≤ max (C j hpos) 0 * Real.log p.N ^ Ct * (p.thetaPark * p.N ^ (-(2 * p.β))) :=
      mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans hlog) _)) hP0
    refine max_le ?_ hR
    have hr' : r = C j hpos * Real.log p.N ^ C j hpos * p.thetaPark * p.N ^
        (-(2 * p.β * ((j : ℝ) - 1))) := by
      rw [hr]; unfold LayerParams.thetaPark; simp [Real.rpow_zero]
    rw [hr']
    rcases le_or_gt 0 (C j hpos) with hc | hc
    · rw [max_eq_left hc] at hCle ⊢
      have hl1 : Real.log p.N ^ C j hpos ≤ Real.log p.N ^ Ct :=
        Real.rpow_le_rpow_of_exponent_le hlog hCle
      calc C j hpos * Real.log p.N ^ C j hpos * p.thetaPark * p.N ^ (-(2 * p.β * ((j : ℝ) - 1)))
          ≤ C j hpos * Real.log p.N ^ Ct * p.thetaPark * p.N ^ (-(2 * p.β)) := by gcongr
        _ = C j hpos * Real.log p.N ^ Ct * (p.thetaPark * p.N ^ (-(2 * p.β))) := by ring
    · have : C j hpos * Real.log p.N ^ C j hpos * p.thetaPark * p.N ^
          (-(2 * p.β * ((j : ℝ) - 1))) ≤ 0 := by
        have h1 : 0 ≤ Real.log p.N ^ C j hpos * p.thetaPark * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hlog) _) hTP) he0.le
        nlinarith
      exact this.trans hR
  have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) t x = 0 := by
    simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
  have hM2 : 2 ≤ p.M + 1 := by
    have : 1 ≤ p.M := by
      rw [hM, hMβ]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    omega
  unfold thetaLayer
  rw [← Finset.sum_range_add_sum_Ico _ hM2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, hz, zero_add]
  have habs := Finset.abs_sum_le_sum_abs (fun j ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x)
    (Finset.Ico 2 (p.M + 1))
  have htail' : ∑ j ∈ Finset.Ico 2 (p.M + 1), |Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x| ≤
      Ct * Real.log p.N ^ Ct * (p.thetaPark * p.N ^ (-(2 * p.β))) := by
    calc ∑ j ∈ Finset.Ico 2 (p.M + 1), |Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x|
        ≤ ∑ j ∈ Finset.Ico 2 (p.M + 1),
            (if h : 1 ≤ j then max (C j h) 0 else 0) * Real.log p.N ^ Ct *
              (p.thetaPark * p.N ^ (-(2 * p.β))) :=
          Finset.sum_le_sum fun j hj ↦ by grind
      _ ≤ ∑ j ∈ Finset.range (p.M + 1),
            (if h : 1 ≤ j then max (C j h) 0 else 0) * Real.log p.N ^ Ct *
              (p.thetaPark * p.N ^ (-(2 * p.β))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.2 hj.2
          · intro j _ _
            refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg (zero_le_one.trans hlog) _))
              (mul_nonneg hTP (Real.rpow_nonneg hNpos.le _))
            split_ifs <;> simp
      _ = Ct * Real.log p.N ^ Ct * (p.thetaPark * p.N ^ (-(2 * p.β))) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hCt, hM]
  have hpoly : Ct * Real.log p.N ^ Ct * (p.thetaPark * p.N ^ (-(2 * p.β))) ≤ p.thetaPark := by
    have h1 := hN1 p.N hN1'
    rw [hpβ] at *
    calc Ct * Real.log p.N ^ Ct * (p.thetaPark * p.N ^ (-(2 * β)))
        ≤ p.N ^ (2 * β) * (p.thetaPark * p.N ^ (-(2 * β))) := by gcongr
      _ = p.thetaPark * (p.N ^ (2 * β) * p.N ^ (-(2 * β))) := by ring
      _ = p.thetaPark := by rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hmain := layer_sup_bound_aux_main Pr p R Nprev hA t ht x
  calc |Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t x +
        ∑ j ∈ Finset.Ico 2 (p.M + 1), Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x|
      ≤ |Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t x| +
        |∑ j ∈ Finset.Ico 2 (p.M + 1), Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x| :=
          abs_add_le _ _
    _ ≤ 2 * p.thetaPark + p.thetaPark := add_le_add hmain ((habs.trans htail').trans hpoly)
    _ = 3 * p.thetaPark := by ring

/-- The coefficient of a presentation multiplied by a function of time `φ` is `φ t` times the
coefficient. -/
private theorem pieces_flat_at_tIn_auxCoef (φ : ℝ → ℝ) (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    (Analysis.Pres.smulFun (fun t _ ↦ φ t) P).coef l s t x = φ t * P.coef l s t x := by
  unfold Analysis.Pres.coef Analysis.Pres.smulFun
  split_ifs <;> simp

/-- Multiplication of presentations by a function of time distributes over their sum. -/
private theorem pieces_flat_at_tIn_auxAdd (φ : ℝ → ℝ) (P Q : Analysis.Pres) :
    Analysis.Pres.add (Analysis.Pres.smulFun (fun t _ ↦ φ t) P)
      (Analysis.Pres.smulFun (fun t _ ↦ φ t) Q) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Analysis.Pres.add P Q) := by
  unfold Analysis.Pres.add
  simp only [pieces_flat_at_tIn_auxCoef]
  unfold Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  ring

/-- Multiplication by a function of time commutes with negation of a presentation. -/
private theorem pieces_flat_at_tIn_auxNeg (φ : ℝ → ℝ) (P : Analysis.Pres) :
    Analysis.Pres.neg (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Analysis.Pres.neg P) := by
  unfold Analysis.Pres.neg Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  ring

/-- A function of time times the zero presentation is zero. -/
private theorem pieces_flat_at_tIn_auxZero (φ : ℝ → ℝ) :
    Analysis.Pres.smulFun (fun t _ ↦ φ t) Analysis.Pres.zero = Analysis.Pres.zero := by
  unfold Analysis.Pres.zero Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext _ _ t _
  ring

/-- Multiplication by a function of time commutes with `Ppos`, the restriction to positive
harmonics. -/
private theorem pieces_flat_at_tIn_auxPpos (φ : ℝ → ℝ) (P : Analysis.Pres) :
    Analysis.Pres.Ppos (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Analysis.Pres.Ppos P) := by
  unfold Analysis.Pres.Ppos Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  split_ifs <;> ring

/-- Multiplication by a function of time commutes with multiplication by any function of time and
space. -/
private theorem pieces_flat_at_tIn_auxSmulFun (φ : ℝ → ℝ) (a : ℝ → R2 → ℝ) (P : Analysis.Pres) :
    Analysis.Pres.smulFun a (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Analysis.Pres.smulFun a P) := by
  unfold Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  ring

/-- Multiplying by `ψ` and then by `φ`, both functions of time, is multiplying by `φ ψ`. -/
private theorem pieces_flat_at_tIn_auxSmulSmul (φ ψ : ℝ → ℝ) (P : Analysis.Pres) :
    Analysis.Pres.smulFun (fun t _ ↦ φ t) (Analysis.Pres.smulFun (fun t _ ↦ ψ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t * ψ t) P := by
  unfold Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  ring

/-- Multiplications of a presentation by two functions of time commute. -/
private theorem pieces_flat_at_tIn_auxSmulComm (ψ φ : ℝ → ℝ) (P : Analysis.Pres) :
    Analysis.Pres.smulFun (fun t _ ↦ ψ t) (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Analysis.Pres.smulFun (fun t _ ↦ ψ t) P) := by
  rw [pieces_flat_at_tIn_auxSmulSmul, pieces_flat_at_tIn_auxSmulSmul]
  unfold Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  ring

/-- Multiplication by a function of time commutes with `presGradCoeff`, the gradient of the
coefficients. -/
private theorem pieces_flat_at_tIn_auxPGC (φ : ℝ → ℝ) (i : Fin 2) (P : Analysis.Pres) :
    presGradCoeff i (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (presGradCoeff i P) := by
  unfold presGradCoeff Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  exact pd_const_mul (φ t) (P.g l s t) i x

/-- Multiplication by a function of time commutes with `presGrad`, the gradient of a realised
presentation in presentation form. -/
private theorem pieces_flat_at_tIn_auxPG (φ : ℝ → ℝ) (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2)
    (P : Analysis.Pres) :
    presGrad X N i (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (presGrad X N i P) := by
  have hpd : ∀ (l : ℕ) (s : Fin 2) (t : ℝ) (x : R2), pd i (fun x ↦ φ t * P.g l s t x) x =
      φ t * pd i (P.g l s t) x := fun l s t x ↦ pd_const_mul (φ t) (P.g l s t) i x
  unfold presGrad Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  split_ifs <;> simp only [hpd] <;> ring

/-- Multiplication by a function of time commutes with `omToTrig`. -/
private theorem pieces_flat_at_tIn_auxOT (φ : ℝ → ℝ) (P : Analysis.Pres) :
    omToTrig (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (omToTrig P) := by
  unfold omToTrig Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  split_ifs <;> ring

/-- Multiplication by a function of time commutes with `trigToOm`. -/
private theorem pieces_flat_at_tIn_auxTO (φ : ℝ → ℝ) (P : Analysis.Pres) :
    trigToOm (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (trigToOm P) := by
  unfold trigToOm Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  split_ifs <;> ring

/-- `requad` is homogeneous: scaling both inputs by `c` scales the output by `c`. -/
private theorem pieces_flat_at_tIn_auxRequad (c a b : ℝ) (q s : Fin 2) :
    requad q (c * a) (c * b) s =
    c * requad q a b s := by
  unfold requad
  split_ifs <;> ring

/-- Multiplication by a function of time commutes with the frozen velocity `uFrPres`. -/
private theorem pieces_flat_at_tIn_auxUFr (φ : ℝ → ℝ) (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2) :
    uFrPres ξ (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) m =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (uFrPres ξ P m) := by
  unfold uFrPres Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← pieces_flat_at_tIn_auxRequad, mul_zero]
  congr 1
  ring

/-- The product of presentations multiplied by `φ` and by `ψ` is the product multiplied by `φ ψ`. -/
private theorem pieces_flat_at_tIn_auxMul (φ ψ : ℝ → ℝ) (P Q : Analysis.Pres) :
    Analysis.Pres.mul (Analysis.Pres.smulFun (fun t _ ↦ φ t) P)
      (Analysis.Pres.smulFun (fun t _ ↦ ψ t) Q) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t * ψ t) (Analysis.Pres.mul P Q) := by
  unfold Analysis.Pres.mul Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  split_ifs <;> ring

/-- The dot product of two vector presentations multiplied by `φ` and by `ψ` is their dot product
multiplied by `φ ψ`. -/
private theorem pieces_flat_at_tIn_auxDot (φ ψ : ℝ → ℝ) (U V : Fin 2 → Analysis.Pres) :
    Analysis.Pres.dot (fun m ↦ Analysis.Pres.smulFun (fun t _ ↦ φ t) (U m)) (fun m ↦
      Analysis.Pres.smulFun (fun t _ ↦ ψ t) (V m)) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t * ψ t) (Analysis.Pres.dot U V) := by
  unfold Analysis.Pres.dot
  rw [pieces_flat_at_tIn_auxMul, pieces_flat_at_tIn_auxMul, pieces_flat_at_tIn_auxAdd]

/-- The temperature part of `Pres2.smulTime φ P` is `P.th` multiplied by `φ`. -/
private theorem pieces_flat_at_tIn_auxSmulTimeTh (φ : ℝ → ℝ) (P : Pres2) :
    (Pres2.smulTime φ P).th = Analysis.Pres.smulFun (fun t _ ↦ φ t) P.th := rfl

/-- The vorticity part of `Pres2.smulTime φ P` is `P.om` multiplied by `φ`. -/
private theorem pieces_flat_at_tIn_auxSmulTimeOm (φ : ℝ → ℝ) (P : Pres2) :
    (Pres2.smulTime φ P).om = Analysis.Pres.smulFun (fun t _ ↦ φ t) P.om := rfl

/-- `Pres2.smulTime φ ∘ Pres2.smulTime ψ = Pres2.smulTime (φ ψ)`. -/
private theorem pieces_flat_at_tIn_auxST2 (φ ψ : ℝ → ℝ) (P : Pres2) :
    Pres2.smulTime φ (Pres2.smulTime ψ P) = Pres2.smulTime (fun t ↦ φ t * ψ t) P := by
  unfold Pres2.smulTime
  rw [pieces_flat_at_tIn_auxSmulSmul, pieces_flat_at_tIn_auxSmulSmul]

/-- `Pres2.smulTime` commutes with negation. -/
private theorem pieces_flat_at_tIn_auxNeg2 (φ : ℝ → ℝ) (P : Pres2) :
    Pres2.neg (Pres2.smulTime φ P) = Pres2.smulTime φ (Pres2.neg P) := by
  unfold Pres2.neg Pres2.smulTime
  rw [pieces_flat_at_tIn_auxNeg, pieces_flat_at_tIn_auxNeg]

/-- `Pres2.smulTime` distributes over sums. -/
private theorem pieces_flat_at_tIn_auxAdd2 (φ : ℝ → ℝ) (P Q : Pres2) :
    Pres2.add (Pres2.smulTime φ P) (Pres2.smulTime φ Q) = Pres2.smulTime φ (Pres2.add P Q) := by
  unfold Pres2.add Pres2.smulTime
  rw [pieces_flat_at_tIn_auxAdd, pieces_flat_at_tIn_auxAdd]

/-- `Pres2.smulTime φ` of zero is zero. -/
private theorem pieces_flat_at_tIn_auxZero2 (φ : ℝ → ℝ) : Pres2.smulTime φ Pres2.zero =
    Pres2.zero := by
  unfold Pres2.zero Pres2.smulTime
  rw [pieces_flat_at_tIn_auxZero]

/-- `Pres2.smulTime φ` commutes with finite sums `Pres2.sum`. -/
private theorem pieces_flat_at_tIn_auxSum2 (φ : ℝ → ℝ) (F : ℕ → Pres2) :
    ∀ n, Pres2.sum (fun i ↦ Pres2.smulTime φ (F i)) n = Pres2.smulTime φ (Pres2.sum F n)
  | 0 => by simp only [Pres2.sum, pieces_flat_at_tIn_auxZero2]
  | n + 1 => by simp only [Pres2.sum, pieces_flat_at_tIn_auxSum2 φ F n, pieces_flat_at_tIn_auxAdd2]

/-- `Pres2.smulTime φ` commutes with the partial sums `Def46.sumTo` of a family of pieces. -/
private theorem pieces_flat_at_tIn_auxSumTo (φ : ℝ → ℝ) (Z : ℕ → Pres2) (n : ℕ) :
    Def46.sumTo (fun i ↦ Pres2.smulTime φ (Z i)) n = Pres2.smulTime φ (Def46.sumTo Z n) :=
  pieces_flat_at_tIn_auxSum2 φ (fun i ↦ Z (i + 1)) n

/-- A complex partial derivative of `c · a` is `c` times that of `a`, for real `c`. -/
private theorem pieces_flat_at_tIn_auxPdC (c : ℝ) (a : R2 → ℂ) (i : Fin 2) :
    (pdC i fun y ↦ (c : ℂ) * a y) = fun x ↦ (c : ℂ) * pdC i a x := by
  funext x
  unfold pdC
  have h : (fun y ↦ (c : ℂ) * a y) = c • a := by rfl
  rw [h, fderiv_const_smul_field]
  simp [Complex.real_smul]

/-- `parT` is linear under scaling by a real constant. -/
private theorem pieces_flat_at_tIn_auxParT (c N : ℝ) (φl : R2 → ℝ) (a : R2 → ℂ) (x : R2) :
    parT N φl (fun y ↦ (c : ℂ) * a y) x = (c : ℂ) * parT N φl a x := by
  unfold parT lapC
  simp only [pieces_flat_at_tIn_auxPdC]
  ring

/-- Each term `parA k` of the local velocity expansion is linear under scaling of the coefficient by
a real constant. -/
private theorem pieces_flat_at_tIn_auxParA (c N : ℝ) (φl g : R2 → ℝ) :
    ∀ k, parA N φl (fun y ↦ c * g y) k = fun x ↦ (c : ℂ) * parA N φl g k x
  | 0 => by
    funext x
    simp only [parA]
    push_cast
    ring
  | k + 1 => by
    funext x
    simp only [parA]
    rw [pieces_flat_at_tIn_auxParA c N φl g k, pieces_flat_at_tIn_auxParT]
    ring

/-- The truncated local velocity expansion `parAK` is linear under scaling by a real constant. -/
private theorem pieces_flat_at_tIn_auxParAK (c N : ℝ) (φl g : R2 → ℝ) (K : ℕ) :
    parAK N φl (fun y ↦ c * g y) K = fun x ↦ (c : ℂ) * parAK N φl g K x := by
  funext x
  unfold parAK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pieces_flat_at_tIn_auxParA]

/-- The complex envelope of the local velocity `uMenvC` is linear under scaling by a real
constant. -/
private theorem pieces_flat_at_tIn_auxUMenvC (c N : ℝ) (M : ℕ) (φl g : R2 → ℝ)
    (i : Fin 2) (x : R2) :
    uMenvC M N φl (fun y ↦ c * g y) i x = (c : ℂ) * uMenvC M N φl g i x := by
  unfold uMenvC
  rw [pieces_flat_at_tIn_auxParAK, pieces_flat_at_tIn_auxPdC]
  ring

/-- The local velocity `uMpacket` of a scaled coefficient is the scaled pair. -/
private theorem pieces_flat_at_tIn_auxPacket (c N : ℝ) (M : ℕ) (φl g : R2 → ℝ)
    (m : Fin 2) (x : R2) :
    uMpacket M N φl (fun y ↦ c * g y) m x =
      (c * (uMpacket M N φl g m x).1, c * (uMpacket M N φl g m x).2) := by
  unfold uMpacket
  split_ifs <;>
    simp only [pieces_flat_at_tIn_auxUMenvC, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_neg]

/-- Multiplication by a function of time commutes with the local velocity `uMpres` of a
presentation. -/
private theorem pieces_flat_at_tIn_auxUM (φ : ℝ → ℝ) (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Analysis.Pres) (m : Fin 2) :
    uMpres M X N (Analysis.Pres.smulFun (fun t _ ↦ φ t) P) m =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (uMpres M X N P m) := by
  unfold uMpres Analysis.Pres.smulFun
  dsimp only
  congr 1
  funext l s t x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show (fun x ↦ φ t * P.g l q t x) = fun y ↦ φ t * P.g l q t y from rfl,
      pieces_flat_at_tIn_auxPacket,
    pieces_flat_at_tIn_auxRequad]

/-- Multiplying all pieces by `φ` multiplies the curvature torque error `FtOm_torqueCurv` by `φ`. -/
private theorem pieces_flat_at_tIn_auxTqC {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtOm_torqueCurv R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_torqueCurv R N Z j) := by
  unfold Def46.FtOm_torqueCurv Analysis.Pres.smulFun Pres2.smulTime
  simp only
  congr 1
  funext l s t x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← pieces_flat_at_tIn_auxRequad, mul_zero]
  congr 1
  simp only [Analysis.Pres.smulFun]
  ring

/-- Multiplying all pieces by `φ` multiplies the envelope torque error `FtOm_torqueEnv` by `φ`. -/
private theorem pieces_flat_at_tIn_auxTqE {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtOm_torqueEnv R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_torqueEnv R N Z j) := by
  unfold Def46.FtOm_torqueEnv Analysis.Pres.smulFun Pres2.smulTime
  simp only
  congr 1
  funext l s t x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← pieces_flat_at_tIn_auxRequad, mul_zero]
  congr 1
  simp only [Analysis.Pres.smulFun]
  rw [pd_const_mul]
  ring

/-- Multiplying all pieces by `φ` multiplies the quadratic temperature error `FtTh_quad` by `φ²`. -/
private theorem pieces_flat_at_tIn_auxFtThQuad {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtTh_quad R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t * φ t) (Def46.FtTh_quad R N Z j) := by
  unfold Def46.FtTh_quad Def46.quadTh
  simp only [pieces_flat_at_tIn_auxSumTo, pieces_flat_at_tIn_auxSmulTimeTh,
      pieces_flat_at_tIn_auxSmulTimeOm,
    pieces_flat_at_tIn_auxUM, pieces_flat_at_tIn_auxPG, pieces_flat_at_tIn_auxDot,
      pieces_flat_at_tIn_auxAdd,
    pieces_flat_at_tIn_auxPpos]

/-- Multiplying all pieces by `φ` multiplies the Taylor temperature error `FtTh_taylor` by `φ`. -/
private theorem pieces_flat_at_tIn_auxFtThTaylor {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtTh_taylor R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_taylor R N Z j) := by
  unfold Def46.FtTh_taylor
  simp only [pieces_flat_at_tIn_auxSmulTimeOm, pieces_flat_at_tIn_auxUM,
      pieces_flat_at_tIn_auxSmulFun,
    pieces_flat_at_tIn_auxAdd]

/-- Multiplying all pieces by `φ` multiplies the frozen velocity temperature error `FtTh_frozen` by
`φ`. -/
private theorem pieces_flat_at_tIn_auxFtThFrozen {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtTh_frozen R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_frozen R N Z j) := by
  unfold Def46.FtTh_frozen
  simp only [pieces_flat_at_tIn_auxSmulTimeOm, pieces_flat_at_tIn_auxUM, pieces_flat_at_tIn_auxUFr,
    pieces_flat_at_tIn_auxNeg, pieces_flat_at_tIn_auxAdd]
  rw [pieces_flat_at_tIn_auxSmulComm (fun t ↦ B.G t 0) φ,
      pieces_flat_at_tIn_auxSmulComm (fun t ↦ B.G t 1) φ,
    pieces_flat_at_tIn_auxAdd]

/-- Multiplying all pieces by `φ` multiplies the transport temperature error `FtTh_transport` by
`φ`. -/
private theorem pieces_flat_at_tIn_auxFtThTransport {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtTh_transport R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_transport R N Z j) := by
  unfold Def46.FtTh_transport
  simp only [pieces_flat_at_tIn_auxSmulTimeTh, pieces_flat_at_tIn_auxPGC,
      pieces_flat_at_tIn_auxSmulFun,
    pieces_flat_at_tIn_auxAdd]

/-- Multiplying all pieces by `φ` multiplies the quadratic vorticity error `FtOm_quad` by `φ²`. -/
private theorem pieces_flat_at_tIn_auxFtOmQuad {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtOm_quad R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t * φ t) (Def46.FtOm_quad R N Z j) := by
  unfold Def46.FtOm_quad Def46.quadOm
  simp only [pieces_flat_at_tIn_auxSumTo, pieces_flat_at_tIn_auxSmulTimeOm,
    pieces_flat_at_tIn_auxUM, pieces_flat_at_tIn_auxOT, pieces_flat_at_tIn_auxPG,
      pieces_flat_at_tIn_auxDot,
    pieces_flat_at_tIn_auxAdd, pieces_flat_at_tIn_auxPpos]

/-- Multiplying all pieces by `φ` multiplies the Taylor vorticity error `FtOm_taylor` by `φ`. -/
private theorem pieces_flat_at_tIn_auxFtOmTaylor {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtOm_taylor R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_taylor R N Z j) := by
  unfold Def46.FtOm_taylor
  simp only [pieces_flat_at_tIn_auxSmulTimeOm, pieces_flat_at_tIn_auxUM,
      pieces_flat_at_tIn_auxSmulFun,
    pieces_flat_at_tIn_auxAdd]

/-- Multiplying all pieces by `φ` multiplies the transport vorticity error `FtOm_transport` by
`φ`. -/
private theorem pieces_flat_at_tIn_auxFtOmTransport {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.FtOm_transport R N (fun i ↦ Pres2.smulTime φ (Z i)) j =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_transport R N Z j) := by
  unfold Def46.FtOm_transport
  simp only [pieces_flat_at_tIn_auxSmulTimeOm, pieces_flat_at_tIn_auxOT, pieces_flat_at_tIn_auxPGC,
    pieces_flat_at_tIn_auxSmulFun, pieces_flat_at_tIn_auxAdd]

/-- The error `Def46.Ft` passed on by pieces all multiplied by `φ` is `φ` times the error with the
quadratic terms carrying one more factor `φ`. -/
private theorem pieces_flat_at_tIn_auxFt {κ : ℝ} {M : ℕ} {B : Background} (φ : ℝ → ℝ)
    (R : RecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Pres2) (j : ℕ) :
    Def46.Ft R N (fun i ↦ Pres2.smulTime φ (Z i)) j = Pres2.smulTime φ
      ⟨Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_quad R N Z j))
            (Def46.FtTh_taylor R N Z j))
          (Def46.FtTh_frozen R N Z j)) (Def46.FtTh_transport R N Z j),
       trigToOm (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_quad R N Z j))
            (Def46.FtOm_taylor R N Z j))
          (Def46.FtOm_transport R N Z j)) (Def46.FtOm_torqueCurv R N Z j)) (Def46.FtOm_torqueEnv
            R N Z j))⟩ := by
  unfold Def46.Ft Def46.FtTh Def46.FtOmTrig
  rw [pieces_flat_at_tIn_auxFtThQuad, pieces_flat_at_tIn_auxFtThTaylor,
      pieces_flat_at_tIn_auxFtThFrozen,
    pieces_flat_at_tIn_auxFtThTransport, pieces_flat_at_tIn_auxFtOmQuad,
      pieces_flat_at_tIn_auxFtOmTaylor,
    pieces_flat_at_tIn_auxFtOmTransport, pieces_flat_at_tIn_auxTqC, pieces_flat_at_tIn_auxTqE,
    ← pieces_flat_at_tIn_auxSmulSmul φ φ, ← pieces_flat_at_tIn_auxSmulSmul φ φ]
  unfold Pres2.smulTime
  simp only [pieces_flat_at_tIn_auxAdd, pieces_flat_at_tIn_auxTO]

/-- `solOpPair` is linear under scaling both data by a constant. -/
private theorem pieces_flat_at_tIn_auxSolPair {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (νl c : ℝ)
    (gθ gω : R2 → ℝ) (s t : ℝ) :
    solOpPair R νl (fun y ↦ c * gθ y) (fun y ↦ c * gω y) s t =
      (fun x ↦ c * (solOpPair R νl gθ gω s t).1 x, fun x ↦ c * (solOpPair R νl gθ gω s t).2 x) := by
  unfold solOpPair
  have hv : ∀ x : R2, (c * gθ (R.backLabel t s x)) • (e 0 : R2) +
      (c * gω (R.backLabel t s x) / νl) • e 1 =
      c • ((gθ (R.backLabel t s x)) • e 0 + (gω (R.backLabel t s x) / νl) • e 1) := fun x ↦ by
    rw [smul_add, smul_smul, smul_smul, mul_div_assoc]
  simp only [Prod.mk.injEq]
  constructor
  · funext x
    rw [hv, map_smul, PiLp.smul_apply, smul_eq_mul]
  · funext x
    rw [hv, map_smul, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Evolving `P` multiplied by `φ` from time `s` gives the evolution of `P` multiplied by the
constant `φ s`. -/
private theorem pieces_flat_at_tIn_auxSol {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (φ : ℝ → ℝ)
    (s : ℝ) (P : Pres2) :
    solOp R N s (Pres2.smulTime φ P) = Pres2.smulTime (fun _ ↦ φ s) (solOp R N s P) := by
  have hc : ∀ (Q : Analysis.Pres) (l : ℕ) (q : Fin 2),
      (Analysis.Pres.smulFun (fun t _ ↦ φ t) Q).coef l q s =
      fun y ↦ φ s * Q.coef l q s y := fun Q l q ↦ funext fun y ↦
        pieces_flat_at_tIn_auxCoef φ Q l q s y
  unfold solOp Pres2.smulTime
  simp only [Analysis.Pres.smulFun, Pres2.mk.injEq, Analysis.Pres.mk.injEq, true_and]
  constructor
  · funext l q t x
    rw [show (⟨P.th.L, fun l s t x ↦ φ t * P.th.g l s t x⟩ : Analysis.Pres) =
        Analysis.Pres.smulFun (fun t _ ↦ φ t) P.th
      from rfl, show (⟨P.om.L, fun l s t x ↦ φ t * P.om.g l s t x⟩ : Analysis.Pres) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) P.om from rfl, hc, hc, pieces_flat_at_tIn_auxSolPair]
  · funext l q t x
    rw [show (⟨P.th.L, fun l s t x ↦ φ t * P.th.g l s t x⟩ : Analysis.Pres) =
        Analysis.Pres.smulFun (fun t _ ↦ φ t) P.th
      from rfl, show (⟨P.om.L, fun l s t x ↦ φ t * P.om.g l s t x⟩ : Analysis.Pres) =
      Analysis.Pres.smulFun (fun t _ ↦ φ t) P.om from rfl, hc, hc, pieces_flat_at_tIn_auxSolPair]

/-- A smooth function vanishing on `s ≤ 0` has zero derivative there. -/
private theorem pieces_flat_at_tIn_auxDerivZero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ s ≤ 0, f s = 0) :
    ∀ s ≤ 0, deriv f s = 0 := by
  have hneg : ∀ s < 0, deriv f s = 0 := by
    intro s hs
    have hev : f =ᶠ[nhds s] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun y hy ↦ h0 y (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  intro s hs
  rcases lt_or_eq_of_le hs with hs' | rfl
  · exact hneg s hs'
  · have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
    have h1 : Filter.Tendsto (deriv f) (nhdsWithin 0 (Iio 0)) (nhds (deriv f 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (deriv f) (nhdsWithin 0 (Iio 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hneg y hy).symm)
    exact tendsto_nhds_unique h1 h2

/-- Hadamard's lemma for a smooth function vanishing on `s ≤ 0`: `f s = s v s` with `v` smooth and
vanishing on `s ≤ 0`. -/
private theorem pieces_flat_at_tIn_auxHad {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ s ≤ 0, f s = 0) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ s ≤ 0, v s = 0) ∧ ∀ s, f s = s * v s := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  refine ⟨fun s ↦ ∫ σ in (0 : ℝ)..1, deriv f (σ * s), ?_, ?_, ?_⟩
  · have hF : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ deriv f (z.2.1 * z.2.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) :=
      (hd.comp ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd))).contDiffOn
    have hP := Kit.parametricPrimitive_contDiffOn (X := ℝ) (E := ℝ) 0 1 zero_le_one
      (fun (_ : ℝ) (σ : ℝ) (s : ℝ) ↦ deriv f (σ * s)) hF
    have hcomp : ContDiffOn ℝ ∞ ((fun z : ℝ × ℝ ↦ ∫ σ in (0 : ℝ)..z.1, deriv f (σ * z.2)) ∘
        fun s : ℝ ↦ ((1 : ℝ), s))
        univ :=
      hP.comp (contDiffOn_const.prodMk contDiffOn_id) fun s _ ↦ ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
    exact contDiffOn_univ.1 hcomp
  · intro s hs
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun σ hσ ↦ ?_).trans (by simp)
    rw [uIcc_of_le zero_le_one] at hσ
    exact pieces_flat_at_tIn_auxDerivZero hf h0 _ (by nlinarith [hσ.1, hσ.2, hs])
  · intro s
    have hderiv : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun σ ↦ f (σ * s)) (deriv f (σ * s) * s) σ := by
      intro σ _
      have := (hdiff (σ * s)).hasDerivAt.comp σ ((hasDerivAt_id σ).mul_const s)
      simpa [Function.comp_def] using this
    have hint : IntervalIntegrable (fun σ ↦ deriv f (σ * s) * s) MeasureTheory.volume 0 1 :=
      ((hd.continuous.comp (continuous_id.mul continuous_const)).mul
        continuous_const).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, zero_mul, h0 0 le_rfl, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_mul_const, mul_comm]

/-- A smooth function vanishing on `s ≤ 0` is `s ^ n v s` for every `n`, with `v` smooth and
vanishing on `s ≤ 0`. -/
private theorem pieces_flat_at_tIn_auxHadN {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ s ≤ 0, f s = 0) :
    ∀ n : ℕ, ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ s ≤ 0, v s = 0) ∧ ∀ s, f s = s ^ n * v s
  | 0 => ⟨f, hf, h0, fun s ↦ by simp⟩
  | n + 1 => by
    obtain ⟨v, hv, hv0, hvf⟩ := pieces_flat_at_tIn_auxHadN hf h0 n
    obtain ⟨w, hw, hw0, hwv⟩ := pieces_flat_at_tIn_auxHad hv hv0
    exact ⟨w, hw, hw0, fun s ↦ by rw [hvf, hwv, pow_succ]; ring⟩

/-- Change of variables `s = a + σ (t - a)` in `∫ a..t, (s - a) ^ n K s`, which pulls out
`(t - a) ^ (n + 1)`. -/
private theorem pieces_flat_at_tIn_auxSubst (K : ℝ → ℝ) (a t : ℝ) (n : ℕ) :
    ∫ s in a..t, (s - a) ^ n * K s = (t - a) ^ (n + 1) * ∫ σ in (0 : ℝ)..1,
      σ ^ n * K (a + σ * (t - a)) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (E := ℝ) (a := 0) (b := 1)
    (fun s ↦ (s - a) ^ n * K s) (t - a) a
  beta_reduce at h
  have h1 : (t - a) * 0 + a = a := by ring
  have h2 : (t - a) * 1 + a = t := by ring
  rw [h1, h2, smul_eq_mul] at h
  rw [← h]
  have h3 : (∫ x in (0 : ℝ)..1, ((t - a) * x + a - a) ^ n * K ((t - a) * x + a)) =
      (t - a) ^ n * ∫ σ in (0 : ℝ)..1, σ ^ n * K (a + σ * (t - a)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    change ((t - a) * σ + a - a) ^ n * K ((t - a) * σ + a) =
        (t - a) ^ n * (σ ^ n * K (a + σ * (t - a)))
    rw [add_sub_cancel_right, mul_pow, add_comm ((t - a) * σ) a, mul_comm (t - a) σ]
    ring
  rw [h3, pow_succ]
  ring

/-- The rescaled integral `∫ 0..1, σ ^ n K (t, a + σ (t - a))` of a jointly smooth kernel is jointly
smooth in `(t, x)`. -/
private theorem pieces_flat_at_tIn_auxJint {a b : ℝ} {K : ℝ × ℝ → R2 → ℝ}
    (hK : ContDiffOn ℝ ∞ (Function.uncurry K) ((Icc a b ×ˢ Icc a b) ×ˢ univ)) (n : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t x ↦ ∫ σ in (0 : ℝ)..1, σ ^ n * K (t, a + σ * (t - a)) x)
      (Icc a b ×ˢ univ) := by
  have hmap : ContDiff ℝ ∞ fun z : (ℝ × R2) × ℝ ↦
      (((z.1.1, a + z.2 * (z.1.1 - a)) : ℝ × ℝ), z.1.2) := by
    fun_prop
  have hmaps : MapsTo (fun z : (ℝ × R2) × ℝ ↦ (((z.1.1, a + z.2 * (z.1.1 - a)) : ℝ × ℝ), z.1.2))
      ((Icc a b ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) ((Icc a b ×ˢ Icc a b) ×ˢ univ) := by
    intro z hz
    obtain ⟨⟨ht, -⟩, hσ⟩ := hz
    refine ⟨⟨ht, ?_, ?_⟩, mem_univ _⟩
    · nlinarith [hσ.1, ht.1]
    · nlinarith [hσ.2, ht.2, ht.1, hσ.1]
  have hF : ContDiffOn ℝ ∞ (fun z : (ℝ × R2) × ℝ ↦ z.2 ^ n * K (z.1.1, a + z.2 * (z.1.1 - a)) z.1.2)
      ((Icc a b ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
    (contDiffOn_snd.pow n).mul (hK.comp hmap.contDiffOn hmaps)
  have hP := Kit.parametricPrimitive_core_contDiffOn (X := R2) (E := ℝ) 0 1 a b zero_le_one
    (fun t x σ ↦ σ ^ n * K (t, a + σ * (t - a)) x) hF
  have hcomp := hP.comp ((contDiffOn_const (c := (1 : ℝ))).prodMk contDiffOn_id)
    (fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hz⟩)
  exact hcomp

/-- A function jointly smooth on `[a, b] × ℝ²` and supported in a fixed closed ball has all space
derivatives of order at most `m` bounded uniformly in time. -/
private theorem pieces_flat_at_tIn_auxUnif {a b r : ℝ} (hab : a < b) :
    ∀ (m : ℕ) {g : ℝ → R2 → ℝ}, ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) r, g t x = 0) →
      ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ x, |iteratedPartialDeriv w (g t) x| ≤ C := by
  intro m
  induction m with
  | zero =>
    intro g hg hs
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : R2) r)).exists_bound_of_continuousOn
      (hg.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    refine ⟨max C 0, le_max_right _ _, fun t ht w hw x ↦ ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    simp only [iteratedPartialDeriv_word]
    by_cases hx : x ∈ Metric.closedBall (0 : R2) r
    · have := hC (t, x) ⟨ht, hx⟩
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [hs t ht x hx, abs_zero]; exact le_max_right _ _
  | succ m ih =>
    intro g hg hs
    have hAU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    obtain ⟨C0, hC0, h0⟩ := ih hg hs
    have hgi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry fun t x ↦ ∂[i] (g t) x)
        (Icc a b ×ˢ univ) :=
      fun i ↦ piece_jointSmooth_auxJ_pderiv hAU i hg
    have hsi : ∀ i : Fin 2, ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) r,
        ∂[i] (g t) x = 0 := by
      intro i t ht x hx
      have hsupp : tsupport (g t) ⊆ Metric.closedBall (0 : R2) r := by
        refine closure_minimal (fun y hy ↦ by_contra fun h' ↦
            (Function.mem_support.1 hy) (hs t ht y h')) Metric.isClosed_closedBall
      have : x ∉ tsupport (∂[i] (g t)) := fun h ↦ hx (hsupp (PDE.tsupport_partialDeriv_subset i h))
      exact image_eq_zero_of_notMem_tsupport this
    obtain ⟨C1, _, h1⟩ := ih (hgi 0) (hsi 0)
    obtain ⟨C2, _, h2⟩ := ih (hgi 1) (hsi 1)
    refine ⟨max C0 (max C1 C2), le_max_of_le_left hC0, fun t ht w hw x ↦ ?_⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
    · exact (h0 t ht [] (by simp) x).trans (le_max_left _ _)
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hw ⊢
      rw [Analysis.iterPartial_append]
      change |iteratedPartialDeriv w' (∂[i] (g t)) x| ≤ _
      fin_cases i
      · exact (h1 t ht w' (by omega) x).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (h2 t ht w' (by omega) x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A pointwise bound `C` on derivatives up to order `m` gives `cnorm m (c f) ≤ |c| C`. -/
private theorem pieces_flat_at_tIn_auxScaleCnorm (m : ℕ) (c : ℝ) {f : R2 → ℝ} {C : ℝ}
    (h : ∀ w : List (Fin 2), w.length ≤ m → ∀ x, |iteratedPartialDeriv w f x| ≤ C) :
    Analysis.cnorm m (fun x ↦ c * f x) ≤ ENNReal.ofReal (|c| * C) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h w hw x) (abs_nonneg _)

/-- The evolution of a presentation has zero coefficients above its length. -/
private theorem pieces_flat_at_tIn_auxSolZero {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N s : ℝ) (P : Pres2)
    {l : ℕ} (hl : max P.th.L P.om.L < l) (q : Fin 2) (t : ℝ) (x : R2) :
    (solOp R N s P).th.g l q t x = 0 ∧ (solOp R N s P).om.g l q t x = 0 := by
  have h1 : P.th.coef l q s = fun _ ↦ 0 := by
    funext y; unfold Analysis.Pres.coef; rw [ite_eq_right (by omega)]
  have h2 : P.om.coef l q s = fun _ ↦ 0 := by
    funext y; unfold Analysis.Pres.coef; rw [ite_eq_right (by omega)]
  unfold solOp
  dsimp only
  rw [h1, h2]
  unfold solOpPair
  simp

/-- Joint smoothness of the error passed on by the pieces, in the form with an extra factor `φ` on
the quadratic terms, given joint smoothness and support in a ball of the pieces. -/
private theorem pieces_flat_at_tIn_auxJG {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (hN : N ≠ 0)
    (hwf : B.WellFormed) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Icc B.tIn B.τ))
    {Z : ℕ → Pres2} (hZ : ∀ i,
      ((∀ (l : ℕ) (sl : Fin 2),
        ContDiffOn ℝ ∞ (Function.uncurry ((Z i).th.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Z i).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ))))
    (hZs : ∀ i, (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      ((Z i).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Z i).om).g l sl t x = 0)) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry
        (((⟨Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.add (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_quad R N Z j))
            (Def46.FtTh_taylor R N Z j)) (Def46.FtTh_frozen R N Z j))
      (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j)) (Def46.FtOm_transport R N Z j))
        (Def46.FtOm_torqueCurv R N Z j)) (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).th.g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
        (Function.uncurry
          (((⟨Analysis.Pres.add (Analysis.Pres.add
            (Analysis.Pres.add (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_quad R N Z j))
              (Def46.FtTh_taylor R N Z j)) (Def46.FtTh_frozen R N Z j))
      (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j)) (Def46.FtOm_transport R N Z j))
        (Def46.FtOm_torqueCurv R N Z j)) (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :=
  piece_jointSmooth_of_quad_map R N hN hwf hr hpos hξ (Analysis.Pres.smulFun fun t _ ↦ φ t)
    (fun _ hP ↦ piece_jointSmooth_auxJ_P_smulFun (piece_jointSmooth_auxJ_const hφ) hP) hZ hZs j

/-- Support of the error passed on by the pieces, in the form with an extra factor `φ` on the
quadratic terms: it vanishes off any closed set off which all pieces vanish. -/
private theorem pieces_flat_at_tIn_auxSG {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (φ : ℝ → ℝ) {t : ℝ}
    {K : Set R2} (hK : IsClosed K) {Z : ℕ → Pres2}
    (hZ : ∀ i, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).om).g l sl t x = 0))) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (((⟨Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_quad R N Z j))
          (Def46.FtTh_taylor R N Z j)) (Def46.FtTh_frozen R N Z j)) (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j)) (Def46.FtOm_transport R N Z j))
        (Def46.FtOm_torqueCurv R N Z j)) (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).th).g l sl t x =
      0) ∧ (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (((⟨Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtTh_quad R N Z j))
          (Def46.FtTh_taylor R N Z j)) (Def46.FtTh_frozen R N Z j)) (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.smulFun (fun t _ ↦ φ t) (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j)) (Def46.FtOm_transport R N Z j))
        (Def46.FtOm_torqueCurv R N Z j)) (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).om).g l
      sl t x = 0)) :=
  forcing_eq_zero_off_of_map R N hK (Analysis.Pres.smulFun fun t _ ↦ φ t)
    (fun _ hP ↦ pres_smulFun_eq_zero_off _ hP) hZ j

/-- Flat start of the pieces. Above a threshold, for every `n` and `m` there is `C` with `cnorm m`
of each coefficient of each piece `j ≤ M` at most `C (t - t_in) ^ n` on the stage. The pieces vanish
to infinite order at `t_in`. -/
theorem pieces_flat_at_tIn (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ n m : ℕ, ∃ C : ℝ, ∀ j ∈ Finset.range (p.M + 1), ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm m ((piece Pr p R Nprev j).th.g l q t) ≤
          ENNReal.ofReal (C * (t - B.tIn) ^ n) ∧
        Analysis.cnorm m ((piece Pr p R Nprev j).om.g l q t) ≤
          ENNReal.ofReal (C * (t - B.tIn) ^ n) := by
  classical
  obtain ⟨Nthr, hMain⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨Nthr, fun p hpβ hpN κ B R K Nprev hG hH ↦ ?_⟩
  obtain ⟨hr, hpos, hξ, -, -⟩ := hMain p hpβ hpN R K Nprev hG hH
  have hwf := hH.wf
  have hN : p.N ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge).ne'
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  obtain ⟨hΦc, hRc⟩ := piece_jointSmooth_auxProps R hwf hG.Aflat.1 hξ
  have hDc := continuousOn_D _ hwf
  have hcyc : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      R.Phi B.tIn s (R.Phi s t x) = R.Phi B.tIn t x := by
    intro s hs t ht x
    have h := linPropagator_cocycle (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow t ht s hs B.tIn htIn
    exact DFunLike.congr_fun h x
  have hclosed : ∀ t, IsClosed (seedSupp Pr p R t) := fun t ↦
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hball : ∀ t ∈ Icc B.tIn B.τ, seedSupp Pr p R t ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun t ht ↦ (layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).2
  have toBall : ∀ {P : Pres2},
      (∀ s ∈ Icc B.tIn B.τ,
        ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((P).th).g l sl s x = 0) ∧
          (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((P).om).g l sl s x = 0))) →
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell), (P.th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell), (P.om).g l sl t x = 0) := by
    intro P h
    exact ⟨fun t ht l sl x hx ↦ (h t ht).1 l sl x fun hx' ↦
        hx (Metric.ball_subset_closedBall (hball t ht hx')),
      fun t ht l sl x hx ↦ (h t ht).2 l sl x fun hx' ↦
        hx (Metric.ball_subset_closedBall (hball t ht hx'))⟩
  have hseed :
      ((∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((seedMode Pr p).th.g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((seedMode Pr p).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
      (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
    constructor
    · intro l sl
      by_cases hc : l = 1 ∧ sl = 0
      · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (piece_jointSmooth_auxJ_xonly hf)
      · exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; simp [seedMode, hc])
            (piece_jointSmooth_auxJ_zero2 _)
    · intro _ _
      exact piece_jointSmooth_auxJ_zero2 _
  have hSolJ :
      ((∀ (l : ℕ) (sl : Fin 2),
        ContDiffOn ℝ ∞ (Function.uncurry ((solOp R p.N B.tIn (seedMode Pr p)).th.g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
        (Function.uncurry ((solOp R p.N B.tIn (seedMode Pr p)).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) := by
    constructor
    · intro l sl
      obtain ⟨h1, -⟩ := piece_jointSmooth_auxSol R p.N hΦc hRc hseed.1 hseed.2 l sl
      exact piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
          (solOp R p.N pp.2 (seedMode Pr p)).th.g l sl pp.1 x)
        ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
          (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
        (fun t ht ↦ mk_mem_prod ht htIn) h1
    · intro l sl
      obtain ⟨-, h2⟩ := piece_jointSmooth_auxSol R p.N hΦc hRc hseed.1 hseed.2 l sl
      exact piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
          (solOp R p.N pp.2 (seedMode Pr p)).om.g l sl pp.1 x)
        ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
          (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
        (fun t ht ↦ mk_mem_prod ht htIn) h2
  have hSolS : ∀ s ∈ Icc B.tIn B.τ,
      ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s,
        ((solOp R p.N B.tIn (seedMode Pr p)).th).g l sl s x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s,
        ((solOp R p.N B.tIn (seedMode Pr p)).om).g l sl s x = 0)) := fun s hs ↦
    solOp_eq_zero_off_seedSupp Pr p R p.N B.tIn s (hcyc B.tIn htIn s hs)
      (seedMode_eq_zero_off_seedSupp Pr p R (R.flow.init B.tIn htIn) B.tIn).1
      (seedMode_eq_zero_off_seedSupp Pr p R (R.flow.init B.tIn htIn) B.tIn).2
  intro n m
  obtain ⟨v, hv, -, hvw⟩ := pieces_flat_at_tIn_auxHadN Pr.hw.smooth Pr.hw.zero n
  have hφs : ContDiffOn ℝ ∞ (fun t ↦ (t - B.tIn) ^ n) (Icc B.tIn B.τ) :=
    ((contDiff_id.sub contDiff_const).pow n).contDiffOn
  have hlin : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t - B.tIn) (Icc B.tIn B.τ) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hψ : ContDiffOn ℝ ∞ (fun t ↦ Nprev ^ n * v (Nprev * (t - B.tIn))) (Icc B.tIn B.τ) :=
    (contDiff_const.mul (hv.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffOn
  have key : ∀ j, ∃ W : ℕ → Pres2,
      (∀ i, pieceFam Pr p R Nprev j i = Pres2.smulTime (fun t ↦ (t - B.tIn) ^ n) (W i)) ∧
      (∀ i,
        ((∀ (l : ℕ) (sl : Fin 2),
          ContDiffOn ℝ ∞ (Function.uncurry ((W i).th.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
        (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((W i).om.g l sl))
          (Icc B.tIn B.τ ×ˢ univ)))) ∧
      (∀ i, ∀ s ∈ Icc B.tIn B.τ,
        ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((W i).th).g l sl s x = 0) ∧
          (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((W i).om).g l sl s x = 0))) ∧
      (∀ i, ∃ L' : ℕ, ∀ l, L' < l → ∀ (q : Fin 2) (t : ℝ) (x : R2), (W i).th.g l q t x = 0 ∧
        (W i).om.g l q t x = 0) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ ↦ Pres2.zero, fun i ↦ ?_,
        fun i ↦ ⟨fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦
          piece_jointSmooth_auxJ_zero2 _⟩,
        fun i s _ ↦ ⟨pres_zero_eq_zero_off s _, pres_zero_eq_zero_off s _⟩, fun i ↦
          ⟨0, fun l _ q t x ↦ ⟨rfl, rfl⟩⟩⟩
      rw [pieces_flat_at_tIn_auxZero2]
      rfl
    | succ j ih =>
      obtain ⟨W, hW, hJ, hS, hB⟩ := ih
      have hWs := fun i ↦ toBall (hS i)
      obtain ⟨G, hGdef⟩ : ∃ G : Pres2, G =
          (⟨Analysis.Pres.add (Analysis.Pres.add
            (Analysis.Pres.add (Analysis.Pres.smulFun (fun t _ ↦ (fun t ↦ (t - B.tIn) ^ n) t)
              (Def46.FtTh_quad R p.N W j)) (Def46.FtTh_taylor R p.N W j))
            (Def46.FtTh_frozen R p.N W j)) (Def46.FtTh_transport R p.N W j),
          trigToOm
          (Analysis.Pres.add (Analysis.Pres.add
            (Analysis.Pres.add (Analysis.Pres.add
              (Analysis.Pres.smulFun (fun t _ ↦ (fun t ↦ (t - B.tIn) ^ n) t)
                (Def46.FtOm_quad R p.N W j)) (Def46.FtOm_taylor R p.N W j))
          (Def46.FtOm_transport R p.N W j)) (Def46.FtOm_torqueCurv R p.N W j))
          (Def46.FtOm_torqueEnv R p.N W j))⟩ : Pres2) := ⟨_, rfl⟩
      have hGJ :
          ((∀ (l : ℕ) (sl : Fin 2),
            ContDiffOn ℝ ∞ (Function.uncurry ((G).th.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
          (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((G).om.g l sl))
            (Icc B.tIn B.τ ×ˢ univ))) := by
        rw [hGdef]; exact pieces_flat_at_tIn_auxJG R p.N hN hwf hr hpos hξ hφs hJ hWs j
      have hGS : ∀ s ∈ Icc B.tIn B.τ,
          ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((G).th).g l sl s x = 0) ∧
            (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((G).om).g l sl s x = 0)) := by
        intro s hs
        rw [hGdef]
        exact pieces_flat_at_tIn_auxSG R p.N (fun t ↦ (t - B.tIn) ^ n) (hclosed s)
         (fun i ↦ hS i s hs) j
      have hnJ :
          ((∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Pres2.neg G).th.g l sl))
            (Icc B.tIn B.τ ×ˢ univ)) ∧
          (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Pres2.neg G).om.g l sl))
            (Icc B.tIn B.τ ×ˢ univ))) :=
        ⟨piece_jointSmooth_auxJ_P_neg hGJ.1, piece_jointSmooth_auxJ_P_neg hGJ.2⟩
      have hnS : ∀ s ∈ Icc B.tIn B.τ,
          ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((Pres2.neg G).th).g l sl s x = 0) ∧
            (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((Pres2.neg G).om).g l sl s x = 0)) :=
        fun s hs ↦ pres2_neg_eq_zero_off (hGS s hs)
      have hK := fun l sl ↦ piece_jointSmooth_auxSol R p.N hΦc hRc hnJ.1 hnJ.2 l sl
      refine ⟨fun i ↦ if i ≤ j then W i else if i = j + 1 then
          (if j = 0 then
            (Pres2.smulTime (fun t ↦ Nprev ^ n * v (Nprev * (t - B.tIn)))
              (solOp R p.N B.tIn (seedMode Pr p)))
          else
            (⟨⟨max (Pres2.neg G).th.L (Pres2.neg G).om.L, fun l q t x ↦ (t - B.tIn) *
                ∫ σ in (0 : ℝ)..1, σ ^ n *
                  (solOp R p.N (B.tIn + σ * (t - B.tIn)) (Pres2.neg G)).th.g l q t x⟩,
              ⟨max (Pres2.neg G).th.L (Pres2.neg G).om.L, fun l q t x ↦ (t - B.tIn) *
                ∫ σ in (0 : ℝ)..1, σ ^ n *
                  (solOp R p.N (B.tIn + σ * (t - B.tIn)) (Pres2.neg G)).om.g l q t x⟩⟩ :
              Pres2))
        else Pres2.zero,
        fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        by_cases h1 : i ≤ j
        · have e : pieceFam Pr p R Nprev (j + 1) i = pieceFam Pr p R Nprev j i := by
            simp [pieceFam, h1]
          rw [e, ite_eq_left h1]; exact hW i
        · rw [ite_eq_right h1]
          by_cases h2 : i = j + 1
          · rw [ite_eq_left h2]
            by_cases h3 : j = 0
            · have e : pieceFam Pr p R Nprev (j + 1) i = mainPiece Pr p R Nprev := by
                simp [pieceFam, h2, h3]
              rw [e, ite_eq_left h3, pieces_flat_at_tIn_auxST2]
              unfold mainPiece
              congr 1
              funext t
              unfold ramp
              rw [hvw, mul_pow]
              ring
            · have e : pieceFam Pr p R Nprev (j + 1) i =
                  Def46.nextPiece R p.N (pieceFam Pr p R Nprev j) j := by simp [pieceFam, h2, h3]
              rw [e, ite_eq_right h3]
              have hZeq : pieceFam Pr p R Nprev j = fun i ↦
                  Pres2.smulTime (fun t ↦ (t - B.tIn) ^ n) (W i) := funext hW
              unfold Def46.nextPiece
              rw [hZeq, pieces_flat_at_tIn_auxFt, ← hGdef, pieces_flat_at_tIn_auxNeg2]
              have hint : ∀ (l : ℕ) (q : Fin 2) (t : ℝ) (x : R2),
                  (∫ s in B.tIn..t,
                    (solOp R p.N s (Pres2.smulTime (fun t ↦ (t - B.tIn) ^ n) (Pres2.neg G))).th.g l
                    q t x) =
                    (t - B.tIn) ^ n * ((t - B.tIn) * ∫ σ in (0 : ℝ)..1, σ ^ n *
                      (solOp R p.N (B.tIn + σ * (t - B.tIn)) (Pres2.neg G)).th.g l q t x) ∧
                  (∫ s in B.tIn..t,
                    (solOp R p.N s (Pres2.smulTime (fun t ↦ (t - B.tIn) ^ n) (Pres2.neg G))).om.g l
                    q t x) =
                    (t - B.tIn) ^ n * ((t - B.tIn) * ∫ σ in (0 : ℝ)..1, σ ^ n *
                      (solOp R p.N (B.tIn + σ * (t - B.tIn)) (Pres2.neg G)).om.g l q t x) := by
                intro l q t x
                have e1 :
                    (fun s ↦
                      (solOp R p.N s (Pres2.smulTime (fun t ↦ (t - B.tIn) ^ n) (Pres2.neg G))).th.g
                      l q t x) =
                    fun s ↦ (s - B.tIn) ^ n * (solOp R p.N s (Pres2.neg G)).th.g l q t x := by
                  funext s; rw [pieces_flat_at_tIn_auxSol]; rfl
                have e2 :
                    (fun s ↦
                      (solOp R p.N s (Pres2.smulTime (fun t ↦ (t - B.tIn) ^ n) (Pres2.neg G))).om.g
                      l q t x) =
                    fun s ↦ (s - B.tIn) ^ n * (solOp R p.N s (Pres2.neg G)).om.g l q t x := by
                  funext s; rw [pieces_flat_at_tIn_auxSol]; rfl
                constructor
                · rw [e1, pieces_flat_at_tIn_auxSubst (fun s ↦
                      (solOp R p.N s (Pres2.neg G)).th.g l q t x), pow_succ]
                  ring
                · rw [e2, pieces_flat_at_tIn_auxSubst (fun s ↦
                      (solOp R p.N s (Pres2.neg G)).om.g l q t x), pow_succ]
                  ring
              unfold duhamel Pres2.smulTime Analysis.Pres.smulFun
              dsimp only
              congr 1
              · congr 1
                funext l q t x
                exact (hint l q t x).1
              · congr 1
                funext l q t x
                exact (hint l q t x).2
          · have e : pieceFam Pr p R Nprev (j + 1) i = Pres2.zero := by simp [pieceFam, h1, h2]
            rw [e, ite_eq_right h2, pieces_flat_at_tIn_auxZero2]
      · dsimp only
        by_cases h1 : i ≤ j
        · rw [ite_eq_left h1]; exact hJ i
        · rw [ite_eq_right h1]
          by_cases h2 : i = j + 1
          · rw [ite_eq_left h2]
            by_cases h3 : j = 0
            · rw [ite_eq_left h3]
              exact ⟨fun l sl ↦ piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
                  (piece_jointSmooth_auxJ_smul hψ (hSolJ.1 l sl)),
                fun l sl ↦ piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
                  (piece_jointSmooth_auxJ_smul hψ (hSolJ.2 l sl))⟩
            · rw [ite_eq_right h3]
              constructor
              · intro l sl
                have hI := pieces_flat_at_tIn_auxJint
                  (K := fun (pp : ℝ × ℝ) x ↦
                    (solOp R p.N pp.2 (Pres2.neg G)).th.g l sl pp.1 x) (hK l sl).1 n
                exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
                    (piece_jointSmooth_auxJ_smul hlin hI)
              · intro l sl
                have hI := pieces_flat_at_tIn_auxJint
                  (K := fun (pp : ℝ × ℝ) x ↦
                    (solOp R p.N pp.2 (Pres2.neg G)).om.g l sl pp.1 x) (hK l sl).2 n
                exact piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
                    (piece_jointSmooth_auxJ_smul hlin hI)
          · rw [ite_eq_right h2]
            exact ⟨fun _ _ ↦ piece_jointSmooth_auxJ_zero2 _, fun _ _ ↦
                piece_jointSmooth_auxJ_zero2 _⟩
      · intro s hs
        dsimp only
        by_cases h1 : i ≤ j
        · rw [ite_eq_left h1]; exact hS i s hs
        · rw [ite_eq_right h1]
          by_cases h2 : i = j + 1
          · rw [ite_eq_left h2]
            by_cases h3 : j = 0
            · rw [ite_eq_left h3]
              exact pres2_smulTime_eq_zero_off _ (hSolS s hs)
            · rw [ite_eq_right h3]
              have hz : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s,
                  (∫ σ in (0 : ℝ)..1, σ ^ n *
                    (solOp R p.N (B.tIn + σ * (s - B.tIn)) (Pres2.neg G)).th.g l sl s x) = 0 ∧
                  (∫ σ in (0 : ℝ)..1, σ ^ n *
                    (solOp R p.N (B.tIn + σ * (s - B.tIn)) (Pres2.neg G)).om.g l sl s x) = 0 := by
                intro l sl x hx
                have hs' : ∀ σ ∈ uIcc (0 : ℝ) 1, B.tIn + σ * (s - B.tIn) ∈ Icc B.tIn B.τ := by
                  intro σ hσ
                  rw [uIcc_of_le zero_le_one] at hσ
                  constructor <;> nlinarith [hσ.1, hσ.2, hs.1, hs.2]
                constructor
                · refine (intervalIntegral.integral_congr
                      (g := fun _ ↦ (0 : ℝ)) fun σ hσ ↦ ?_).trans
                      (by simp)
                  have h0 := (solOp_eq_zero_off_seedSupp Pr p R p.N _ s (hcyc _ (hs' σ hσ) s hs)
                    (hnS _ (hs' σ hσ)).1 (hnS _ (hs' σ hσ)).2).1 l sl x hx
                  simp only [h0, mul_zero]
                · refine (intervalIntegral.integral_congr
                      (g := fun _ ↦ (0 : ℝ)) fun σ hσ ↦ ?_).trans
                      (by simp)
                  have h0 := (solOp_eq_zero_off_seedSupp Pr p R p.N _ s (hcyc _ (hs' σ hσ) s hs)
                    (hnS _ (hs' σ hσ)).1 (hnS _ (hs' σ hσ)).2).2 l sl x hx
                  simp only [h0, mul_zero]
              exact ⟨fun l sl x hx ↦ by change (s - B.tIn) * _ = 0; rw [(hz l sl x hx).1, mul_zero],
                fun l sl x hx ↦ by change (s - B.tIn) * _ = 0; rw [(hz l sl x hx).2, mul_zero]⟩
          · rw [ite_eq_right h2]
            exact ⟨pres_zero_eq_zero_off s _, pres_zero_eq_zero_off s _⟩
      · dsimp only
        by_cases h1 : i ≤ j
        · rw [ite_eq_left h1]; exact hB i
        · rw [ite_eq_right h1]
          by_cases h2 : i = j + 1
          · rw [ite_eq_left h2]
            by_cases h3 : j = 0
            · rw [ite_eq_left h3]
              refine ⟨max (seedMode Pr p).th.L (seedMode Pr p).om.L, fun l hl q t x ↦ ?_⟩
              have hz := pieces_flat_at_tIn_auxSolZero R p.N B.tIn (seedMode Pr p) hl q t x
              exact ⟨by change _ * _ = (0 : ℝ); rw [hz.1, mul_zero],
                  by change _ * _ = (0 : ℝ); rw [hz.2, mul_zero]⟩
            · rw [ite_eq_right h3]
              refine ⟨max (Pres2.neg G).th.L (Pres2.neg G).om.L, fun l hl q t x ↦ ?_⟩
              have hz : ∀ s, (solOp R p.N s (Pres2.neg G)).th.g l q t x = 0 ∧
                  (solOp R p.N s (Pres2.neg G)).om.g l q t x = 0 :=
                fun s ↦ pieces_flat_at_tIn_auxSolZero R p.N s (Pres2.neg G) hl q t x
              constructor
              · change (t - B.tIn) * _ = 0
                simp only [(hz _).1, mul_zero, intervalIntegral.integral_zero]
              · change (t - B.tIn) * _ = 0
                simp only [(hz _).2, mul_zero, intervalIntegral.integral_zero]
          · rw [ite_eq_right h2]
            exact ⟨0, fun l _ q t x ↦ ⟨rfl, rfl⟩⟩
  choose W hW hJ hS hB using key
  have hbd : ∀ (j l : ℕ) (q : Fin 2), ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc B.tIn B.τ,
      (∀ w : List (Fin 2), w.length ≤ m →
        ∀ x, |iteratedPartialDeriv w ((W j j).th.g l q t) x| ≤ C) ∧
      (∀ w : List (Fin 2), w.length ≤ m →
        ∀ x, |iteratedPartialDeriv w ((W j j).om.g l q t) x| ≤ C) := by
    intro j l q
    have hWs := toBall (hS j j)
    obtain ⟨C1, hC1, h1⟩ := pieces_flat_at_tIn_auxUnif hwf.tIn_lt m ((hJ j j).1 l q)
      (fun t ht x hx ↦ hWs.1 t ht l q x hx)
    obtain ⟨C2, _, h2⟩ := pieces_flat_at_tIn_auxUnif hwf.tIn_lt m ((hJ j j).2 l q)
      (fun t ht x hx ↦ hWs.2 t ht l q x hx)
    exact ⟨max C1 C2, le_max_of_le_left hC1, fun t ht ↦
      ⟨fun w hw x ↦ (h1 t ht w hw x).trans (le_max_left _ _), fun w hw x ↦
        (h2 t ht w hw x).trans (le_max_right _ _)⟩⟩
  choose C hC0 hC using hbd
  choose L hL using fun j ↦ hB j j
  set Ctot : ℝ := ∑ j ∈ Finset.range (p.M + 1), ∑ l ∈ Finset.range (L j + 1), ∑ q : Fin 2, C j l q
  have hle : ∀ j ∈ Finset.range (p.M + 1), ∀ l ∈ Finset.range (L j + 1), ∀ q : Fin 2,
      C j l q ≤ Ctot := by
    intro j hj l hl q
    calc C j l q ≤ ∑ q' : Fin 2, C j l q' :=
          Finset.single_le_sum (f := fun q' ↦ C j l q') (fun q' _ ↦ hC0 j l q') (Finset.mem_univ q)
      _ ≤ ∑ l' ∈ Finset.range (L j + 1), ∑ q' : Fin 2, C j l' q' :=
          Finset.single_le_sum (f := fun l' ↦ ∑ q' : Fin 2, C j l' q')
            (fun l' _ ↦ Finset.sum_nonneg fun q' _ ↦ hC0 j l' q') hl
      _ ≤ Ctot := Finset.single_le_sum (f := fun j' ↦ ∑ l' ∈ Finset.range (L j' + 1),
          ∑ q' : Fin 2, C j' l' q')
            (fun j' _ ↦ Finset.sum_nonneg fun l' _ ↦ Finset.sum_nonneg fun q' _ ↦ hC0 j' l' q') hj
  refine ⟨Ctot, fun j hj l q t ht ↦ ?_⟩
  have hφ0 : 0 ≤ (t - B.tIn) ^ n := pow_nonneg (sub_nonneg.2 ht.1) _
  have hpiece : piece Pr p R Nprev j = Pres2.smulTime (fun t ↦ (t - B.tIn) ^ n) (W j j) := hW j j
  have eth : (piece Pr p R Nprev j).th.g l q t = fun x ↦
      (t - B.tIn) ^ n * (W j j).th.g l q t x := by rw [hpiece]; rfl
  have eom : (piece Pr p R Nprev j).om.g l q t = fun x ↦
      (t - B.tIn) ^ n * (W j j).om.g l q t x := by rw [hpiece]; rfl
  rw [eth, eom]
  by_cases hl : l ≤ L j
  · have hlm : l ∈ Finset.range (L j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hl)
    have hCle : |(t - B.tIn) ^ n| * C j l q ≤ Ctot * (t - B.tIn) ^ n := by
      rw [abs_of_nonneg hφ0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hle j hj l hlm q) hφ0
    exact ⟨(pieces_flat_at_tIn_auxScaleCnorm m _ (hC j l q t ht).1).trans
        (ENNReal.ofReal_le_ofReal hCle),
      (pieces_flat_at_tIn_auxScaleCnorm m _ (hC j l q t ht).2).trans
        (ENNReal.ofReal_le_ofReal hCle)⟩
  · have hz := fun x ↦ hL j l (by omega) q t x
    have e1 : (fun x ↦ (t - B.tIn) ^ n * (W j j).th.g l q t x) = fun _ ↦ (0 : ℝ) := by
      funext x; rw [(hz x).1, mul_zero]
    have e2 : (fun x ↦ (t - B.tIn) ^ n * (W j j).om.g l q t x) = fun _ ↦ (0 : ℝ) := by
      funext x; rw [(hz x).2, mul_zero]
    rw [e1, e2]
    exact ⟨cnorm_zero_fun_le m _, cnorm_zero_fun_le m _⟩

end Layer
end BoussinesqBlowup
