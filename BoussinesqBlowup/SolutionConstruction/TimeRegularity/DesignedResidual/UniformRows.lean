/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.StageStep.StepRecords.RunFacts.ParkingTime
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer
import CAS.CEGA
public import BoussinesqBlowup.TowerData.Ledger

/-!
# Uniform time rows and the tail threshold

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `designed_residual_rows_zero_aux_cnorm_add`: The `C^k` norm is subadditive on smooth functions.
* `designed_residual_rows_zero_aux_cnorm_zero`: The zero function has zero `C^k` norm.
* `designed_residual_rows_aux_ur_add`: Uniform time rows pass to sums.
* `designed_residual_rows_aux_ur_sum`: Uniform time rows pass to finite sums.
* `designed_residual_rows_aux_ur_const_mul`: Uniform time rows pass to constant multiples.
* `designed_residual_rows_aux_ur_pd`: Uniform time rows pass to spatial partials.
* `designed_residual_rows_aux_ur_mul`: Uniform time rows pass to products.
* `designed_residual_rows_aux_ur_advect`: Uniform time rows pass to transport terms.
* `designed_residual_rows_aux_ur_of_dtj`: Bounds on the derivatives within `[0, ∞)` give uniform
  time rows.
* `designed_residual_rows_aux_ur_pdt`: Uniform time rows of order `jm + 1` give rows of order `jm`
  for the time derivative.
* `designed_residual_rows_aux_ur_dtj`: Uniform time rows give smooth and bounded time derivatives
  within `[0, ∞)`.
* `designed_residual_rows_aux_ur_congr`: Uniform time rows pass along equalities of fields.
* `designed_residual_rows_aux_ur_le`: Uniform time rows of a higher order give rows of a lower
  order.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg PDE

/-- The `C^k` norm is subadditive on smooth functions. -/
theorem designed_residual_rows_zero_aux_cnorm_add (k : ℕ) (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    Analysis.cnorm k (fun x ↦ f x + g x) ≤ Analysis.cnorm k f + Analysis.cnorm k g :=
  Analysis.cnorm_add_le (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))

/-- The `C^k` norm scales with `|c|`. -/
private theorem designed_residual_rows_zero_aux_cnorm_smul (k : ℕ) (c : ℝ) (f : R2 → ℝ) :
    Analysis.cnorm k (fun x ↦ c * f x) ≤ ENNReal.ofReal |c| * Analysis.cnorm k f := by
  unfold Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  have e : iteratedPartialDeriv w (fun x ↦ c * f x) x = c * iteratedPartialDeriv w f x := by
    rw [Analysis.iterPartial_const_mul c f w]
  rw [e, nnnorm_mul, ENNReal.coe_mul]
  have hc : ((‖c‖₊ : NNReal) : ENNReal) = ENNReal.ofReal |c| := by
    rw [← Real.norm_eq_abs, ofReal_norm]; rfl
  rw [hc]
  exact mul_le_mul' le_rfl (le_iSup₂_of_le (f := fun w (_ : w.length ≤ k) ↦
    ⨆ y : R2, ((‖iteratedPartialDeriv w f y‖₊ : NNReal) : ENNReal)) w hw
    (le_iSup (fun y : R2 ↦ ((‖iteratedPartialDeriv w f y‖₊ : NNReal) : ENNReal)) x))

/-- The zero function has zero `C^k` norm. -/
theorem designed_residual_rows_zero_aux_cnorm_zero (k : ℕ) :
    Analysis.cnorm k (fun _ : R2 ↦ (0 : ℝ)) ≤
    ENNReal.ofReal 0 :=
  Analysis.cnorm_le_of_forall_le (fun w _ x ↦ by rw [Analysis.iterPartial_zero w]; simp)

/-- Uniform time rows for the zero field. -/
private theorem designed_residual_rows_aux_ur_zero (Tst : ℝ) (jm : ℕ) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun _ _ ↦ (0 : ℝ)) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun _ ↦ iteratedDerivWithin i (fun _ ↦ (0 : ℝ)) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun τ₁ _ _ ↦ ⟨?_, fun i _ k τ _ ↦ ?_⟩⟩
  · exact contDiffOn_const
  · have e : (fun _ : R2 ↦ iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 τ₁) τ) =
        fun _ ↦ 0 := by
      norm_num
    rw [e]; exact designed_residual_rows_zero_aux_cnorm_zero k

/-- Uniform time rows pass to sums. -/
theorem designed_residual_rows_aux_ur_add (Tst : ℝ) (jm : ℕ) (F G : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))
    (hG : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ F τ x + G τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x + G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  obtain ⟨B, hB0, hB⟩ := hG
  refine ⟨fun i k ↦ A i k + B i k, fun i k ↦ add_nonneg (hA0 i k) (hB0 i k), fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  obtain ⟨hGs, hGr⟩ := hB τ₁ h0 h1
  have hU : UniqueDiffOn ℝ (Icc 0 τ₁) := uniqueDiffOn_Icc h0
  refine ⟨hFs.add hGs, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x + G s x) (Icc 0 τ₁) τ) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ +
        iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ := by
    funext x
    exact iteratedDerivWithin_fun_add hτ hU
        (((timeRows_mul_fun_aux_tslice h0 F hFs x) τ hτ).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice h0 G hGs x) τ hτ).of_le (by exact_mod_cast le_top))
  rw [e, ENNReal.ofReal_add (hA0 i k) (hB0 i k)]
  exact (designed_residual_rows_zero_aux_cnorm_add k _ _
      (timeRows_mul_fun_aux_xsmooth h0 F hFs i τ hτ)
    (timeRows_mul_fun_aux_xsmooth h0 G hGs i τ hτ)).trans (add_le_add (hFr i hi k τ hτ)
      (hGr i hi k τ hτ))

/-- Uniform time rows pass to finite sums. -/
theorem designed_residual_rows_aux_ur_sum (Tst : ℝ) (jm : ℕ) (S : Finset ℕ) (F : ℕ → ℝ → R2 → ℝ)
    (hF : ∀ m ∈ S, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (F m) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F m s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ ∑ m ∈ S, F m τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ ∑ m ∈ S, F m s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact designed_residual_rows_aux_ur_zero Tst jm
  | insert a s ha ih =>
    have e : (fun τ x ↦ ∑ m ∈ insert a s, F m τ x) = fun τ x ↦ F a τ x + ∑ m ∈ s, F m τ x := by
      grind
    have e2 : ∀ x τ₁ τ i, iteratedDerivWithin i (fun s' ↦ ∑ m ∈ insert a s, F m s' x) (Icc 0 τ₁) τ =
        iteratedDerivWithin i (fun s' ↦ F a s' x + ∑ m ∈ s, F m s' x) (Icc 0 τ₁) τ := by grind
    simp only [e, e2]
    exact designed_residual_rows_aux_ur_add Tst jm (F a) (fun τ x ↦ ∑ m ∈ s, F m τ x)
      (hF a (Finset.mem_insert_self a s)) (ih (fun m hm ↦ hF m (Finset.mem_insert_of_mem hm)))

/-- Uniform time rows pass to constant multiples. -/
theorem designed_residual_rows_aux_ur_const_mul (Tst : ℝ) (jm : ℕ) (c : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ c * F τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ c * F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  refine ⟨fun i k ↦ |c| * A i k, fun i k ↦ mul_nonneg (abs_nonneg c) (hA0 i k), fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  refine ⟨contDiffOn_const.mul hFs, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ c * F s x) (Icc 0 τ₁) τ) =
      fun x ↦ c * iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ := by norm_num
  rw [e, ENNReal.ofReal_mul (abs_nonneg c)]
  exact (designed_residual_rows_zero_aux_cnorm_smul k c _).trans
      (mul_le_mul_right (hFr i hi k τ hτ) _)

/-- Uniform time rows pass to spatial partials. -/
theorem designed_residual_rows_aux_ur_pd (Tst : ℝ) (jm : ℕ) (c : Fin 2) (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ pd c (F τ) x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (F s) x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  refine ⟨fun i k ↦ A i (k + 1), fun i k ↦ hA0 i (k + 1), fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  refine ⟨contDiffOn_pd F τ₁ hFs c, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (F s) x) (Icc 0 τ₁) τ) =
      pd c (fun y ↦ iteratedDerivWithin i (fun s ↦ F s y) (Icc 0 τ₁) τ) := by
    funext x
    exact Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm 0 τ₁ h0
        (fun z ↦ F z.1 z.2) hFs c i τ hτ x
  rw [e]
  exact (cm24_cnorm_pd_le k _ c).trans (hFr i hi (k + 1) τ hτ)

/-- Uniform time rows pass to products. -/
theorem designed_residual_rows_aux_ur_mul (Tst : ℝ) (jm : ℕ) (F G : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))
    (hG : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ F τ x * G τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x * G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  obtain ⟨B, hB0, hB⟩ := hG
  refine ⟨fun i' k ↦ ∑ i ∈ Finset.range (i' + 1), (i'.choose i : ℝ) * 2 ^ k * A i k * B (i' - i) k,
    fun i' k ↦ Finset.sum_nonneg fun i _ ↦ by have := hA0 i k; have := hB0 (i' - i) k; positivity,
      fun τ₁ h0 h1 ↦ ?_⟩
  obtain ⟨hFs, hFr⟩ := hA τ₁ h0 h1
  obtain ⟨hGs, hGr⟩ := hB τ₁ h0 h1
  obtain ⟨hs, hr⟩ := timeRows_mul_fun h0 F G hFs hGs jm (fun i k _ ↦ A i k) (fun i k _ ↦ B i k)
    (fun i k _ ↦ hA0 i k) (fun i k _ ↦ hB0 i k) (fun i hi k t ht ↦ hFr i hi k t ht)
      (fun i hi k t ht ↦ hGr i hi k t ht)
  exact ⟨hs, fun i hi k τ hτ ↦ by simpa only [rowConv] using hr i hi k τ hτ⟩

/-- Uniform time rows pass to transport terms. -/
theorem designed_residual_rows_aux_ur_advect (Tst : ℝ) (jm : ℕ) (V : ℝ → R2 → R2) (G : ℝ → R2 → ℝ)
    (hV : ∀ c : Fin 2, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ V τ x c) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ V s x c) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))
    (hG : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ advect (V τ) (G τ) x) ∧ ∀ i ≤ jm, ∀ (k : ℕ),
        ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin i (fun s ↦ advect (V s) (G s) x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  have h := designed_residual_rows_aux_ur_add Tst jm _ _
    (designed_residual_rows_aux_ur_mul Tst jm _ _ (hV 0)
      (designed_residual_rows_aux_ur_pd Tst jm 0 G hG))
    (designed_residual_rows_aux_ur_mul Tst jm _ _ (hV 1)
      (designed_residual_rows_aux_ur_pd Tst jm 1 G hG))
  simpa only [advect] using h

/-- Bounds on the derivatives within `[0, ∞)` give uniform time rows. -/
theorem designed_residual_rows_aux_ur_of_dtj (Tst : ℝ) (jm : ℕ) (F : ℝ → R2 → ℝ)
    (hs : ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst → Layer.EnvSmooth (Icc 0 τ₁) F)
    (hr : ∃ C : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ C i k) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ t ∈ Ico 0 Tst,
      Analysis.cnorm k (Designed.dtj i F t) ≤ ENNReal.ofReal (C i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨C, hC0, hC⟩ := hr
  refine ⟨C, hC0, fun τ₁ h0 h1 ↦ ⟨hs τ₁ h0 h1, fun i hi k τ hτ ↦ ?_⟩⟩
  have h2 : τ₁ < (τ₁ + Tst) / 2 := by linarith
  have hF2 := hs ((τ₁ + Tst) / 2) (by linarith) (by linarith)
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) = Designed.dtj i F τ := by
    funext x
    exact Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt (fun s ↦ F s x) τ₁ _ h0 h2
        (timeRows_mul_fun_aux_tslice (by linarith) F hF2 x) i τ hτ
  rw [e]
  exact hC i hi k τ ⟨hτ.1, lt_of_le_of_lt hτ.2 h1⟩

/-- Uniform time rows of order `jm + 1` give rows of order `jm` for the time derivative. -/
theorem designed_residual_rows_aux_ur_pdt (Tst : ℝ) (jm : ℕ) (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm + 1, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦ pdt F τ x) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ pdt F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  refine ⟨fun i k ↦ A (i + 1) k, fun i k ↦ hA0 (i + 1) k, fun τ₁ h0 h1 ↦ ?_⟩
  have h2 : τ₁ < (τ₁ + Tst) / 2 := by linarith
  obtain ⟨hF2, -⟩ := hA ((τ₁ + Tst) / 2) (by linarith) (by linarith)
  obtain ⟨_, hr1⟩ := hA τ₁ h0 h1
  refine ⟨contDiffOn_pdt F _ τ₁ h2 hF2, fun i hi k τ hτ ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ pdt F s x) (Icc 0 τ₁) τ) =
      fun x ↦ iteratedDerivWithin (i + 1) (fun s ↦ F s x) (Icc 0 τ₁) τ := by
    funext x
    have hg := timeRows_mul_fun_aux_tslice (by linarith) F hF2 x
    have heq : EqOn (fun s ↦ pdt F s x) (derivWithin (fun s ↦ F s x) (Icc 0 τ₁)) (Icc 0 τ₁) := by
      intro s hs
      change derivWithin (fun s' ↦ F s' x) (Ici 0) s = _
      rw [← iteratedDerivWithin_one,
          ← Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt (fun s' ↦ F s' x) τ₁ _ h0
          h2 hg 1 s hs, iteratedDerivWithin_one]
    rw [iteratedDerivWithin_congr heq hτ, ← iteratedDerivWithin_succ']
  rw [e]
  exact hr1 (i + 1) (by omega) k τ hτ

/-- Uniform time rows give smooth and bounded time derivatives within `[0, ∞)`. -/
theorem designed_residual_rows_aux_ur_dtj (Tst : ℝ) (jm : ℕ) (F : ℝ → R2 → ℝ) (A : ℕ → ℕ → ℝ)
    (hA : ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∀ t ∈ Ico 0 Tst, ∀ i ≤ jm, ContDiff ℝ ∞ (Designed.dtj i F t) ∧
    ∀ k : ℕ, Analysis.cnorm k (Designed.dtj i F t) ≤ ENNReal.ofReal (A i k) := by
  intro t ht i hi
  have h2 : t < (t + Tst) / 2 := by linarith [ht.2]
  obtain ⟨hs, hr⟩ := hA ((t + Tst) / 2) (by linarith [ht.1, ht.2]) (by linarith [ht.2])
  have e : Designed.dtj i F t = fun x ↦
      iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 ((t + Tst) / 2)) t :=
    funext fun x ↦ (Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s ↦ F s x) _ t h2 i).symm
  rw [e]
  exact ⟨timeRows_mul_fun_aux_xsmooth (by linarith [ht.1, ht.2]) F hs i t ⟨ht.1, h2.le⟩, fun k ↦
      hr i hi k t ⟨ht.1, h2.le⟩⟩

/-- Uniform time rows pass along equalities of fields. -/
theorem designed_residual_rows_aux_ur_congr (Tst : ℝ) (jm : ℕ) (F G : ℝ → R2 → ℝ) (h : F = G)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) G ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ G s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  subst h; exact hF

/-- Uniform time rows of a higher order give rows of a lower order. -/
theorem designed_residual_rows_aux_ur_le (Tst : ℝ) (jm jm' : ℕ) (hle : jm ≤ jm') (F : ℝ → R2 → ℝ)
    (hF : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm', ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k)) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) F ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  obtain ⟨A, hA0, hA⟩ := hF
  exact ⟨A, hA0, fun τ₁ h0 h1 ↦
      ⟨(hA τ₁ h0 h1).1, fun i hi k τ hτ ↦ (hA τ₁ h0 h1).2 i (hi.trans hle) k τ hτ⟩⟩

end SolutionConstruction
end BoussinesqBlowup
