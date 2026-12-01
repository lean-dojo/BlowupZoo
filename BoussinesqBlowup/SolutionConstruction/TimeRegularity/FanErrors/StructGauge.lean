/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import PDE.Analysis.Normed.PiLp.CompareExp
import PDE.FDeriv.PartialDeriv.Energy

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows
import CAS.CEGA

/-!
# The structured rate gauge and the error rows of the fan

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `fan_err_rows_aux_add_pow`: `(a + b)^i ≤ 2^i (a^i + b^i)` for `a, b ≥ 0`.
* `fan_err_rows_aux_pow_le`: `u^i ≤ 1 + u^(M + 1)` for `i ≤ M + 1`.
* `fan_err_rows_aux_Aflat_ge`: Every flat value is at least `1`.
* `fan_err_exceptional_aux_normDeriv_clm`: The derivatives of a matrix valued function are bounded
  by those of its entries.
* `fan_err_exceptional_aux_normDeriv_vec`: The derivatives of a vector valued function are bounded
  by those of its coordinates.
* `fan_err_exceptional_aux_cdwa`: Smoothness on `[a, b]` gives smoothness within `[0, ∞)` at
  interior points.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg

/-- `(a + b)^i ≤ 2^i (a^i + b^i)` for `a, b ≥ 0`. -/
theorem fan_err_rows_aux_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ℕ) :
    (a + b) ^ i ≤ 2 ^ i * (a ^ i + b ^ i) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ i ≤ (2 * b) ^ i := by gcongr; linarith
      _ = 2 ^ i * b ^ i := by rw [mul_pow]
      _ ≤ 2 ^ i * (a ^ i + b ^ i) := by cas
  · calc (a + b) ^ i ≤ (2 * a) ^ i := by gcongr; linarith
      _ = 2 ^ i * a ^ i := by rw [mul_pow]
      _ ≤ 2 ^ i * (a ^ i + b ^ i) := by cas

/-- `u^i ≤ 1 + u^(M + 1)` for `i ≤ M + 1`. -/
theorem fan_err_rows_aux_pow_le (u : ℝ) (hu : 0 ≤ u) (i M : ℕ) (hi : i ≤ M + 1) :
    u ^ i ≤ 1 + u ^ (M + 1) := by
  rcases le_total u 1 with h | h
  · have : u ^ i ≤ 1 := pow_le_one₀ hu h
    linarith [pow_nonneg hu (M + 1)]
  · have : u ^ i ≤ u ^ (M + 1) := pow_le_pow_right₀ h hi
    linarith

/-- Every flat value is at least `1`. -/
theorem fan_err_rows_aux_Aflat_ge (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (m : ℕ) :
    1 ≤ T.Aflat m := by
  have hSR := hT.state (m + 1) (by omega)
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hA0 : T.Aflat 0 = T.base.A0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.base.A0_ge),
      div_mul_cancel₀ _ T.base.N0_pos.ne']
  have hAind : ∀ i, i ≤ m + 1 → (1e10 : ℝ) ^ i * T.base.A0 ≤ T.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.Aflat (i + 1) = T.rho (i + 1) * T.Aflat i := by
        unfold TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have h1 := hAind m (by omega)
  have h2 : (1 : ℝ) ≤ (1e10 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith [T.base.A0_ge]

/-- The norm of a matrix is at most the sum of its entries in absolute value. -/
private theorem fan_err_exceptional_aux_opnorm (M : R2 →L[ℝ] R2) :
    ‖M‖ ≤ ∑ p : Fin 2, ∑ q : Fin 2, |inner ℝ (e p) (M (e q))| := by
  simp only [inner_e_left]
  exact M.norm_le_sum_norm_apply_single.trans
    ((Finset.sum_le_sum fun q _ ↦ PiLp.norm_le_sum_norm (M (e q))).trans_eq Finset.sum_comm)

/-- The derivatives of a matrix valued function are bounded by those of its entries. -/
theorem fan_err_exceptional_aux_normDeriv_clm {G : ℝ → (R2 →L[ℝ] R2)} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hG : ContDiffWithinAt ℝ n G s x) :
    ‖iteratedDerivWithin n G s x‖ ≤
      ∑ p : Fin 2, ∑ q : Fin 2,
        |iteratedDerivWithin n (fun t ↦ inner ℝ (e p) (G t (e q))) s x| := by
  refine (fan_err_exceptional_aux_opnorm _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
  set L : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (innerSL ℝ (e p : R2)).comp ((ContinuousLinearMap.apply ℝ R2 (e q))) with hL
  have hfun : (fun t ↦ inner ℝ (e p) (G t (e q))) = fun t ↦ L (G t) := by rfl
  rw [hfun, Layer.timeRows_Xt_aux_clm L hG hs hx]
  simp [hL]

/-- The derivatives of a vector valued function are bounded by those of its coordinates. -/
theorem fan_err_exceptional_aux_normDeriv_vec {g : ℝ → R2} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hg : ContDiffWithinAt ℝ n g s x) :
    ‖iteratedDerivWithin n g s x‖ ≤ ∑ p : Fin 2,
      |iteratedDerivWithin n (fun t ↦ inner ℝ (e p) (g t)) s x| := by
  have h : ∀ p : Fin 2, iteratedDerivWithin n (fun t ↦ inner ℝ (e p) (g t)) s x =
      inner ℝ (e p) (iteratedDerivWithin n g s x) := by
    intro p
    have hfun : (fun t ↦ inner ℝ (e p) (g t)) = fun t ↦ (innerSL ℝ (e p : R2)) (g t) := by rfl
    rw [hfun, Layer.timeRows_Xt_aux_clm _ hg hs hx]; simp
  rw [Fin.sum_univ_two, h 0, h 1, inner_e_left, inner_e_left]
  exact norm_le_abs_add_abs _

/-- Smoothness on `[a, b]` gives smoothness within `[0, ∞)` at interior points. -/
theorem fan_err_exceptional_aux_cdwa {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b x : ℝ}
    {n : ℕ∞} (hf : ContDiffOn ℝ n f (Icc a b)) (hax : a < x) (hxb : x < b) :
    ContDiffWithinAt ℝ n f (Ici 0) x := by
  have h1 : ContDiffWithinAt ℝ n f (Icc a b) x := hf x ⟨hax.le, hxb.le⟩
  have hmem : Icc a b ∈ nhdsWithin x (Ici 0) := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hax hxb)
  exact h1.mono_of_mem_nhdsWithin hmem

end SolutionConstruction
end BoussinesqBlowup
