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
import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.Layer.TimeRates.Weights
import CAS.CEGA

/-!
# Time row O5

The time version of row O5 of the source table (`trow_O5`): the time derivatives of the stretching
source of a piece satisfy the vorticity time row with exponent `-2β`. The stretching coefficient
`-(T1 T2) - μ (T3 - 1)` has time rows on the ball (`trow_O5_aux_cellT`). We also prove the core
bound of row O12 through the two-family convolutions `phaseConv2` (`trow_O12_aux_core`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Time rows of the stretching coefficient `-(T1 T2) - μ (T3 - 1)` on the ball of radius `ℓ'`:
`2 ^ (n + m + 4) (A1 A2 + P (A3 + 1)) L ^ a' ℓ' λ ^ i`. -/
private theorem trow_O5_aux_cellT {a b : ℝ} (hab : a < b) (T1 T2 T3 : ℝ → R2 → ℝ) (μf : ℝ → ℝ)
    (h1 : Layer.EnvSmooth (Icc a b) T1) (h2 : Layer.EnvSmooth (Icc a b) T2)
    (h3 : Layer.EnvSmooth (Icc a b) T3)
    (hμ : ContDiffOn ℝ ∞ μf (Icc a b)) (n m : ℕ) (A1 A2 A3 P L : ℝ) (hA1 : 0 ≤ A1)
    (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hP : 0 ≤ P) (hL : 1 ≤ L)
    (hr1 : ∀ a' ≤ n, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m + 1 →
      ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin a' (fun s ↦ T1 s x) (Icc a b) t) y| ≤
          A1 * L ^ a')
    (hr2 : ∀ a' ≤ n, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m + 1 →
          ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin a' (fun s ↦ T2 s x) (Icc a b) t) y| ≤
          A2 * L ^ a')
    (hr3 : ∀ a' ≤ n, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m + 1 →
          ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin a' (fun s ↦ T3 s x) (Icc a b) t) y| ≤
          A3 * L ^ a')
    (hμr : ∀ a' ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin a' μf (Icc a b) t| ≤ P * L ^ a')
    (h10 : ∀ t ∈ Icc a b, T1 t 0 = 0) (h30 : ∀ t ∈ Icc a b, T3 t 0 = 1) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ -(T1 s x * T2 s x) - μf s * (T3 s x - 1)) ∧
    ∀ a' ≤ n, ∀ t ∈ Icc a b, ∀ (ℓ' lam : ℝ), 0 < ℓ' → ℓ' ≤ 1 → 1 ≤ lam → 1 ≤ lam * ℓ' →
      ∀ i ≤ m, Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i
          (fun x ↦ iteratedDerivWithin a' (fun s ↦
            -(T1 s x * T2 s x) - μf s * (T3 s x - 1)) (Icc a b) t) ≤
        ENNReal.ofReal (2 ^ (n + m + 4) * (A1 * A2 + P * (A3 + 1)) * L ^ a' * ℓ' * lam ^ i) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hS : IsOpen (Metric.ball (0 : R2) 1) := Metric.isOpen_ball
  have hμE : Layer.EnvSmooth (Icc a b) (fun s (_ : R2) ↦ μf s) :=
    hμ.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1
  have h31 : Layer.EnvSmooth (Icc a b) (fun s x ↦ T3 s x - 1) := h3.sub contDiffOn_const
  have hP1 : Layer.EnvSmooth (Icc a b) (fun s x ↦ T1 s x * T2 s x) := h1.mul h2
  have hP2 : Layer.EnvSmooth (Icc a b) (fun s x ↦ μf s * (T3 s x - 1)) := hμE.mul h31
  have hbs : Layer.EnvSmooth (Icc a b) (fun s x ↦ -(T1 s x * T2 s x) - μf s * (T3 s x - 1)) :=
    hP1.neg.sub hP2
  refine ⟨hbs, ?_⟩
  intro a' ha' t ht ℓ' lam hℓ hℓ1 hlam hlamℓ
  have hrμ : ∀ n' ≤ a', ∀ w : List (Fin 2), w.length ≤ m + 1 → ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦ (fun s (_ : R2) ↦ μf s) s x) (Icc a b) t) y| ≤
        (P * L ^ n') * (1 : ℝ) ^ w.length := by
    intro n' hn' w hw y _
    rw [one_pow, mul_one]
    have hconst : (fun x : R2 ↦
        iteratedDerivWithin n' (fun s ↦ (fun s (_ : R2) ↦ μf s) s x) (Icc a b) t) =
        fun _ ↦ iteratedDerivWithin n' μf (Icc a b) t := rfl
    rw [hconst]
    rcases w with _ | ⟨j, w⟩
    · exact hμr n' (hn'.trans ha') t ht
    · rw [BoussinesqBlowup.Evolution.cnormOn_const_le_aux _ j w]; simp only [abs_zero]; positivity
  have hr31 : ∀ n' ≤ a', ∀ w : List (Fin 2), w.length ≤ m + 1 → ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ T3 s x - 1) (Icc a b) t) y| ≤
        ((A3 + 1) * L ^ n') * (1 : ℝ) ^ w.length := by
    intro n' hn' w hw y hy
    rw [one_pow, mul_one]
    have hfun : (fun x ↦ iteratedDerivWithin n' (fun s ↦ T3 s x - 1) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n' (fun s ↦ T3 s x) (Icc a b) t -
          iteratedDerivWithin n' (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) t := by
      funext x
      have hf : ContDiffWithinAt ℝ (n' : ℕ) (fun s ↦ T3 s x) (Icc a b) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab T3 h3 x) t ht).of_le (by exact_mod_cast le_top)
      have hg : ContDiffWithinAt ℝ (n' : ℕ) (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) t :=
        contDiffWithinAt_const
      exact iteratedDerivWithin_sub ht hU hf hg
    rw [hfun]
    have hc : (fun x : R2 ↦ iteratedDerivWithin n' (fun s ↦ T3 s x) (Icc a b) t -
        iteratedDerivWithin n' (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n' (fun s ↦ T3 s x) (Icc a b) t -
          (fun _ : R2 ↦ (if n' = 0 then (1 : ℝ) else 0)) x := by
      funext x; rw [iteratedDerivWithin_const]
    rw [hc]
    have hsm3 : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin n' (fun s ↦ T3 s x) (Icc a b) t) :=
      Layer.timeRows_mul_fun_aux_xsmooth hab T3 h3 n' t ht
    rw [BoussinesqBlowup.Evolution.cnormOn_sub_le_aux_eq isOpen_univ hsm3.contDiffOn
        contDiffOn_const w (mem_univ y)]
    refine (abs_sub _ _).trans ?_
    have hA := hr3 n' (hn'.trans ha') t ht w hw y hy
    have hB : |iteratedPartialDeriv w (fun _ : R2 ↦ (if n' = 0 then (1 : ℝ) else 0)) y| ≤
        1 * L ^ n' := by
      have h1 : (1 : ℝ) ≤ 1 * L ^ n' := by rw [one_mul]; exact one_le_pow₀ hL
      rcases w with _ | ⟨j, w⟩
      · simp only [iteratedPartialDeriv_word]; split_ifs <;> simp <;> linarith
      · rw [BoussinesqBlowup.Evolution.cnormOn_const_le_aux _ j w]; simp only [abs_zero]; positivity
    calc _ ≤ A3 * L ^ n' + 1 * L ^ n' := add_le_add hA hB
      _ = (A3 + 1) * L ^ n' := by ring
  have hr1' : ∀ n' ≤ a', ∀ w : List (Fin 2), w.length ≤ m + 1 → ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ T1 s x) (Icc a b) t) y| ≤
          (A1 * L ^ n') * (1 : ℝ) ^ w.length :=
    fun n' hn' w hw y hy ↦ by rw [one_pow, mul_one]; exact hr1 n' (hn'.trans ha') t ht w hw y hy
  have hr2' : ∀ n' ≤ a', ∀ w : List (Fin 2), w.length ≤ m + 1 → ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ T2 s x) (Icc a b) t) y| ≤
          (A2 * L ^ n') * (1 : ℝ) ^ w.length :=
    fun n' hn' w hw y hy ↦ by rw [one_pow, mul_one]; exact hr2 n' (hn'.trans ha') t ht w hw y hy
  have hL1 := Layer.timeRows_quad_pres_aux_leib2 hab hS T1 T2 h1 h2 a' (m + 1) (fun i ↦ A1 * L ^ i)
      (fun i ↦ A2 * L ^ i) 1
    t ht hr1' hr2'
  have hL2 := Layer.timeRows_quad_pres_aux_leib2 hab hS (fun s (_ : R2) ↦ μf s)
      (fun s x ↦ T3 s x - 1)
      hμE h31 a' (m + 1)
    (fun i ↦ P * L ^ i) (fun i ↦ (A3 + 1) * L ^ i) 1
    t ht hrμ hr31
  have hsum : ∀ (X Y : ℝ), ∑ i ∈ Finset.range (a' + 1),
      (a'.choose i : ℝ) * (X * L ^ i) * (Y * L ^ (a' - i)) =
      2 ^ a' * (X * Y) * L ^ a' := by
    intro X Y
    have h2 : (∑ i ∈ Finset.range (a' + 1), (a'.choose i : ℝ)) = 2 ^ a' := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose a'); push_cast at h; exact h
    calc ∑ i ∈ Finset.range (a' + 1), (a'.choose i : ℝ) * (X * L ^ i) * (Y * L ^ (a' - i))
        = ∑ i ∈ Finset.range (a' + 1), (a'.choose i : ℝ) * ((X * Y) * L ^ a') := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i ≤ a' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have : L ^ i * L ^ (a' - i) = L ^ a' := by rw [← pow_add]; congr 1; omega
          calc (a'.choose i : ℝ) * (X * L ^ i) * (Y * L ^ (a' - i)) =
                (a'.choose i : ℝ) * ((X * Y) * (L ^ i * L ^ (a' - i))) := by ring
            _ = _ := by rw [this]
      _ = 2 ^ a' * (X * Y) * L ^ a' := by rw [← Finset.sum_mul, h2]; ring
  set Kb : ℝ := 2 ^ (m + 1) * 2 ^ a' * (A1 * A2 + P * (A3 + 1)) * L ^ a' with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set bt : R2 → ℝ := fun x ↦
      iteratedDerivWithin a' (fun s ↦ -(T1 s x * T2 s x) - μf s * (T3 s x - 1)) (Icc a b) t with hbt
  have hbt_eq : bt = fun x ↦ -(iteratedDerivWithin a' (fun s ↦ T1 s x * T2 s x) (Icc a b) t) -
      iteratedDerivWithin a' (fun s ↦ μf s * (T3 s x - 1)) (Icc a b) t := by
    funext x
    have hf : ContDiffWithinAt ℝ (a' : ℕ) (fun s ↦ T1 s x * T2 s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hP1 x) t ht).of_le (by exact_mod_cast le_top)
    have hg : ContDiffWithinAt ℝ (a' : ℕ) (fun s ↦ μf s * (T3 s x - 1)) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hP2 x) t ht).of_le (by exact_mod_cast le_top)
    rw [hbt]
    change iteratedDerivWithin a' (fun s ↦ -(T1 s x * T2 s x) - μf s * (T3 s x - 1)) (Icc a b) t = _
    rw [show (fun s ↦ -(T1 s x * T2 s x) - μf s * (T3 s x - 1)) = (fun s ↦ -(T1 s x * T2 s x)) -
        fun s ↦ μf s * (T3 s x - 1)
      from rfl, iteratedDerivWithin_sub ht hU hf.neg hg, iteratedDerivWithin_fun_neg]
  have hsmA : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin a' (fun s ↦ T1 s x * T2 s x) (Icc a b) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab _ hP1 a' t ht
  have hsmB : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin a' (fun s ↦ μf s * (T3 s x - 1)) (Icc a b) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab _ hP2 a' t ht
  have hbts : ContDiff ℝ ∞ bt := by rw [hbt_eq]; exact hsmA.neg.sub hsmB
  have hrows : ∀ w : List (Fin 2), w.length ≤ m + 1 → ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv w bt y| ≤ Kb := by
    intro w hw y hy
    rw [hbt_eq, BoussinesqBlowup.Evolution.cnormOn_sub_le_aux_eq isOpen_univ hsmA.neg.contDiffOn
        hsmB.contDiffOn w (mem_univ y)]
    refine (abs_sub _ _).trans ?_
    have hA := hL1 w hw y hy
    have hB := hL2 w hw y hy
    rw [one_pow, mul_one] at hA hB
    have hnegf : (fun x ↦ -iteratedDerivWithin a' (fun s ↦ T1 s x * T2 s x) (Icc a b) t) =
        fun x ↦ (-1 : ℝ) * iteratedDerivWithin a' (fun s ↦ T1 s x * T2 s x) (Icc a b) t := by
          funext x; ring
    rw [hnegf, Analysis.iterPartial_const_mul, abs_mul, abs_neg, abs_one, one_mul]
    have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hw
    have hs1 := hsum A1 A2
    have hs2 := hsum P (A3 + 1)
    have e1 : ∑ i ∈ Finset.range (a' + 1), (a'.choose i : ℝ) * (A1 * L ^ i) * (A2 * L ^ (a' - i)) =
        2 ^ a' * (A1 * A2) * L ^ a' := hs1
    have e2 : ∑ i ∈ Finset.range (a' + 1),
        (a'.choose i : ℝ) * (P * L ^ i) * ((A3 + 1) * L ^ (a' - i)) =
        2 ^ a' * (P * (A3 + 1)) * L ^ a' := hs2
    rw [e1] at hA; rw [e2] at hB
    calc _ ≤ 2 ^ w.length * (2 ^ a' * (A1 * A2) * L ^ a') +
          2 ^ w.length * (2 ^ a' * (P * (A3 + 1)) * L ^ a') := add_le_add hA hB
      _ ≤ 2 ^ (m + 1) * (2 ^ a' * (A1 * A2) * L ^ a') +
          2 ^ (m + 1) * (2 ^ a' * (P * (A3 + 1)) * L ^ a') := by gcongr
      _ = Kb := by rw [hKb]; ring
  have hb0 : bt 0 = 0 := by
    have hz : ∀ s ∈ Icc a b, -(T1 s 0 * T2 s 0) - μf s * (T3 s 0 - 1) = 0 := by grind
    change iteratedDerivWithin a' (fun s ↦ -(T1 s 0 * T2 s 0) - μf s * (T3 s 0 - 1)) (Icc a b) t = 0
    rw [iteratedDerivWithin_congr (f := fun s ↦ -(T1 s 0 * T2 s 0) - μf s * (T3 s 0 - 1))
        (g := fun _ ↦ (0 : ℝ)) hz ht,
      iteratedDerivWithin_const]
    split_ifs <;> rfl
  have hgrad : ∀ x ∈ Metric.ball (0 : R2) 1, ‖fderiv ℝ bt x‖ ≤ 2 * Kb := by
    intro x hx
    have hi : ∀ i : Fin 2, |fderiv ℝ bt x (e i)| ≤ Kb := by
      intro i
      have := hrows [i] (by simp) x hx
      simpa [iteratedPartialDeriv_word, PDE.partialDeriv, e] using this
    have hn : ‖fderiv ℝ bt x‖ ≤ |fderiv ℝ bt x (e 0)| + |fderiv ℝ bt x (e 1)| :=
      (fderiv ℝ bt x).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)
    linarith [hi 0, hi 1]
  have hlin : ∀ y ∈ Metric.ball (0 : R2) ℓ', |bt y| ≤ (2 * Kb) * ‖y‖ := by
    intro y hy
    have hy1 : y ∈ Metric.ball (0 : R2) 1 := Metric.ball_subset_ball hℓ1 hy
    have h := (convex_ball (0 : R2) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hbts.differentiable (by simp)).differentiableAt) hgrad
        (Metric.mem_ball_self one_pos) hy1
    rw [hb0] at h
    simpa [Real.norm_eq_abs] using h
  have hball : ∀ i, 1 ≤ i → i ≤ m → Analysis.cnormOn (Metric.ball (0 : R2) ℓ') i bt ≤
      ENNReal.ofReal (2 * Kb) := by
    intro i _ hi
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    have := hrows w (by omega) x (Metric.ball_subset_ball hℓ1 hx)
    linarith [abs_nonneg (iteratedPartialDeriv w bt x)]
  have hgr := Layer.cnormOn_graded_of_nodeVanishing (imax := m) hℓ hlam hlamℓ
      (by positivity : (0 : ℝ) ≤ 2 * Kb)
    hlin hball
  intro i hi
  refine (hgr i hi).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (2 : ℝ) * (2 ^ (m + 1) * 2 ^ a') ≤ 2 ^ (n + m + 4) := by
    have : (2 : ℝ) * (2 ^ (m + 1) * 2 ^ a') = 2 ^ (m + a' + 2) := by ring
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrest : 0 ≤ (A1 * A2 + P * (A3 + 1)) * L ^ a' * (ℓ' * lam ^ i) := by positivity
  calc 2 * Kb * ℓ' * lam ^ i =
        (2 * (2 ^ (m + 1) * 2 ^ a')) * ((A1 * A2 + P * (A3 + 1)) * L ^ a' * (ℓ' * lam ^ i)) := by
        linarith
    _ ≤ 2 ^ (n + m + 4) * ((A1 * A2 + P * (A3 + 1)) * L ^ a' * (ℓ' * lam ^ i)) :=
      mul_le_mul_of_nonneg_right hpow hrest
    _ = 2 ^ (n + m + 4) * (A1 * A2 + P * (A3 + 1)) * L ^ a' * ℓ' * lam ^ i := by ring

/-- Bookkeeping arithmetic of row O5 into the vorticity time row right side. -/
private theorem trow_O5_aux_book (k n M₀ : ℕ) (C₀ Cg C K₁ CT Cw KP Lg γ σ ν l env lamkn Nq Lp : ℝ)
    (hK₁ : K₁ = 2 ^ (2 * n + 2 * k + 5) * (CT * Cw + Cw + 1))
    (hC1 : K₁ * |C₀| ≤ C) (hC2 : C₀ + Cg * ((M₀ : ℝ) + 2) ≤ C) (hC0 : 0 ≤ C)
    (hCT0 : 0 ≤ CT) (hCw0 : 0 ≤ Cw) (hKP1 : 1 ≤ KP) (hKPg : KP ≤ Lg ^ Cg) (hlog : 1 ≤ Lg)
    (hγ0 : 0 ≤ γ) (hγg : γ ≤ Lg ^ Cg)
    (hσ1 : 1 ≤ σ * Lg ^ (Cg / 2)) (hσ0 : 0 ≤ σ) (hν0 : 0 ≤ ν) (hl0 : 0 ≤ l) (henvt : 0 ≤ env)
    (hlamkn : 0 ≤ lamkn) (hNq : 0 ≤ Nq) (hLp : 0 ≤ Lp) :
    2 ^ k * 2 ^ n * (ν * l * (|C₀| * Lg ^ C₀ * env) *
      (2 ^ (n + k + 4) * (CT * KP ^ (M₀ + 1) * Cw + KP * (Cw + 1))) * (γ * Nq) *
        Lp * lamkn) ≤
      ν * l * ((C + |Cg|) * Lg ^ (C + |Cg|) * σ * Lp * env * lamkn * Nq) := by
  have hLgpos : 0 < Lg := by linarith
  have hKP0 : 0 ≤ KP := by linarith
  set Kc : ℝ := 2 ^ (n + k + 4) * (CT * KP ^ (M₀ + 1) * Cw + KP * (Cw + 1)) with hKc
  have hKc' : Kc ≤ 2 ^ (n + k + 4) * (CT * Cw + Cw + 1) * Lg ^ (Cg * ((M₀ : ℝ) + 1)) := by
    have hPM : KP ^ (M₀ + 1) ≤ Lg ^ (Cg * ((M₀ : ℝ) + 1)) := by
      calc KP ^ (M₀ + 1) ≤ (Lg ^ Cg) ^ (M₀ + 1) := pow_le_pow_left₀ hKP0 hKPg _
        _ = Lg ^ (Cg * ((M₀ : ℝ) + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLgpos.le]; push_cast; ring_nf
    have hP1' : KP ≤ KP ^ (M₀ + 1) := le_self_pow₀ hKP1 (by omega)
    rw [hKc]
    have h1 : CT * KP ^ (M₀ + 1) * Cw + KP * (Cw + 1) ≤ (CT * Cw + Cw + 1) * KP ^ (M₀ + 1) := by
      nlinarith [mul_nonneg hCT0 hCw0, hCw0, pow_nonneg hKP0 (M₀ + 1)]
    calc 2 ^ (n + k + 4) * (CT * KP ^ (M₀ + 1) * Cw + KP * (Cw + 1))
        ≤ 2 ^ (n + k + 4) * ((CT * Cw + Cw + 1) * KP ^ (M₀ + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 ^ (n + k + 4) * ((CT * Cw + Cw + 1) * Lg ^ (Cg * ((M₀ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPM (by positivity)) (by positivity)
      _ = _ := by ring
  have hconst : 2 ^ k * 2 ^ n * (|C₀| * Lg ^ C₀) * Kc * γ ≤ C * Lg ^ C := by
    have hE : Lg ^ C₀ * Lg ^ (Cg * ((M₀ : ℝ) + 1)) * Lg ^ Cg ≤ Lg ^ C := by
      rw [← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos]
      apply Real.rpow_le_rpow_of_exponent_le hlog
      nlinarith [hC2]
    have h2pow : (2 : ℝ) ^ k * 2 ^ n * 2 ^ (n + k + 4) ≤ 2 ^ (2 * n + 2 * k + 5) := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    calc 2 ^ k * 2 ^ n * (|C₀| * Lg ^ C₀) * Kc * γ
        ≤ 2 ^ k * 2 ^ n * (|C₀| * Lg ^ C₀) *
          (2 ^ (n + k + 4) * (CT * Cw + Cw + 1) * Lg ^ (Cg * ((M₀ : ℝ) + 1))) * Lg ^ Cg := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hKc' (by positivity)) hγg hγ0 (by positivity)
      _ = (2 ^ k * 2 ^ n * 2 ^ (n + k + 4)) * (CT * Cw + Cw + 1) * |C₀| *
          (Lg ^ C₀ * Lg ^ (Cg * ((M₀ : ℝ) + 1)) * Lg ^ Cg) := by ring
      _ ≤ 2 ^ (2 * n + 2 * k + 5) * (CT * Cw + Cw + 1) * |C₀| * Lg ^ C := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2pow (by positivity)) (abs_nonneg _)) hE
            (by positivity) (by positivity)
      _ = K₁ * |C₀| * Lg ^ C := by rw [hK₁]
      _ ≤ C * Lg ^ C := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hLgpos.le _)
  have hσins : C * Lg ^ C ≤ (C + |Cg|) * Lg ^ (C + |Cg|) * σ := by
    have h1 : Lg ^ C * Lg ^ (Cg / 2) ≤ Lg ^ (C + |Cg|) := by
      rw [← Real.rpow_add hLgpos]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith [le_abs_self Cg, abs_nonneg Cg])
    calc C * Lg ^ C = C * Lg ^ C * 1 := (mul_one _).symm
      _ ≤ C * Lg ^ C * (σ * Lg ^ (Cg / 2)) :=
          mul_le_mul_of_nonneg_left hσ1 (mul_nonneg hC0 (Real.rpow_nonneg hLgpos.le _))
      _ = C * (Lg ^ C * Lg ^ (Cg / 2)) * σ := by ring
      _ ≤ (C + |Cg|) * Lg ^ (C + |Cg|) * σ := by
          have : 0 ≤ Lg ^ (C + |Cg|) := Real.rpow_nonneg hLgpos.le _
          gcongr
          · linarith [abs_nonneg Cg]
  have hrest : 0 ≤ Lp * env * lamkn * Nq := by positivity
  calc 2 ^ k * 2 ^ n * (ν * l * (|C₀| * Lg ^ C₀ * env) * Kc * (γ * Nq) * Lp * lamkn)
      = ν * l * ((2 ^ k * 2 ^ n * (|C₀| * Lg ^ C₀) * Kc * γ) * (Lp * env * lamkn * Nq)) := by ring
    _ ≤ ν * l * ((C * Lg ^ C) * (Lp * env * lamkn * Nq)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconst hrest) (mul_nonneg hν0 hl0)
    _ ≤ ν * l * (((C + |Cg|) * Lg ^ (C + |Cg|) * σ) * (Lp * env * lamkn * Nq)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσins hrest) (mul_nonneg hν0 hl0)
    _ = ν * l * ((C + |Cg|) * Lg ^ (C + |Cg|) * σ * Lp * env * lamkn * Nq) := by ring

/-- `λ ^ a (N ^ (2β)) ^ b ≤ λ ^ c` for `a + b ≤ c`. -/
private theorem trow_O5_aux_lam (p : Layer.LayerParams) (hN : 1 ≤ p.N) (a b c : ℕ) (h : a + b ≤ c) :
    Layer.lamPow p a * (p.N ^ (2 * p.β)) ^ b ≤ Layer.lamPow p c := by
  have hNpos : 0 < p.N := by linarith
  have e : Layer.lamPow p a * (p.N ^ (2 * p.β)) ^ b = p.N ^ (2 * p.β * ((a + b : ℕ) : ℝ)) := by
    unfold Layer.lamPow
    rw [← Real.rpow_natCast (p.N ^ (2 * p.β)) b, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    push_cast; ring_nf
  rw [e]
  unfold Layer.lamPow
  apply Real.rpow_le_rpow_of_exponent_le hN
  have : ((a + b : ℕ) : ℝ) ≤ c := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left this (by linarith [p.β_pos])

/-- Time row O5: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the stretching source of piece `j` satisfies the
vorticity time row with exponent `-2β`. -/
theorem trow_O5 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O5 (-(2 * p.β)) := by
  by_cases hβ0 : 0 < β
  swap
  · refine ⟨0, fun k n i hi C₀ ↦ ⟨0, fun p hβ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨N₂, hN₂⟩ := Layer.exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨N₂, fun k n i hi C₀ ↦ ?_⟩
  obtain ⟨CT, hCT0, hCT⟩ := BoussinesqBlowup.Evolution.cnormOn_taylorTrunc_le M₀ (k + 1) 1
  obtain ⟨Cw, hCw0, hCw⟩ := timeRows_PMweights_ring g n (k + 1) M₀
  set K₁ : ℝ := 2 ^ (2 * n + 2 * k + 5) * (CT * Cw + Cw + 1) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set C : ℝ := K₁ * (|C₀| + 1) + |C₀| + ((M₀ : ℝ) + 3) * |Cg| + 1 with hCdef
  refine ⟨C + |Cg|, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA j L hBT hNL hnj bbar hbbar hamp hiM hE l s
  have hG := hS.gauge
  have hN2' : N₂ ≤ p.N := hN
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := Layer.gauge_basic_bounds p hG
  have hC1 : K₁ * |C₀| ≤ C := by
    have := abs_nonneg C₀; have := abs_nonneg Cg; nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 2) ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 2) ≤ ((M₀ : ℝ) + 3) * |Cg| := by
      nlinarith [abs_nonneg Cg, le_abs_self Cg, neg_abs_le Cg]
    have : 0 ≤ K₁ * (|C₀| + 1) := by positivity
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  set Lg := Real.log p.N with hLgdef
  have hLgpos : 0 < Lg := by linarith
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  rw [← hMeq] at hCT
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := fun t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  have hν0 : 0 ≤ B.nu κ p.N := by
    have hk0 := hG.kappa.1
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  obtain ⟨hσB0, hσ1⟩ := row_G1_aux_sigma p hG hlog
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hKPL : K.P ≤ L := hBT.planar.P_le
  have hKP1 : 1 ≤ K.P := K.P_one
  have hKP0 : 0 ≤ K.P := by linarith
  have hKPg : K.P ≤ Lg ^ Cg := hG.P
  set L' := L + bbar * B.sigma κ with hL'def
  have hLL' : L ≤ L' := by rw [hL'def]; linarith [mul_nonneg hbbar hσB0]
  have hL'1 : 1 ≤ L' := hL1.trans hLL'
  have hL0 : 0 < L := by linarith
  have hNq0 : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  set lam : ℝ := p.N ^ (2 * p.β) with hlamdef
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hlam0 : 0 ≤ lam := by linarith
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hγg : p.gammaStar ≤ Lg ^ Cg := hG.gammaStar
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hℓ'1 : ℓ' ≤ 1 := by
    rw [hℓ']
    have h2 := hN₂ p.N hN2'
    rw [← hLgdef] at h2
    unfold Layer.LayerParams.ell
    rw [hβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ Lg ^ Cg * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right hγg (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hlamℓ : lam * ℓ' = p.gammaStar := by
    rw [hlamdef, hℓ']; unfold Layer.LayerParams.ell
    calc p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
          p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) := by ring
      _ = p.gammaStar := by rw [← Real.rpow_add hNpos]; simp
  have hlamℓ1 : 1 ≤ lam * ℓ' := by rw [hlamℓ]; exact hγ1
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtO_stretchV B R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46r.FtO_stretchV B R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
          (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        ((C + |Cg|) * Real.log p.N ^ (C + |Cg|) * B.sigma κ * L' ^ n *
        envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))))
  rw [← hLgdef]
  obtain ⟨σ, s', hgt, hσ⟩ : ∃ (σ : ℝ) (s' : Fin 2),
      (∀ t, (Layer.omToTrig (piece Pr p R Nprev i).om).g l s t =
        (fun x ↦ σ * (piece Pr p R Nprev i).om.g l s' t x)) ∧
      |σ| = 1 := by
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs01 with rfl | rfl
    · exact ⟨-1, 1, fun t ↦ by funext x; simp [Layer.omToTrig], by norm_num⟩
    · exact ⟨1, 0, fun t ↦ by funext x; simp [Layer.omToTrig], by norm_num⟩
  have hPMU : ∀ (t : ℝ) (x : R2), B.PMU p.M t x 1 =
      Analysis.taylorTrunc p.M (fun y ↦ B.U t y 1) x := by
    intro t x; simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  have hcoef : (Def46r.FtO_stretchV B R p.N (pieceFam Pr p R Nprev i) i).g l s =
      fun t x ↦ (σ * (piece Pr p R Nprev i).om.g l s' t x) *
        (-(Analysis.taylorTrunc p.M (fun y ↦ B.U t y 1) x * B.PMinvR p.M t x) -
          B.mu t * (B.PMrcOverR p.M t x - 1)) := by
    funext t x
    change (-(B.PMU p.M t x 1 * B.PMinvR p.M t x) - B.mu t * (B.PMrcOverR p.M t x - 1)) *
        (Layer.omToTrig (piece Pr p R Nprev i).om).g l s t x = _
    rw [hPMU, hgt t]
    ring
  rw [hcoef]
  set gω : ℝ → R2 → ℝ := (piece Pr p R Nprev i).om.g l s' with hgωdef
  set gt : ℝ → R2 → ℝ := fun t x ↦ σ * gω t x with hgtdef
  set T1 : ℝ → R2 → ℝ := fun t x ↦ Analysis.taylorTrunc p.M (fun y ↦ B.U t y 1) x with hT1
  set bb : ℝ → R2 → ℝ := fun t x ↦
      -(T1 t x * B.PMinvR p.M t x) - B.mu t * (B.PMrcOverR p.M t x - 1) with hbb
  change Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ gt t x * bb t x) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n (fun s' ↦ gt s' x * bb s' x) (Icc B.tIn B.τ) t) ≤ _
  have hgω : Layer.EnvSmooth (Icc B.tIn B.τ) gω :=
    (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS i hi l s').2.1
  have hgts : Layer.EnvSmooth (Icc B.tIn B.τ) gt := contDiffOn_const.mul hgω
  have hH0 : (0 : ℝ) < g.R₀ / 4 := by have := g.R₀_pos; positivity
  have hH1 : g.R₀ / 4 < g.R₀ / 2 := by have := g.R₀_pos; linarith
  set ψ : ContDiffBump (0 : R2) := ⟨g.R₀ / 4, g.R₀ / 2, hH0, hH1⟩ with hψdef
  set Ut : ℝ → R2 → ℝ := fun t y ↦ ψ y * B.U t y 1 with hUt
  have hψ1 : ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 4), (ψ : R2 → ℝ) y = 1 := fun y hy ↦
    ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hψsupp : tsupport (ψ : R2 → ℝ) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro y hy
    rw [ψ.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hy
    have h1 := PiLp.norm_apply_le y 1
    rw [Real.norm_eq_abs] at h1
    have := g.R₀_le; have := g.r₀_pos; have := neg_abs_le (y 1)
    change -(3 * g.r₀ / 4) < y 1
    change ‖y‖ ≤ g.R₀ / 2 at hy
    linarith
  have hUtS : Layer.EnvSmooth (Icc B.tIn B.τ) Ut := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (ψ : R2 → ℝ) z.2 * B.U z.1 z.2 1)
        (Icc B.tIn B.τ ×ˢ univ)
    have hψs : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (ψ : R2 → ℝ) z.2) := ψ.contDiff.comp contDiff_snd
    have hHo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have HN : ∀ w : ℝ × R2, w.1 ∈ Icc B.tIn B.τ → w.2 ∈ Ring3D.halfPlane (3 * g.r₀ / 4) →
        w.2 ∈ halfPlaneN g (B.xc w.1) := by
      intro w hw1 hw2
      have hn : ‖B.xc w.1‖ ≤ g.R₀ / 2 := hwf.node_ok w.1 hw1
      have h1 := PiLp.norm_apply_le (B.xc w.1) 1
      rw [Real.norm_eq_abs] at h1
      have := neg_abs_le ((B.xc w.1) 1); have := g.R₀_le; have := g.r₀_pos
      change -(3 * g.r₀ / 4) < w.2 1 at hw2
      change 0 < g.radN (B.xc w.1) w.2
      simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
      linarith
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    by_cases hz2 : z.2 ∈ Ring3D.halfPlane (3 * g.r₀ / 4)
    · refine ⟨univ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4), isOpen_univ.prod hHo, ⟨mem_univ _, hz2⟩, ?_⟩
      have hU : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ B.U w.1 w.2 1)
          ((Icc B.tIn B.τ ×ˢ univ) ∩ (univ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hwf.smoothU).mono
          (fun w hw ↦ by
            exact ⟨hw.1.1, HN w hw.1.1 hw.2.2⟩)).congr fun w _ ↦ rfl
      exact hψs.contDiffOn.mul hU
    · have hnt : z.2 ∉ tsupport (ψ : R2 → ℝ) := fun h ↦ hz2 (hψsupp h)
      refine ⟨univ ×ˢ (tsupport (ψ : R2 → ℝ))ᶜ, isOpen_univ.prod (isClosed_tsupport _).isOpen_compl,
          ⟨mem_univ _, hnt⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : ℝ))).congr fun w hw ↦ ?_
      show (ψ : R2 → ℝ) w.2 * B.U w.1 w.2 1 = (0 : ℝ)
      have hw2 : w.2 ∉ tsupport (ψ : R2 → ℝ) := hw.2.2
      rw [image_eq_zero_of_notMem_tsupport hw2, zero_mul]
  have hTay := Layer.timeRows_rowTh_taylor_aux_tayComm hab Ut hUtS p.M
  have hjet : ∀ (f₁ f₂ : R2 → ℝ), EqOn f₁ f₂ (Metric.ball (0 : R2) (g.R₀ / 4)) →
      Analysis.taylorTrunc p.M f₁ = Analysis.taylorTrunc p.M f₂ := by
    intro f₁ f₂ hfg
    rw [BoussinesqBlowup.Evolution.cnormOn_taylorTrunc_le_repr_aux p.M f₁,
        BoussinesqBlowup.Evolution.cnormOn_taylorTrunc_le_repr_aux p.M f₂]
    funext x
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    unfold Analysis.mixedPartial
    rw [BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball hfg _
        (Metric.mem_ball_self hH0)]
  have hTeq : ∀ s, Analysis.taylorTrunc p.M (Ut s) =
      Analysis.taylorTrunc p.M (fun y ↦ B.U s y 1) := fun s ↦
    hjet _ _ fun y hy ↦ by change (ψ : R2 → ℝ) y * B.U s y 1 = B.U s y 1; rw [hψ1 y hy, one_mul]
  have hT1s : Layer.EnvSmooth (Icc B.tIn B.τ) T1 := by
    have h := hTay.1; simp only [hTeq] at h; exact h
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnj
  obtain ⟨⟨hsm2, -, hsm3⟩, hnode3, hroww⟩ := hCw p K L hwf hBTn hL1 hKPL
  rw [← hMeq] at hsm2 hsm3 hnode3 hroww
  have hA10 : 0 ≤ CT * K.P ^ (p.M + 1) := by positivity
  obtain ⟨hbs, hbrows⟩ := trow_O5_aux_cellT hab T1 (fun t x ↦ B.PMinvR p.M t x)
      (fun t x ↦ B.PMrcOverR p.M t x) B.mu
    hT1s hsm2 hsm3 hBT.smoothMu n k (CT * K.P ^ (p.M + 1)) Cw Cw K.P L hA10 hCw0 hCw0 hKP0 hL1
    (fun a' ha' t ht w hw y hy ↦ by
      have hcomm : (fun x ↦ iteratedDerivWithin a' (fun s ↦ T1 s x) (Icc B.tIn B.τ) t) =
          Analysis.taylorTrunc p.M (fun y ↦
            iteratedDerivWithin a' (fun s ↦ Ut s y) (Icc B.tIn B.τ) t) := by
        funext x
        rw [show (fun s ↦ T1 s x) = fun s ↦
            Analysis.taylorTrunc p.M (Ut s) x from funext fun s ↦ by rw [hTeq s]]
        exact hTay.2 a' t ht x
      rw [hcomm]
      have hfb := hBT.planar.dtU' a' (ha'.trans hnj) t ht 1 p.M (by
        have : p.M + 1 ≤ (p.M + 1) * (2 * p.M + 2) := Nat.le_mul_of_pos_right _ (by omega)
        omega)
      have hJ0 : 0 ≤ K.P ^ (p.M + 1) * L ^ a' := by positivity
      have hEqF : EqOn (fun y ↦ iteratedDerivWithin a' (fun s ↦ Ut s y) (Icc B.tIn B.τ) t)
          (fun y ↦ iteratedDerivWithin a' (fun s ↦ B.U s y 1) (Icc B.tIn B.τ) t)
            (Metric.ball (0 : R2) (g.R₀ / 4)) :=
        fun y hy ↦ by
          change iteratedDerivWithin a' (fun s ↦ Ut s y) (Icc B.tIn B.τ) t = _
          rw [show (fun s ↦ Ut s y) = fun s ↦ B.U s y 1 from
            funext fun s ↦ by change (ψ : R2 → ℝ) y * B.U s y 1 = _; rw [hψ1 y hy, one_mul]]
      have hJ : ∀ a b : ℕ, a + b ≤ p.M →
          |Analysis.mixedPartial a b (fun y ↦
              iteratedDerivWithin a' (fun s ↦ Ut s y) (Icc B.tIn B.τ) t) 0| ≤
            K.P ^ (p.M + 1) * L ^ a' := fun a b hab' ↦ by
        unfold Analysis.mixedPartial
        rw [BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball hEqF _
            (Metric.mem_ball_self hH0)]
        exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hJ0 hfb _ (by simp; omega) 0
            (Metric.mem_ball_self two_pos)
      have hT := hCT _ _ hJ0 hJ
      refine (BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
            (by positivity) hT w hw y hy).trans
            (le_of_eq ?_)
      ring)
    (fun a' ha' t ht w hw y hy ↦
            (hroww a' ha' t ht w hw y (Metric.ball_subset_ball (by norm_num) hy)).1)
    (fun a' ha' t ht w hw y hy ↦
            (hroww a' ha' t ht w hw y (Metric.ball_subset_ball (by norm_num) hy)).2.2)
    (fun a' ha' t ht ↦ hBT.dtMu a' (ha'.trans hnj) t ht)
    (fun t ht ↦ by
      have h := Analysis.D3_1_jet p.M (fun y ↦ B.U t y 1) 0 0
      simp only [zero_add, Nat.zero_le, ite_true, Analysis.mixedPartial, List.replicate,
          List.nil_append, iteratedPartialDeriv_word] at h
      change Analysis.taylorTrunc p.M (fun y ↦ B.U t y 1) 0 = 0
      rw [h, hwf.restU t ht]; rfl)
    hnode3
  have hbs' : Layer.EnvSmooth (Icc B.tIn B.τ) bb := hbs
  have hprods : Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ gt t x * bb t x) := hgts.mul hbs'
  refine ⟨hprods, fun t ht ↦ ?_⟩
  set A0 : ℝ := |C₀| * Lg ^ C₀ * envScale p R i t with hA0
  have henvt := henv t ht
  have hA00 : 0 ≤ A0 := by have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; positivity
  set Kc : ℝ := 2 ^ (n + k + 4) * (CT * K.P ^ (p.M + 1) * Cw + K.P * (Cw + 1)) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  obtain ⟨ρ', hρ'lt, hρ'⟩ := seedSupp_closedBall_ring Pr p R K Nprev Cg hS
  have hgzero : ∀ y, y ∉ Metric.closedBall (0 : R2) ρ' → ∀ s'' ∈ Icc B.tIn B.τ, gt s'' y = 0 := by
    intro y hy s'' hs''
    obtain ⟨hsp1, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS s'' hs''
    have hty : y ∉ tsupport (gω s'') := fun h ↦ hy ((hsp1 i hi l s').2.1.trans (hρ' s'' hs'') h)
    change σ * gω s'' y = 0
    rw [image_eq_zero_of_notMem_tsupport hty, mul_zero]
  have hPsupp : tsupport (fun y ↦
      iteratedDerivWithin n (fun s'' ↦ gt s'' y * bb s'' y) (Icc B.tIn B.τ) t) ⊆
      Metric.ball (0 : R2) ℓ' := by
    have hsub : Function.support (fun y ↦
        iteratedDerivWithin n (fun s'' ↦ gt s'' y * bb s'' y) (Icc B.tIn B.τ) t) ⊆
        Metric.closedBall (0 : R2) ρ' := by
      intro y hy
      by_contra hyb
      apply hy
      have h0 : ∀ s'' ∈ Icc B.tIn B.τ, gt s'' y * bb s'' y = 0 := fun s'' hs'' ↦ by
        rw [hgzero y hyb s'' hs'', zero_mul]
      change iteratedDerivWithin n (fun s' ↦ gt s' y * bb s' y) (Icc B.tIn B.τ) t = 0
      rw [iteratedDerivWithin_congr (f := fun s' ↦ gt s' y * bb s' y) (g := fun _ ↦ (0 : ℝ)) h0 ht,
          iteratedDerivWithin_const]
      split_ifs <;> rfl
    calc tsupport (fun y ↦ iteratedDerivWithin n (fun s'' ↦ gt s'' y * bb s'' y) (Icc B.tIn B.τ) t)
        ⊆ closure (Metric.closedBall (0 : R2) ρ') := closure_mono hsub
      _ = Metric.closedBall (0 : R2) ρ' := Metric.isClosed_closedBall.closure_eq
      _ ⊆ Metric.ball (0 : R2) ℓ' := Metric.closedBall_subset_ball hρ'lt
  have hAg : ∀ n1 ≤ n, ∀ (u : List (Fin 2)), u.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) ℓ',
      |iteratedPartialDeriv u (fun y ↦
          iteratedDerivWithin n1 (fun s'' ↦ gt s'' y) (Icc B.tIn B.τ) t) y| ≤
        (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) * lam ^ u.length := by
    intro n1 hn1 u hu y _
    have hgn : (fun y ↦ iteratedDerivWithin n1 (fun s'' ↦ gt s'' y) (Icc B.tIn B.τ) t) =
        fun y ↦ σ * iteratedDerivWithin n1 (fun s'' ↦ gω s'' y) (Icc B.tIn B.τ) t := by cas
    rw [hgn, Analysis.iterPartial_const_mul, abs_mul, hσ, one_mul]
    have h1 := (hE i hi le_rfl n1 hn1 u.length (by omega) t ht l s').2
    simp only [pieces] at h1
    have h2 : Analysis.cnorm u.length (fun y ↦
        iteratedDerivWithin n1 (fun s'' ↦ gω s'' y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p (u.length + n1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have h0 : 0 ≤ Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1) := by
        have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _
        have := hlam (u.length + n1); positivity
      have : C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1) ≤
          |C₀| * Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1) := by
        calc C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1)
            = C₀ * (Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1)) := by
              rw [hLgdef]; ring
          _ ≤ |C₀| * (Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ = _ := by ring
      calc B.nu κ p.N * l *
            ((fun _ : ℕ ↦ C₀) (n1 + u.length) * Real.log p.N ^ (fun _ : ℕ ↦ C₀) (n1 + u.length) *
              L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1))
          = B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t *
            Layer.lamPow p (u.length + n1)) := by
            rfl
        _ ≤ B.nu κ p.N * l * (|C₀| * Lg ^ C₀ * L' ^ n1 * envScale p R i t *
            Layer.lamPow p (u.length + n1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h3 :=
      Analysis.abs_iterPartial_le_of_cnorm_le
          (by have := hlam (u.length + n1); positivity) h2 u le_rfl y
    refine h3.trans (le_of_eq ?_)
    have e : Layer.lamPow p (u.length + n1) = Layer.lamPow p n1 * lam ^ u.length := by
      rw [hlamdef]; unfold Layer.lamPow
      rw [← Real.rpow_natCast (p.N ^ (2 * p.β)) u.length, ← Real.rpow_mul hNpos.le,
          ← Real.rpow_add hNpos]
      push_cast; ring_nf
    rw [e]; ring
  have hBh : ∀ n2 ≤ n, ∀ (v : List (Fin 2)), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) ℓ',
      |iteratedPartialDeriv v (fun y ↦
          iteratedDerivWithin n2 (fun s'' ↦ bb s'' y) (Icc B.tIn B.τ) t) y| ≤
        (Kc * L ^ n2 * ℓ') * lam ^ v.length := by
    intro n2 hn2 v hv y hy
    have h := hbrows n2 hn2 t ht ℓ' lam hℓ'pos hℓ'1 hlam1 hlamℓ1 v.length hv
    have h' := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity)
        h v le_rfl y hy
    exact h'.trans (le_of_eq (by ring))
  have hleib := Layer.timeRows_quad_pres_aux_leib2 hab Metric.isOpen_ball gt bb hgts hbs' n k
    (fun n1 ↦ B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) (fun n2 ↦ Kc * L ^ n2 * ℓ') lam
    t ht hAg hBh
  set Pf : R2 → ℝ := fun y ↦
      iteratedDerivWithin n (fun s'' ↦ gt s'' y * bb s'' y) (Icc B.tIn B.τ) t with hPf
  have hPs : ContDiff ℝ ∞ Pf :=
    Layer.timeRows_mul_fun_aux_xsmooth hab (fun t x ↦ gt t x * bb t x) hprods n t ht
  have hPsk : ContDiff ℝ k Pf := hPs.of_le (by exact_mod_cast le_top)
  have heq := Analysis.cnormOn_eq_cnorm_of_tsupport_subset (j := k) hPsupp
  set Mb : ℝ := B.nu κ p.N * l * A0 * Kc * ℓ' * L' ^ n * Layer.lamPow p (k + n) with hMb
  have hMb0 : 0 ≤ Mb := by have := hlam (k + n); positivity
  have hcn : Analysis.cnorm k Pf ≤ ENNReal.ofReal (2 ^ k * 2 ^ n * Mb) := by
    rw [← heq]
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
    refine (hleib w hw y hy).trans ?_
    have hterm : ∀ n1 ∈ Finset.range (n + 1),
        (n.choose n1 : ℝ) * (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) *
          (Kc * L ^ (n - n1) * ℓ') * lam ^ w.length ≤
          (n.choose n1 : ℝ) * Mb := by
      intro n1 hn1
      have hn1' : n1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
      have hLpow : L' ^ n1 * L ^ (n - n1) ≤ L' ^ n := by
        calc L' ^ n1 * L ^ (n - n1) ≤ L' ^ n1 * L' ^ (n - n1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hLL' _) (by positivity)
          _ = L' ^ n := by rw [← pow_add]; congr 1; omega
      have hlampow : Layer.lamPow p n1 * lam ^ w.length ≤ Layer.lamPow p (k + n) :=
        trow_O5_aux_lam p hN1 n1 w.length (k + n) (by omega)
      have e : (n.choose n1 : ℝ) * (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) *
          (Kc * L ^ (n - n1) * ℓ') * lam ^ w.length =
          (n.choose n1 : ℝ) * ((B.nu κ p.N * l * A0 * Kc * ℓ') *
            ((L' ^ n1 * L ^ (n - n1)) * (Layer.lamPow p n1 * lam ^ w.length))) := by ring
      rw [e, hMb]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h0 : 0 ≤ B.nu κ p.N * l * A0 * Kc * ℓ' := by positivity
      calc (B.nu κ p.N * l * A0 * Kc * ℓ') * ((L' ^ n1 * L ^ (n - n1)) *
          (Layer.lamPow p n1 * lam ^ w.length))
          ≤ (B.nu κ p.N * l * A0 * Kc * ℓ') * (L' ^ n * Layer.lamPow p (k + n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hLpow hlampow (by have := hlam n1; positivity) (by positivity)) h0
        _ = _ := by ring
    have hsum : (∑ n1 ∈ Finset.range (n + 1),
        (n.choose n1 : ℝ) * (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) *
        (Kc * L ^ (n - n1) * ℓ')) * lam ^ w.length ≤ 2 ^ n * Mb := by
      rw [Finset.sum_mul]
      calc ∑ n1 ∈ Finset.range (n + 1),
            (n.choose n1 : ℝ) * (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) *
            (Kc * L ^ (n - n1) * ℓ') * lam ^ w.length
          ≤ ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * Mb := Finset.sum_le_sum hterm
        _ = (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ)) * Mb := by rw [Finset.sum_mul]
        _ = 2 ^ n * Mb := by
            have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n); push_cast at h; rw [h]
    have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hw
    calc 2 ^ w.length * (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) *
          (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) *
            (Kc * L ^ (n - n1) * ℓ')) * lam ^ w.length
        = 2 ^ w.length * ((∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) *
          (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p n1) * (Kc * L ^ (n - n1) * ℓ')) * lam ^
            w.length) := by ring
      _ ≤ 2 ^ k * (2 ^ n * Mb) := mul_le_mul h2w hsum
          (mul_nonneg (Finset.sum_nonneg fun n1 _ ↦ by
            have := hlam n1; positivity) (pow_nonneg hlam0 _)) (by positivity)
      _ = 2 ^ k * 2 ^ n * Mb := by ring
  refine hcn.trans (ENNReal.ofReal_le_ofReal ?_)
  · have hℓ'eq : ℓ' = p.gammaStar * p.N ^ (-(2 * p.β)) := by rw [hℓ']; rfl
    have hC2' : C₀ + Cg * ((p.M : ℝ) + 2) ≤ C := by rw [hMeq]; exact hC2
    rw [hMb, hA0, hKc, hℓ'eq]
    exact trow_O5_aux_book k n p.M C₀ Cg C K₁ CT Cw K.P Lg p.gammaStar (B.sigma κ) (B.nu κ p.N) l
      (envScale p R i t) (Layer.lamPow p (k + n)) (p.N ^ (-(2 * p.β))) (L' ^ n) hK₁
        hC1 hC2' hC0 hCT0
        hCw0 hKP1 hKPg hlog
      hγpos.le hγg hσ1 hσB0 hν0 hl0 henvt (hlam _).le hNq0.le (pow_nonneg (by linarith) n)

/-- Core bound of row O12: its time rows through the two-family convolutions `phaseConv2` of the
envelope rows of piece `j` and of the earlier pieces. -/
theorem trow_O12_aux_core (Pr : Layer.Profiles) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ) (jm m j : ℕ) (hj : 1 ≤ j)
    (hab : B.tIn < B.τ)
    (Cq : ℝ) (hCq0 : 0 ≤ Cq) (eq : ℕ) (Lb : ℕ) (hLb : Lb = 2 ^ j)
    (hq : ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, g.NodeOK (xc t)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (Xt : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing g (Xt t) p.M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) Xt (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ i t, 0 ≤ G1 i t) → (∀ i t, 0 ≤ G2 i t) → μ ≤ lam → g.r₀⁻¹ ≤ lam → P.L ≤ Lb → Q.L ≤ Lb →
      (∀ (s : Fin 2) (t : ℝ), P.g 0 s t = fun _ ↦ 0) →
      (∀ (s : Fin 2) (t : ℝ), Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (P.g l s) ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm
            (m + 2 * p.M + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          Layer.EnvTimeRows (Icc a b) (Q.g l s) ℓ' G2 lam (N * l) jm (m + 2 * p.M + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        Layer.EnvSmooth (Icc a b) ((Analysis.Pres.dot (fun q ↦ vMpres g xc p.M Xt N P q) (fun q ↦
          Layer.presGrad Xt N q Q)).g l s) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b,
          Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦
            (Analysis.Pres.dot (fun q ↦ vMpres g xc p.M Xt N P q) (fun q ↦
              Layer.presGrad Xt N q Q)).g l s s' x) (Icc a b) t) ≤
            ENNReal.ofReal (Cq * (γ + CX + Ξ₀ + Ξc) ^ eq *
              (Layer.phaseConv2 G1 G2 (μ * Θ) n t * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (m + 1))))
    {ℓ' lam Ξ₀ μ Θ Ξc : ℝ} (hPh : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX ℓ')
    (hPT : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * ℓ') jm Ξ₀ μ Θ)
    (hok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t))
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)) (hΞc : 1 ≤ Ξc)
    (hxcr : ∀ n, 1 ≤ n → n ≤ jm → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤ Ξc * Θ ^ n)
    (hN1 : 1 ≤ p.N) (hμ : μ ≤ lam) (hr0 : g.r₀⁻¹ ≤ lam)
    (hν0 : 0 ≤ B.nu κ p.N)
    (W : ℕ → ℕ → ℝ → ℝ) (hW0 : ∀ i n t, 0 ≤ W i n t)
    (hEω : ∀ i, 1 ≤ i → i ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l' q) ℓ' (fun n t ↦
        B.nu κ p.N * l' * W i n t) lam
        (p.N * l') jm (m + 2 * p.M + 2))
    (l : ℕ) (s : Fin 2) :
    Layer.EnvSmooth (Icc B.tIn B.τ) ((Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j).g l s) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s' ↦
        (Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j).g l s s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cq * (p.gammaStar + K.CX + Ξ₀ + Ξc) ^ eq *
          (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ (m + 1)) *
          (Layer.phaseConv2 (fun n t ↦ B.nu κ p.N * W j n t)
              (fun n t ↦ ∑ i ∈ Finset.range j, B.nu κ p.N * Lb * W (i + 1) n t) (μ * Θ) n t +
           Layer.phaseConv2 (fun n t ↦ ∑ i ∈ Finset.range (j - 1), B.nu κ p.N * W (i + 1) n t)
              (fun n t ↦ B.nu κ p.N * Lb * W j n t) (μ * Θ) n t)) := by
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := (pjw_s_pot_6_auxdStable Pr p R Nprev j j).1 le_rfl
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev j i).1 hi
  have hZz : ∀ i, j < i → Z i = Layer.Pres2.zero :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev j i).2 hi
  set ν := B.nu κ p.N
  set T1 := Layer.omToTrig (sumTo Z j).om
  set T2 := Layer.omToTrig (Z j).om
  set D1 := Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N (Z j).om q) (fun q ↦
      Layer.presGrad R.X p.N q T1)
  set D2 := Analysis.Pres.dot (fun q ↦
      vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om q) (fun q ↦
      Layer.presGrad R.X p.N q T2)
  have hquad : (Def46r.quadO B R p.N Z j).g l s = fun t x ↦ D1.coef l s t x + D2.coef l s t x := rfl
  have hRef : ∀ l' : ℕ, 1 ≤ l' →
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev j).om.g l' 0) ℓ'
      (fun n t ↦ ν * l' * W j n t) lam (p.N * l') jm (m + 2 * p.M + 2) :=
        fun l' hl' ↦ hEω j hj le_rfl l' hl' 0
  have hbandsF : ∀ i, (Z (i + 1)).th.L ≤ 2 ^ (i + 1) ∧ (Z (i + 1)).om.L ≤ 2 ^ (i + 1) := by
    intro i
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]
      obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
      exact ⟨h1, h2⟩
    · rw [hZz (i + 1) (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hLP1 : (Z j).om.L ≤ Lb := by rw [hZj, hLb]; exact (piece_bands_ring Pr p R Nprev j hj).2.1
  have hLS : ∀ n, n ≤ j → (sumTo Z n).om.L ≤ Lb := by
    intro n hn
    exact (Layer.piece_bands_auxLsum hbandsF n).2.trans
        (by rw [hLb]; exact Nat.pow_le_pow_right (by norm_num) hn)
  have hB0piece : ∀ i (q : Fin 2) (t : ℝ), (Z (i + 1)).om.g 0 q t = fun _ ↦ 0 := by
    intro i q t
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact (piece_bands_ring Pr p R Nprev (i + 1) (by omega)).2.2.2.2.2.1 q t
    · rw [hZz (i + 1) (by omega)]; rfl
  have hB0j : ∀ (q : Fin 2) (t : ℝ), (Z j).om.g 0 q t = fun _ ↦ 0 := by
    intro q t; rw [hZj]; exact (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1 q t
  have hB0S : ∀ n (q : Fin 2) (t : ℝ), (sumTo Z n).om.g 0 q t = fun _ ↦ 0 :=
    fun n q t ↦ Layer.pres2_sum_om_harmonic_zero (fun i ↦ Z (i + 1)) t
      (fun i s ↦ hB0piece i s t) n q
  have hB0T : ∀ (S : Analysis.Pres), (∀ (q : Fin 2) (t : ℝ), S.g 0 q t = fun _ ↦ 0) →
      ∀ (q : Fin 2) (t : ℝ), (Layer.omToTrig S).g 0 q t = fun _ ↦ 0 := by
    intro S h q t
    funext x
    by_cases hq0 : q = 0
    · simp [Layer.omToTrig, hq0, congrFun (h 1 t) x]
    · simp [Layer.omToTrig, hq0, congrFun (h 0 t) x]
  have hEF : ∀ i (l' : ℕ), 1 ≤ l' → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z (i + 1)).om.g l' q) ℓ' (fun n t ↦
        ν * l' * W (i + 1) n t)
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by
    intro i l' hl' q
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact hEω (i + 1) (by omega) hi l' hl' q
    · rw [hZz (i + 1) (by omega)]
      exact Layer.timeRows_rowOm_quad_auxTmono (Layer.timeRows_rowOm_quad_auxTzero (hRef l' hl'))
        (fun n _ t _ ↦ by have := hW0 (i + 1) n t; positivity) le_rfl
  have hP1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Z j).om.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z j).om.g l' q) ℓ' (fun n t ↦ ν * W j n t * l')
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by
    intro l' hl' _ q
    rw [hZj]
    exact Layer.timeRows_rowOm_quad_auxTmono (hEω j hj le_rfl l' hl' q)
        (fun n _ t _ ↦ le_of_eq (by ring)) le_rfl
  have hQ1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ T1.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) (T1.g l' q) ℓ'
        (fun n t ↦ ∑ i ∈ Finset.range j, ν * Lb * W (i + 1) n t) lam (p.N * l') jm
          (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L (hLS j le_rfl))
    refine Layer.timeRows_rowOm_quad_auxTomTrig _ l' (fun q' ↦ ?_) q
    have hsum := Layer.timeRows_rowOm_quad_auxTsum hab (fun i ↦ Z (i + 1)) l' q' (fun i ↦ fun n t ↦
        ν * l' * W (i + 1) n t)
      (hRef l' hl') (fun i ↦ hEF i l' hl' q') j
    refine Layer.timeRows_rowOm_quad_auxTmono hsum (fun n _ t _ ↦
        Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
    have := hW0 (i + 1) n t
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl'Lb hν0) this
  have hP2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (sumTo Z (j - 1)).om.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((sumTo Z (j - 1)).om.g l' q) ℓ'
        (fun n t ↦ (∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t) * l') lam (p.N * l') jm
          (m + 2 * p.M + 2) := by
    intro l' hl' _ q
    have hsum := Layer.timeRows_rowOm_quad_auxTsum hab (fun i ↦ Z (i + 1)) l' q (fun i ↦ fun n t ↦
        ν * l' * W (i + 1) n t)
      (hRef l' hl') (fun i ↦ hEF i l' hl' q) (j - 1)
    refine Layer.timeRows_rowOm_quad_auxTmono hsum (fun n _ t _ ↦ le_of_eq ?_) le_rfl
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hQ2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ T2.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) (T2.g l' q) ℓ' (fun n t ↦ ν * Lb * W j n t) lam
        (p.N * l') jm (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L hLP1)
    refine Layer.timeRows_rowOm_quad_auxTomTrig _ l' (fun q' ↦ ?_) q
    rw [hZj]
    refine Layer.timeRows_rowOm_quad_auxTmono (hEω j hj le_rfl l' hl' q') (fun n _ t _ ↦ ?_) le_rfl
    have := hW0 j n t
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl'Lb hν0) this
  have hG1 : ∀ n t, 0 ≤ ν * W j n t := fun n t ↦ mul_nonneg hν0 (hW0 j n t)
  have hG2s : ∀ n t, 0 ≤ ∑ i ∈ Finset.range j, ν * Lb * W (i + 1) n t :=
    fun n t ↦ Finset.sum_nonneg fun i _ ↦ by have := hW0 (i + 1) n t; positivity
  have hG1' : ∀ n t, 0 ≤ ∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t :=
    fun n t ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg hν0 (hW0 (i + 1) n t)
  have hG2's : ∀ n t, 0 ≤ ν * Lb * W j n t := fun n t ↦ by have := hW0 j n t; positivity
  obtain ⟨hs1, hb1⟩ := hq hab B.xc hok hxc R.X p.gammaStar K.CX ℓ' Ξ₀ μ Θ Ξc hPh hPT hΞc hxcr
      p.N hN1 (Z j).om
    T1 _ _ lam hG1 hG2s hμ hr0 hLP1 (hLS j le_rfl) hB0j (hB0T _ (hB0S j)) hP1 hQ1 l s
  obtain ⟨hs2, hb2⟩ := hq hab B.xc hok hxc R.X p.gammaStar K.CX ℓ' Ξ₀ μ Θ Ξc hPh hPT
      hΞc hxcr p.N hN1
    (sumTo Z (j - 1)).om T2 _ _ lam hG1' hG2's hμ hr0 (hLS (j - 1) (by omega)) hLP1
    (hB0S (j - 1)) (hB0T _ hB0j) hP2 hQ2 l s
  have hc1 := Layer.timeRows_rowOm_quad_auxTcoefRow D1 l s hs1
  have hc2 := Layer.timeRows_rowOm_quad_auxTcoefRow D2 l s hs2
  rw [hquad]
  refine ⟨hc1.1.add hc2.1, fun n hn t ht ↦ ?_⟩
  set Φ : ℝ := Cq * (p.gammaStar + K.CX + Ξ₀ + Ξc) ^ eq *
      (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ (m + 1)) with hΦ
  set pc1 := Layer.phaseConv2 (fun n t ↦ ν * W j n t) (fun n t ↦ ∑ i ∈ Finset.range j,
      ν * Lb * W (i + 1) n t) (μ * Θ) n t
    with hpc1
  set pc2 := Layer.phaseConv2 (fun n t ↦ ∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t)
      (fun n t ↦ ν * Lb * W j n t)
    (μ * Θ) n t with hpc2
  have hγ1 : 1 ≤ p.gammaStar := (hPh t ht).one_le_γ
  have hCX := (hPh t ht).CX_pos
  have hΞ₀ : 1 ≤ Ξ₀ := hPT.2.1
  have hμΘ0 : 0 ≤ μ * Θ := by have := hPT.2.2.1; have := hPT.2.2.2.1; nlinarith
  have hlam0 : 0 ≤ lam := by linarith [hPT.2.2.1]
  have hpc1_0 : 0 ≤ pc1 := by
    simp only [hpc1, Layer.phaseConv2]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (hG1 _ _) (hG2s _ _)) (pow_nonneg hμΘ0 _)
  have hpc2_0 : 0 ≤ pc2 := by
    simp only [hpc2, Layer.phaseConv2]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (hG1' _ _) (hG2's _ _)) (pow_nonneg hμΘ0 _)
  have h1 :=
    hc1.2 n m t (Φ * pc1) (by positivity)
        ((hb1 n hn t ht).trans (le_of_eq (by rw [hΦ, hpc1]; ring_nf)))
  have h2 :=
    hc2.2 n m t (Φ * pc2) (by positivity)
        ((hb2 n hn t ht).trans (le_of_eq (by rw [hΦ, hpc2]; ring_nf)))
  have e :
      (fun x ↦ iteratedDerivWithin n (fun s' ↦
        D1.coef l s s' x + D2.coef l s s' x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hU
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hc1.1 x) t ht).of_le (by exact_mod_cast le_top))
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hc2.1 x) t ht).of_le (by exact_mod_cast le_top))
  rw [e]
  calc Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
          iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t)
      ≤ Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t) +
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t) :=
        Analysis.cnorm_add_le ((Layer.timeRows_mul_fun_aux_xsmooth hab _ hc1.1 n t ht).of_le
          (by exact_mod_cast le_top))
          ((Layer.timeRows_mul_fun_aux_xsmooth hab _ hc2.1 n t ht).of_le (by exact_mod_cast le_top))
    _ ≤ ENNReal.ofReal (Φ * pc1) + ENNReal.ofReal (Φ * pc2) := add_le_add h1 h2
    _ = ENNReal.ofReal (Φ * (pc1 + pc2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end Layer
end Ring
end EulerBlowup
