/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import AffineCore.Gauge.Framework.Ladder.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Derivatives of solutions of linear systems

For `Y' = B(t) Y` on an interval, every derivative is an operator applied to `Y`: `Y^(m) = Pcal_m Y`
with `Pcal_0 = 1` and `Pcal_{m+1} = Pcal_m' + Pcal_m B` (`iteratedDerivWithin_eq_Pcal`). If
`‖B^(i)‖ ≤ c_i R^(i+1)`, then `‖Pcal_j^(i)‖ ≤ D_j(i) R^(i+j)` with the combinatorial constants
`Dconst`, and so `‖Y^(m)‖ ≤ D_m(0) R^m ‖Y‖` (`norm_iteratedDerivWithin_le_of_linearODE`, and the
`Ico` form). Solutions of linear systems with smooth coefficients are smooth.
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

open LadderAux

/-- The operators `Pcal_m` with `Y^(m) = Pcal_m Y`. -/
@[expose]
noncomputable def Pcal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : ℝ → E →L[ℝ] E)
    (a b : ℝ) : ℕ → ℝ → (E →L[ℝ] E)
  | 0 => fun _ ↦ 1
  | m + 1 => fun t ↦ derivWithin (Pcal B a b m) (Icc a b) t + (Pcal B a b m t).comp (B t)

/-- The constants `D_j(i)`: `D_0 = δ_{i0}` and the Leibniz recursion in `j`. -/
@[expose] def Dconst (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun i ↦ if i = 0 then 1 else 0
  | j + 1 => fun i ↦ Dconst c j (i + 1) +
      ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Dconst c j a * c (i - a)

/-- `Pcal_0 = 1`. -/
@[simp] theorem Pcal_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : ℝ → E →L[ℝ] E)
    (a b : ℝ) (t : ℝ) : Pcal B a b 0 t = 1 := by rfl

/-- `Pcal_{m+1} = Pcal_m' + Pcal_m B`. -/
private theorem Pcal_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : ℝ → E →L[ℝ] E)
    (a b : ℝ) (m : ℕ) (t : ℝ) :
    Pcal B a b (m + 1) t = derivWithin (Pcal B a b m) (Icc a b) t +
      (Pcal B a b m t).comp (B t) := rfl

/-- `D_0(0) = 1`. -/
@[simp] theorem Dconst_zero_zero (c : ℕ → ℝ) : Dconst c 0 0 = 1 := by rfl

/-- `D_0(i) = 0` for `i ≠ 0`. -/
theorem Dconst_zero_of_pos (c : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) : Dconst c 0 i = 0 := by
  simp [Dconst, hi]

/-- `D_{j+1}(i) = D_j(i + 1) + Σ_a (i choose a) D_j(a) c_(i-a)`. -/
theorem Dconst_succ (c : ℕ → ℝ) (j i : ℕ) :
    Dconst c (j + 1) i = Dconst c j (i + 1) +
      ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Dconst c j a * c (i - a) := by rfl

section

/-- Each `Pcal_m` is smooth on the interval. -/
theorem Pcal_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ → E →L[ℝ] E}
    {a b : ℝ} (hab : a < b) (hB : ContDiffOn ℝ ∞ B (Icc a b)) :
    ∀ m, ContDiffOn ℝ ∞ (Pcal B a b m) (Icc a b)
  | 0 => contDiffOn_const
  | m + 1 => by
    have ih := Pcal_contDiffOn hab hB m
    have hd : ContDiffOn ℝ ∞ (derivWithin (Pcal B a b m) (Icc a b)) (Icc a b) :=
      ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).1 ih).2
    exact hd.add (ih.clm_comp hB)

/-- `Y^(m) = Pcal_m Y` on the interval. -/
theorem iteratedDerivWithin_eq_Pcal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a < b) (hB : ContDiffOn ℝ ∞ B (Icc a b)) {Y : ℝ → E}
    (hODE : ∀ t ∈ Icc a b, HasDerivWithinAt Y (B t (Y t)) (Icc a b) t) :
    ∀ m, ∀ t ∈ Icc a b, iteratedDerivWithin m Y (Icc a b) t = Pcal B a b m t (Y t)
  | 0 => fun t _ ↦ by simp
  | m + 1 => fun t ht ↦ by
    have ih := iteratedDerivWithin_eq_Pcal hab hB hODE m
    have hU := uniqueDiffOn_Icc hab
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun s hs ↦ ih s hs) (ih t ht)]
    have hP : HasDerivWithinAt (Pcal B a b m)
        (derivWithin (Pcal B a b m) (Icc a b) t) (Icc a b) t :=
      (((Pcal_contDiffOn hab hB m).differentiableOn (by simp)) t ht).hasDerivWithinAt
    have := (hP.clm_apply (hODE t ht)).derivWithin (hU t ht)
    rw [this, Pcal_succ]
    simp

/-- `‖Pcal_j^(i)‖ ≤ D_j(i) R^(i+j)` for `i + j ≤ N + 1`, when `‖B^(i)‖ ≤ c_i R^(i+1)` for
`i ≤ N`. -/
theorem norm_iteratedDerivWithin_Pcal_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a < b) (hB : ContDiffOn ℝ ∞ B (Icc a b))
    {R : ℝ} {c : ℕ → ℝ} {N : ℕ}
    (hc : ∀ i ≤ N, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i B (Icc a b) t‖ ≤ c i * R ^ (i + 1)) :
    ∀ j i, i + j ≤ N + 1 → ∀ t ∈ Icc a b,
      ‖iteratedDerivWithin i (Pcal B a b j) (Icc a b) t‖ ≤ Dconst c j i * R ^ (i + j) := by
  have hU := uniqueDiffOn_Icc hab
  intro j
  induction j with
  | zero =>
    intro i _ t _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [iteratedDerivWithin_zero, Pcal_zero, Dconst_zero_zero,
          Nat.add_zero, pow_zero, mul_one]
      exact ContinuousLinearMap.norm_id_le
    · have : iteratedDerivWithin i (Pcal B a b 0) (Icc a b) t = 0 :=
        iteratedDerivWithin_const_eq_zero (1 : E →L[ℝ] E) _ hi t
      rw [this, norm_zero, Dconst_zero_of_pos c hi.ne', zero_mul]
  | succ j ih =>
    intro i hij t ht
    have hPj := Pcal_contDiffOn hab hB j
    have hd : ContDiffOn ℝ ∞ (derivWithin (Pcal B a b j) (Icc a b)) (Icc a b) :=
      ((contDiffOn_infty_iff_derivWithin hU).1 hPj).2
    have hprod : ContDiffOn ℝ ∞ (fun t ↦ (Pcal B a b j t).comp (B t)) (Icc a b) := hPj.clm_comp hB
    have e1 : iteratedDerivWithin i (Pcal B a b (j + 1)) (Icc a b) t =
        iteratedDerivWithin (i + 1) (Pcal B a b j) (Icc a b) t +
          iteratedDerivWithin i (fun t ↦ (Pcal B a b j t).comp (B t)) (Icc a b) t := by
      rw [show Pcal B a b (j + 1) = fun t ↦ derivWithin (Pcal B a b j) (Icc a b) t +
          (Pcal B a b j t).comp (B t)
        from rfl]
      rw [iteratedDerivWithin_fun_add ht hU
          ((hd t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i))
        ((hprod t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)),
          iteratedDerivWithin_succ']
    rw [e1, Dconst_succ, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have := ih (i + 1) (by omega) t ht
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · have hL := (ContinuousLinearMap.compL ℝ E E
          E).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
        (hPj.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i))
          (hB.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)) hU ht (n := i) le_rfl
        (ContinuousLinearMap.norm_compL_le ℝ E E E)
      simp only [ContinuousLinearMap.compL_apply,
          norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hL
      refine hL.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a' ha' ↦ ?_
      have ha'i : a' ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha')
      have hi : i ≤ N := by omega
      have h1 := ih a' (by omega) t ht
      have h2 := hc (i - a') (by omega) t ht
      have h1' : 0 ≤ Dconst c j a' * R ^ (a' + j) := (norm_nonneg _).trans h1
      calc (i.choose a' : ℝ) * ‖iteratedDerivWithin a' (Pcal B a b j) (Icc a b) t‖ *
            ‖iteratedDerivWithin (i - a') B (Icc a b) t‖
          ≤ (i.choose a' : ℝ) * (Dconst c j a' * R ^ (a' + j)) * (c (i - a') * R ^ (i - a' + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) h1')
        _ = (i.choose a' : ℝ) * Dconst c j a' * c (i - a') *
            (R ^ (a' + j) * R ^ (i - a' + 1)) := by ring
        _ = (i.choose a' : ℝ) * Dconst c j a' * c (i - a') * R ^ (i + (j + 1)) := by
            rw [← pow_add]; congr 1; congr 1; omega

/-- Derivative bound for linear systems: `‖Y^(m)‖ ≤ D_m(0) R^m ‖Y‖` for `m ≤ N + 1`. -/
private theorem norm_iteratedDerivWithin_le_of_linearODE {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a < b) (hB : ContDiffOn ℝ ∞ B (Icc a b))
    {Y : ℝ → E} (hODE : ∀ t ∈ Icc a b, HasDerivWithinAt Y (B t (Y t)) (Icc a b) t)
    {R : ℝ} {c : ℕ → ℝ} {N : ℕ}
    (hc : ∀ i ≤ N, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i B (Icc a b) t‖ ≤ c i * R ^ (i + 1))
    {m : ℕ} (hm : m ≤ N + 1) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖iteratedDerivWithin m Y (Icc a b) t‖ ≤ Dconst c m 0 * R ^ m * ‖Y t‖ := by
  rw [iteratedDerivWithin_eq_Pcal hab hB hODE m t ht]
  have := norm_iteratedDerivWithin_Pcal_le hab hB hc m 0 (by omega) t ht
  rw [iteratedDerivWithin_zero, Nat.zero_add] at this
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))

end

section

/-- A solution of a linear system with smooth coefficient is `C^n` for every `n`. -/
private theorem contDiffOn_nat_of_linearODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E →L[ℝ] E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hB : ContDiffOn ℝ ∞ B s) {Y : ℝ → E}
    (hODE : ∀ t ∈ s, HasDerivWithinAt Y (B t (Y t)) s t) :
    ∀ n : ℕ, ContDiffOn ℝ n Y s
  | 0 => by
    have hY : ContinuousOn Y s := fun t ht ↦ (hODE t ht).continuousWithinAt
    exact_mod_cast contDiffOn_zero.2 hY
  | n + 1 => by
    have ih := contDiffOn_nat_of_linearODE hs hB hODE n
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_derivWithin hs]
    refine ⟨fun t ht ↦ (hODE t ht).differentiableWithinAt, by simp, ?_⟩
    have : ContDiffOn ℝ n (fun t ↦ B t (Y t)) s :=
      (hB.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).clm_apply ih
    exact this.congr fun t ht ↦ (hODE t ht).derivWithin (hs t ht)

/-- A solution of a linear system with smooth coefficient is smooth. -/
theorem contDiffOn_of_linearODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E →L[ℝ] E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hB : ContDiffOn ℝ ∞ B s) {Y : ℝ → E}
    (hODE : ∀ t ∈ s, HasDerivWithinAt Y (B t (Y t)) s t) : ContDiffOn ℝ ∞ Y s :=
  contDiffOn_infty.2 (contDiffOn_nat_of_linearODE hs hB hODE)

/-- Derivatives within `[t0, b']` agree with those within `[t0, T)` for `b' < T`. -/
private theorem iteratedDerivWithin_Icc_eq_Ico {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {t0 T b' : ℝ} (ht0 : t0 < b') (hb : b' < T) (hg : ContDiffOn ℝ ∞ g (Ico t0 T))
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc t0 b') :
    iteratedDerivWithin k g (Icc t0 b') t = iteratedDerivWithin k g (Ico t0 T) t := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Icc_subset_Ico_right hb) (uniqueDiffOn_Icc ht0)
      (uniqueDiffOn_Ico t0 T)
      (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)) ht]

/-- The derivative bound for linear systems on a half-open interval `[t0, T)`. -/
theorem norm_iteratedDerivWithin_le_of_linearODE_Ico {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : ℝ → E →L[ℝ] E} {t0 T : ℝ} (hB : ContDiffOn ℝ ∞ B (Ico t0 T))
    {Y : ℝ → E} (hODE : ∀ t ∈ Ico t0 T, HasDerivWithinAt Y (B t (Y t)) (Ico t0 T) t)
    {R : ℝ} {c : ℕ → ℝ} {N : ℕ}
    (hc : ∀ i ≤ N, ∀ t ∈ Ico t0 T, ‖iteratedDerivWithin i B (Ico t0 T) t‖ ≤ c i * R ^ (i + 1))
    {m : ℕ} (hm : m ≤ N + 1) {t : ℝ} (ht : t ∈ Ico t0 T) :
    ‖iteratedDerivWithin m Y (Ico t0 T) t‖ ≤ Dconst c m 0 * R ^ m * ‖Y t‖ := by
  have hb1 : t < (t + T) / 2 := by linarith [ht.2]
  have hb2 : (t + T) / 2 < T := by linarith [ht.2]
  have ht0 : t0 < (t + T) / 2 := lt_of_le_of_lt ht.1 hb1
  have hsub : Icc t0 ((t + T) / 2) ⊆ Ico t0 T := Icc_subset_Ico_right hb2
  have htc : t ∈ Icc t0 ((t + T) / 2) := ⟨ht.1, hb1.le⟩
  have hY : ContDiffOn ℝ ∞ Y (Ico t0 T) := contDiffOn_of_linearODE (uniqueDiffOn_Ico t0 T) hB hODE
  have hBc : ContDiffOn ℝ ∞ B (Icc t0 ((t + T) / 2)) := hB.mono hsub
  have hODEc : ∀ s ∈ Icc t0 ((t + T) / 2),
      HasDerivWithinAt Y (B s (Y s)) (Icc t0 ((t + T) / 2)) s :=
    fun s hs ↦ (hODE s (hsub hs)).mono hsub
  have hcc : ∀ i ≤ N, ∀ s ∈ Icc t0 ((t + T) / 2),
      ‖iteratedDerivWithin i B (Icc t0 ((t + T) / 2)) s‖ ≤ c i * R ^ (i + 1) := by
    intro i hi s hs
    rw [iteratedDerivWithin_Icc_eq_Ico ht0 hb2 hB i hs]
    exact hc i hi s (hsub hs)
  rw [← iteratedDerivWithin_Icc_eq_Ico ht0 hb2 hY m htc]
  exact norm_iteratedDerivWithin_le_of_linearODE ht0 hBc hODEc hcc hm htc

end

end AffineCore

end
