/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import PDE.Analysis.Calculus.PowerBounds

public import BoussinesqBlowup.Analysis.Kit

/-!
# Leibniz bounds on a set

Pointwise bounds for derivatives of products and monomials on a set `S` of the plane. The
iterated partial of `f g` along a word `w` is at most `2^|w| A B` on `S` when the partials of `f`
and `g` of order at most `|w|` are bounded there by `A` and `B`
(`abs_iteratedPartialDeriv_mul_le_on`), or `2^|w| M` when the products of their partials are bounded
by `M` (`abs_iteratedPartialDeriv_mul_le_of_prod`). Iterated partials of monomials are computed
exactly, and a bound on `cnormOn S j g` bounds each partial of order at most `j` at points of `S`.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

/-- The iterated partial along `w` of `c x₀^p x₁^q` is
`c q (q - 1) ⋯ p (p - 1) ⋯ x₀^(p - a) x₁^(q - b)`, with `a` and `b` the numbers of zeros and ones
in `w` and falling factorials of those lengths. -/
theorem iteratedPartialDeriv_const_mul_monom (w : List (Fin 2)) (p q : ℕ) (c : ℝ) :
    iteratedPartialDeriv w (fun x ↦ c * monom p q x) = fun x ↦
      c * (q.descFactorial (w.count 1) : ℝ) * (p.descFactorial (w.count 0) : ℝ) *
        monom (p - w.count 0) (q - w.count 1) x := by
  rw [iterPartial_eq_mixedPartial
      ((const_mul_monom_contDiff p q c).of_le (by exact_mod_cast le_top))
    w le_rfl, mixedPartial, iterPartial_append, iterPartial_one_monom, iterPartial_zero_monom]

/-- The Leibniz bound on a set: if the partials of order at most `|w|` of the `C^|w|` functions `f`
and `g` are bounded on `S` by `A` and `B`, the iterated partial of `f g` along `w` is at most
`2^|w| A B` on `S`. -/
theorem abs_iteratedPartialDeriv_mul_le_on (S : Set (ℝ^2)) :
    ∀ (w : List (Fin 2)) (f g : ℝ^2 → ℝ) (A B : ℝ),
    ContDiff ℝ w.length f → ContDiff ℝ w.length g →
    (∀ v : List (Fin 2), v.length ≤ w.length → ∀ x ∈ S, |iteratedPartialDeriv v f x| ≤ A) →
    (∀ v : List (Fin 2), v.length ≤ w.length → ∀ x ∈ S, |iteratedPartialDeriv v g x| ≤ B) →
    ∀ x ∈ S, |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤ 2 ^ w.length * A * B := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro f g A B _ _ hA hB x hx
      have h1 := hA [] le_rfl x hx
      have h2 := hB [] le_rfl x hx
      change |f x| ≤ A at h1
      change |g x| ≤ B at h2
      change |f x * g x| ≤ 2 ^ 0 * A * B
      rw [pow_zero, one_mul, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  | append_singleton u i ih =>
      intro f g A B hf hg hA hB x hx
      simp only [List.length_append, List.length_singleton] at hf hg hA hB ⊢
      have hf1 : ContDiff ℝ u.length (∂[i] f) :=
        cnorm_lt_top_aux2 hf [i] u.length (by simp only [List.length_singleton]; omega)
      have hg1 : ContDiff ℝ u.length (∂[i] g) :=
        cnorm_lt_top_aux2 hg [i] u.length (by simp only [List.length_singleton]; omega)
      have hf0 : ContDiff ℝ u.length f := hf.of_le (by exact_mod_cast Nat.le_succ _)
      have hg0 : ContDiff ℝ u.length g := hg.of_le (by exact_mod_cast Nat.le_succ _)
      have hne : ((u.length + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero u.length
      have hfd : Differentiable ℝ f := hf.differentiable hne
      have hgd : Differentiable ℝ g := hg.differentiable hne
      have hA0 : ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ x ∈ S, |iteratedPartialDeriv v f x| ≤ A :=
        fun v hv x hx ↦ hA v (by omega) x hx
      have hB0 : ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ x ∈ S, |iteratedPartialDeriv v g x| ≤ B :=
        fun v hv x hx ↦ hB v (by omega) x hx
      have hA1 : ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ x ∈ S, |iteratedPartialDeriv v (∂[i] f) x| ≤ A := by
        intro v hv x hx
        have h :=
          hA (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) x hx
        rwa [iterPartial_append] at h
      have hB1 : ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ x ∈ S, |iteratedPartialDeriv v (∂[i] g) x| ≤ B := by
        intro v hv x hx
        have h :=
          hB (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) x hx
        rwa [iterPartial_append] at h
      have h1 := ih (∂[i] f) g A B hf1 hg0 hA1 hB0 x hx
      have h2 := ih f (∂[i] g) A B hf0 hg1 hA0 hB1 x hx
      have hsum : iteratedPartialDeriv (u ++ [i]) (fun y ↦ f y * g y)
          = fun y ↦ iteratedPartialDeriv u (fun y ↦ ∂[i] f y * g y) y
              + iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) y := by
        rw [iterPartial_append]
        change iteratedPartialDeriv u (∂[i] (fun y ↦ f y * g y)) = _
        rw [PDE.Analysis.partialDeriv_mul_eq hfd hgd i]
        exact iterPartial_add (hf1.mul hg0) (hf0.mul hg1) u le_rfl
      rw [hsum]
      calc |iteratedPartialDeriv u (fun y ↦ ∂[i] f y * g y) x
              + iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) x|
          ≤ 2 ^ u.length * A * B + 2 ^ u.length * A * B := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = 2 ^ (u.length + 1) * A * B := by ring

/-- The sharper Leibniz bound on a set: if `|∂^u f x| |∂^v g x| ≤ M` on `S` whenever
`|u| + |v| ≤ |w|`, the iterated partial of `f g` along `w` is at most `2^|w| M` on `S`. -/
theorem abs_iteratedPartialDeriv_mul_le_of_prod (S : Set (ℝ^2)) :
    ∀ (w : List (Fin 2)) (f g : ℝ^2 → ℝ) (M : ℝ),
    ContDiff ℝ w.length f → ContDiff ℝ w.length g →
    (∀ u v : List (Fin 2), u.length + v.length ≤ w.length → ∀ x ∈ S,
        |iteratedPartialDeriv u f x| * |iteratedPartialDeriv v g x| ≤ M) →
    ∀ x ∈ S, |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤ 2 ^ w.length * M := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro f g M _ _ hM x hx
      have h := hM [] [] (by simp) x hx
      change |f x| * |g x| ≤ M at h
      change |f x * g x| ≤ 2 ^ 0 * M
      rw [pow_zero, one_mul, abs_mul]
      exact h
  | append_singleton u i ih =>
      intro f g M hf hg hM x hx
      simp only [List.length_append, List.length_singleton] at hf hg hM ⊢
      have hf1 : ContDiff ℝ u.length (∂[i] f) :=
        cnorm_lt_top_aux2 hf [i] u.length (by simp only [List.length_singleton]; omega)
      have hg1 : ContDiff ℝ u.length (∂[i] g) :=
        cnorm_lt_top_aux2 hg [i] u.length (by simp only [List.length_singleton]; omega)
      have hf0 : ContDiff ℝ u.length f := hf.of_le (by exact_mod_cast Nat.le_succ _)
      have hg0 : ContDiff ℝ u.length g := hg.of_le (by exact_mod_cast Nat.le_succ _)
      have hne : ((u.length + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero u.length
      have hfd : Differentiable ℝ f := hf.differentiable hne
      have hgd : Differentiable ℝ g := hg.differentiable hne
      have hM1 : ∀ u' v' : List (Fin 2), u'.length + v'.length ≤ u.length → ∀ x ∈ S,
          |iteratedPartialDeriv u' (∂[i] f) x| * |iteratedPartialDeriv v' g x| ≤ M := by
        intro u' v' h x hx
        have h' :=
          hM (u' ++ [i]) v' (by simp only [List.length_append, List.length_singleton]; omega) x hx
        rwa [iterPartial_append] at h'
      have hM2 : ∀ u' v' : List (Fin 2), u'.length + v'.length ≤ u.length → ∀ x ∈ S,
          |iteratedPartialDeriv u' f x| * |iteratedPartialDeriv v' (∂[i] g) x| ≤ M := by
        intro u' v' h x hx
        have h' :=
          hM u' (v' ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) x hx
        rwa [iterPartial_append] at h'
      have h1 := ih (∂[i] f) g M hf1 hg0 hM1 x hx
      have h2 := ih f (∂[i] g) M hf0 hg1 hM2 x hx
      have hsum : iteratedPartialDeriv (u ++ [i]) (fun y ↦ f y * g y)
          = fun y ↦ iteratedPartialDeriv u (fun y ↦ ∂[i] f y * g y) y
              + iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) y := by
        rw [iterPartial_append]
        change iteratedPartialDeriv u (∂[i] (fun y ↦ f y * g y)) = _
        rw [PDE.Analysis.partialDeriv_mul_eq hfd hgd i]
        exact iterPartial_add (hf1.mul hg0) (hf0.mul hg1) u le_rfl
      rw [hsum]
      calc |iteratedPartialDeriv u (fun y ↦ ∂[i] f y * g y) x
              + iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) x|
          ≤ 2 ^ u.length * M + 2 ^ u.length * M := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = 2 ^ (u.length + 1) * M := by ring

/-- A bound `r ≥ 0` on the `C^j` norm on `S` bounds every iterated partial of order at most `j` at
points of `S`. -/
theorem abs_iteratedPartialDeriv_le_of_cnormOn {S : Set (ℝ^2)} {j : ℕ} {g : ℝ^2 → ℝ}
    {r : ℝ} (hr : 0 ≤ r)
    (h : cnormOn S j g ≤ ENNReal.ofReal r) (w : List (Fin 2)) (hw : w.length ≤ j)
    (x : ℝ^2) (hx : x ∈ S) :
    |iteratedPartialDeriv w g x| ≤ r := by
  have h1 : (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ cnormOn S j g := by
    unfold cnormOn
    exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
  have h2 : ENNReal.ofReal ‖iteratedPartialDeriv w g x‖ ≤ ENNReal.ofReal r :=
    (ofReal_norm _).trans_le (h1.trans h)
  rw [ENNReal.ofReal_le_ofReal_iff hr, Real.norm_eq_abs] at h2
  exact h2

end BoussinesqBlowup.Analysis
