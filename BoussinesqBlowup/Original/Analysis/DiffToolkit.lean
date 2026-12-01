/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Regularity

public import BoussinesqBlowup.Original.Analysis.Family
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Set.Finite.List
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# Calculus with `C^n` norms on open sets

Rules for the norm `Analysis.cnormOn S n` of a function on an open set `S ⊆ ℝ²`: sums, differences,
constant multiples, products (with the Leibniz factor `2^n`), finite sums, partial derivatives and
constants; iterated partials of finite sums on `S` (`iteratedPartialDeriv_sum_eqOn`).
`localOp_bound` bounds `F(u₁, ..., uₘ)` and its differences in `C^n` for a smooth `F` on a compact
convex set. The second half proves the same closure rules for continuous families of
smooth functions, `SmoothFam`, and that a family that vanishes outside a ball extends from the ball
to the plane.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- A `C^n` bound `b` on `S` bounds each iterated partial of order at most `n` by `b` on `S`. -/
theorem abs_iterPartial_le_of_cnormOn {S : Set R2} {n : ℕ} {f : R2 → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : Analysis.cnormOn S n f ≤ ENNReal.ofReal b) (w : List (Fin 2)) (hw : w.length ≤ n)
    (x : R2) (hx : x ∈ S) :
    |iteratedPartialDeriv w f x| ≤ b := by
  have h1 : (‖iteratedPartialDeriv w f x‖₊ : ℝ≥0∞) ≤ Analysis.cnormOn S n f := by
    unfold Analysis.cnormOn; exact le_iSup₂_of_le w hw (le_iSup₂_of_le x hx le_rfl)
  have h2 := h1.trans h
  rw [← eNorm_eq_nnNorm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hb, Real.norm_eq_abs] at h2
  exact h2

/-- The `C^n` norm increases with `n`. -/
theorem cnormOn_mono_order {S : Set R2} {n n' : ℕ} (h : n ≤ n') (f : R2 → ℝ) :
    Analysis.cnormOn S n f ≤ Analysis.cnormOn S n' f := by
  unfold Analysis.cnormOn
  exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (hw.trans h) le_rfl

/-- Functions equal on an open set have equal iterated partials there. -/
theorem iterPartial_congr {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ} (h : EqOn f g S)
    (w : List (Fin 2)) :
    EqOn (iteratedPartialDeriv w f) (iteratedPartialDeriv w g) S := fun x hx ↦ by
  exact
    ((Filter.eventuallyEq_of_mem (hS.mem_nhds hx) h).iteratedPartialDeriv w).self_of_nhds

/-- Functions equal on an open set have the same `C^n` norm there. -/
theorem cnormOn_congr {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ} (h : EqOn f g S) (n : ℕ) :
    Analysis.cnormOn S n f = Analysis.cnormOn S n g := by
  unfold Analysis.cnormOn
  refine iSup_congr fun w ↦ iSup_congr fun _ ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
  rw [iterPartial_congr hS h w hx]

/-- On an open set, every iterated partial of a smooth function is smooth. -/
theorem cnormOn_add_le_aux_smooth {S : Set R2} (hS : IsOpen S) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (iteratedPartialDeriv w f) S
  | [] => hf
  | i :: w => by
    change ContDiffOn ℝ ∞ (fun x ↦
        fderiv ℝ (iteratedPartialDeriv w f) x (EuclideanSpace.single i (1 : ℝ))) S
    exact ((cnormOn_add_le_aux_smooth hS hf w).fderiv_of_isOpen hS (by simp)).clm_apply
        contDiffOn_const

/-- On an open set, every iterated partial of a smooth function is differentiable. -/
theorem cnormOn_add_le_aux_diff {S : Set R2} (hS : IsOpen S) {f : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (w : List (Fin 2)) {x : R2} (hx : x ∈ S) : DifferentiableAt ℝ (iteratedPartialDeriv w f) x :=
  ((cnormOn_add_le_aux_smooth hS hf w).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)

/-- Iterated partials of a sum are the sums of the iterated partials, on an open set. -/
theorem cnormOn_add_le_aux_eq {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) : ∀ w : List (Fin 2),
    EqOn (iteratedPartialDeriv w (fun x ↦ f x + g x)) (fun x ↦
      iteratedPartialDeriv w f x + iteratedPartialDeriv w g x) S
  | [] => fun _ _ ↦ rfl
  | i :: w => by
    intro x hx
    change fderiv ℝ (iteratedPartialDeriv w (fun x ↦ f x + g x)) x
        (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (iteratedPartialDeriv w f) x (EuclideanSpace.single i (1 : ℝ)) +
        fderiv ℝ (iteratedPartialDeriv w g) x (EuclideanSpace.single i (1 : ℝ))
    rw [(Filter.eventuallyEq_of_mem (hS.mem_nhds hx) (cnormOn_add_le_aux_eq hS hf hg w)).fderiv_eq]
    rw [show (fun x ↦ iteratedPartialDeriv w f x + iteratedPartialDeriv w g x) =
        iteratedPartialDeriv w f + iteratedPartialDeriv w g from rfl,
      fderiv_add (cnormOn_add_le_aux_diff hS hf w hx) (cnormOn_add_le_aux_diff hS hg w hx)]
    rfl

/-- Iterated partials of a finite sum of smooth functions are the sums of the iterated partials,
on an open set. -/
theorem iteratedPartialDeriv_sum_eqOn {ι : Type*} {S : Set R2} (hS : IsOpen S) (s : Finset ι)
    {f : ι → R2 → ℝ} (hf : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) S) (w : List (Fin 2)) :
    EqOn (iteratedPartialDeriv w (fun x ↦ ∑ k ∈ s, f k x))
      (fun x ↦ ∑ k ∈ s, iteratedPartialDeriv w (f k) x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _
    simp only [Finset.sum_empty]
    rw [Analysis.iterPartial_zero w]
  | insert a s ha ih =>
    intro x hx
    have hfa : ContDiffOn ℝ ∞ (f a) S := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) S := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hsum : ContDiffOn ℝ ∞ (fun x ↦ ∑ k ∈ s, f k x) S := ContDiffOn.sum fun k hk ↦ hfs k hk
    simp only [Finset.sum_insert ha]
    rw [cnormOn_add_le_aux_eq hS hfa hsum w hx]
    change iteratedPartialDeriv w (f a) x + iteratedPartialDeriv w (fun x ↦ ∑ k ∈ s, f k x) x = _
    rw [ih hfs hx]

/-- The `C^n` norm of a sum on an open set is at most the sum of the bounds. -/
theorem cnormOn_add_le {S : Set R2} (hS : IsOpen S) {n : ℕ} {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : Analysis.cnormOn S n f ≤ ENNReal.ofReal a)
    (hgb : Analysis.cnormOn S n g ≤ ENNReal.ofReal b) :
    Analysis.cnormOn S n (fun x ↦ f x + g x) ≤ ENNReal.ofReal (a + b) := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  rw [cnormOn_add_le_aux_eq hS hf hg w hx]
  exact (abs_add_le _ _).trans (add_le_add (abs_iterPartial_le_of_cnormOn ha hfa w hw x hx)
    (abs_iterPartial_le_of_cnormOn hb hgb w hw x hx))

/-- Iterated partials of a difference are the differences of the iterated partials, on an open set.
-/
theorem cnormOn_sub_le_aux_eq {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) : ∀ w : List (Fin 2),
    EqOn (iteratedPartialDeriv w (fun x ↦ f x - g x)) (fun x ↦
      iteratedPartialDeriv w f x - iteratedPartialDeriv w g x) S
  | [] => fun _ _ ↦ rfl
  | i :: w => by
    intro x hx
    change fderiv ℝ (iteratedPartialDeriv w (fun x ↦ f x - g x)) x
        (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (iteratedPartialDeriv w f) x (EuclideanSpace.single i (1 : ℝ)) -
        fderiv ℝ (iteratedPartialDeriv w g) x (EuclideanSpace.single i (1 : ℝ))
    rw [(Filter.eventuallyEq_of_mem (hS.mem_nhds hx) (cnormOn_sub_le_aux_eq hS hf hg w)).fderiv_eq]
    rw [show (fun x ↦ iteratedPartialDeriv w f x - iteratedPartialDeriv w g x) =
        iteratedPartialDeriv w f - iteratedPartialDeriv w g from rfl,
      fderiv_sub (cnormOn_add_le_aux_diff hS hf w hx) (cnormOn_add_le_aux_diff hS hg w hx)]
    rfl

/-- The `C^n` norm of a difference on an open set is at most the sum of the bounds. -/
theorem cnormOn_sub_le {S : Set R2} (hS : IsOpen S) {n : ℕ} {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : Analysis.cnormOn S n f ≤ ENNReal.ofReal a)
    (hgb : Analysis.cnormOn S n g ≤ ENNReal.ofReal b) :
    Analysis.cnormOn S n (fun x ↦ f x - g x) ≤ ENNReal.ofReal (a + b) := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  rw [cnormOn_sub_le_aux_eq hS hf hg w hx]
  exact (abs_sub _ _).trans (add_le_add (abs_iterPartial_le_of_cnormOn ha hfa w hw x hx)
    (abs_iterPartial_le_of_cnormOn hb hgb w hw x hx))

/-- `‖c f‖_{C^n} ≤ |c| b` when `‖f‖_{C^n} ≤ b`. -/
theorem cnormOn_const_mul_le {S : Set R2} {n : ℕ} {f : R2 → ℝ} (c : ℝ) {b : ℝ}
    (h : Analysis.cnormOn S n f ≤ ENNReal.ofReal b) :
    Analysis.cnormOn S n (fun x ↦ c * f x) ≤ ENNReal.ofReal (|c| * b) := by
  -- For `b < 0`, `ofReal b = ofReal 0`: argue with `max b 0`, which gives the same bound.
  have hb : 0 ≤ max b 0 := le_max_right _ _
  have h' : Analysis.cnormOn S n f ≤ ENNReal.ofReal (max b 0) :=
    h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hc : ENNReal.ofReal (|c| * max b 0) = ENNReal.ofReal (|c| * b) := by
    rcases le_total 0 b with hb0 | hb0
    · rw [max_eq_left hb0]
    · rw [max_eq_right hb0, mul_zero, ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg c) hb0)]
  rw [← hc]
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  rw [Analysis.iterPartial_const_mul c f w, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_iterPartial_le_of_cnormOn hb h' w hw x hx) (abs_nonneg c)

/-- The product rule for one partial derivative on an open set. -/
theorem cnormOn_mul_le_aux_pd {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (i : Fin 2) :
    EqOn (∂[i] (fun y ↦ f y * g y))
      (fun y ↦ f y * ∂[i] g y + g y * ∂[i] f y) S := by
  intro y hy
  unfold PDE.partialDeriv
  have hdf : DifferentiableAt ℝ f y := cnormOn_add_le_aux_diff hS hf [] hy
  have hdg : DifferentiableAt ℝ g y := cnormOn_add_le_aux_diff hS hg [] hy
  rw [fderiv_fun_mul hdf hdg]
  simp [smul_eq_mul]

/-- Leibniz bound for `f * g` when the partials of `f` and `g` of order `m` are bounded by
`A * lam ^ m` and `B * lam ^ m`. -/
theorem abs_iterPartial_mul_le_graded {S : Set R2} (hS : IsOpen S) {lam : ℝ} :
    ∀ (w : List (Fin 2)) (f g : R2 → ℝ) (A B : ℝ),
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
    (∀ v : List (Fin 2), v.length ≤ w.length →
      ∀ x ∈ S, |iteratedPartialDeriv v f x| ≤ A * lam ^ v.length) →
    (∀ v : List (Fin 2), v.length ≤ w.length →
      ∀ x ∈ S, |iteratedPartialDeriv v g x| ≤ B * lam ^ v.length) →
    ∀ x ∈ S, |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤
      2 ^ w.length * A * B * lam ^ w.length := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro f g A B _ _ hA hB x hx
    have h1 := hA [] le_rfl x hx
    have h2 := hB [] le_rfl x hx
    change |f x| ≤ A * lam ^ 0 at h1
    change |g x| ≤ B * lam ^ 0 at h2
    change |f x * g x| ≤ 2 ^ 0 * A * B * lam ^ 0
    rw [pow_zero, mul_one] at h1 h2
    rw [pow_zero, pow_zero, one_mul, mul_one, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  | append_singleton u i ih =>
    intro f g A B hf hg hA hB x hx
    simp only [List.length_append, List.length_singleton] at hA hB ⊢
    have hf1 : ContDiffOn ℝ ∞ (∂[i] f) S := cnormOn_add_le_aux_smooth hS hf [i]
    have hg1 : ContDiffOn ℝ ∞ (∂[i] g) S := cnormOn_add_le_aux_smooth hS hg [i]
    have hA0 : ∀ v : List (Fin 2), v.length ≤ u.length → ∀ x ∈ S, |iteratedPartialDeriv v f x| ≤
        A * lam ^ v.length :=
      fun v hv x hx ↦ hA v (by omega) x hx
    have hB0 : ∀ v : List (Fin 2), v.length ≤ u.length → ∀ x ∈ S, |iteratedPartialDeriv v g x| ≤
        B * lam ^ v.length :=
      fun v hv x hx ↦ hB v (by omega) x hx
    have hA1 : ∀ v : List (Fin 2), v.length ≤ u.length →
        ∀ x ∈ S, |iteratedPartialDeriv v (∂[i] f) x| ≤ (A * lam) * lam ^ v.length := by
      intro v hv x hx
      have h := hA (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) x hx
      rw [Analysis.iterPartial_append] at h
      simp only [List.length_append, List.length_singleton, pow_succ] at h
      exact h.trans_eq (by ring)
    have hB1 : ∀ v : List (Fin 2), v.length ≤ u.length →
        ∀ x ∈ S, |iteratedPartialDeriv v (∂[i] g) x| ≤ (B * lam) * lam ^ v.length := by
      intro v hv x hx
      have h := hB (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) x hx
      rw [Analysis.iterPartial_append] at h
      simp only [List.length_append, List.length_singleton, pow_succ] at h
      exact h.trans_eq (by ring)
    have h1 := ih f (∂[i] g) A (B * lam) hf hg1 hA0 hB1 x hx
    have h2 := ih g (∂[i] f) B (A * lam) hg hf1 hB0 hA1 x hx
    have hsum : iteratedPartialDeriv (u ++ [i]) (fun y ↦ f y * g y) x =
        iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) x +
          iteratedPartialDeriv u (fun y ↦ g y * ∂[i] f y) x := by
      rw [Analysis.iterPartial_append]
      change iteratedPartialDeriv u (∂[i] (fun y ↦ f y * g y)) x = _
      rw [iterPartial_congr hS (cnormOn_mul_le_aux_pd hS hf hg i) u hx,
        cnormOn_add_le_aux_eq hS (hf.mul hg1) (hg.mul hf1) u hx]
    rw [hsum]
    calc |iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) x +
          iteratedPartialDeriv u (fun y ↦ g y * ∂[i] f y) x|
        ≤ 2 ^ u.length * A * (B * lam) * lam ^ u.length + 2 ^ u.length * B * (A * lam) *
          lam ^ u.length :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 ^ (u.length + 1) * A * B * lam ^ (u.length + 1) := by ring

/-- Leibniz bound: if all partials of `f` and `g` up to order `|w|` are bounded by `A` and `B` on
`S`, then `|∂_w (f g)| ≤ 2^|w| A B` there. -/
theorem cnormOn_mul_le_aux_leibniz {S : Set R2} (hS : IsOpen S) :
    ∀ (w : List (Fin 2)) (f g : R2 → ℝ) (A B : ℝ),
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
    (∀ v : List (Fin 2), v.length ≤ w.length → ∀ x ∈ S, |iteratedPartialDeriv v f x| ≤ A) →
    (∀ v : List (Fin 2), v.length ≤ w.length → ∀ x ∈ S, |iteratedPartialDeriv v g x| ≤ B) →
    ∀ x ∈ S, |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤ 2 ^ w.length * A * B := by
  intro w f g A B hf hg hA hB x hx
  have h := abs_iterPartial_mul_le_graded hS (lam := 1) w f g A B hf hg
    (fun v hv y hy ↦ (hA v hv y hy).trans_eq (by rw [one_pow, mul_one]))
    (fun v hv y hy ↦ (hB v hv y hy).trans_eq (by rw [one_pow, mul_one])) x hx
  rwa [one_pow, mul_one] at h

/-- `‖f g‖_{C^n} ≤ 2^n a b` on an open set when `‖f‖_{C^n} ≤ a` and `‖g‖_{C^n} ≤ b`. -/
theorem cnormOn_mul_le {S : Set R2} (hS : IsOpen S) {n : ℕ} {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : Analysis.cnormOn S n f ≤ ENNReal.ofReal a)
    (hgb : Analysis.cnormOn S n g ≤ ENNReal.ofReal b) :
    Analysis.cnormOn S n (fun x ↦ f x * g x) ≤ ENNReal.ofReal (2 ^ n * a * b) := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have key := cnormOn_mul_le_aux_leibniz hS w f g a b hf hg
    (fun v hv y hy ↦ abs_iterPartial_le_of_cnormOn ha hfa v (hv.trans hw) y hy)
    (fun v hv y hy ↦ abs_iterPartial_le_of_cnormOn hb hgb v (hv.trans hw) y hy) x hx
  refine key.trans ?_
  have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hw
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha) hb

/-- The `C^n` norm of a finite sum on an open set is at most the sum of the bounds. -/
theorem cnormOn_sum_le {ι : Type*} {S : Set R2} (hS : IsOpen S) {n : ℕ} (s : Finset ι)
    (f : ι → R2 → ℝ)
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) S) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, Analysis.cnormOn S n (f i) ≤ ENNReal.ofReal (b i)) :
    Analysis.cnormOn S n (fun x ↦ ∑ i ∈ s, f i x) ≤ ENNReal.ofReal (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine Analysis.cnormOn_le_of_forall fun w _ x _ ↦ ?_
    rw [Analysis.iterPartial_zero w]; simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by grind
    rw [hfun, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have ha' : a ∈ insert a s := Finset.mem_insert_self a s
    exact cnormOn_add_le hS (hf a ha') (ContDiffOn.sum fun i hi ↦ hf i (hs i hi)) (hb a ha')
      (Finset.sum_nonneg fun i hi ↦ hb i (hs i hi)) (h a ha')
      (ih (fun i hi ↦ hf i (hs i hi)) (fun i hi ↦ hb i (hs i hi)) (fun i hi ↦ h i (hs i hi)))

/-- `‖∂ⱼ f‖_{C^n} ≤ ‖f‖_{C^{n+1}}`. -/
theorem cnormOn_partialDeriv_le {S : Set R2} (n : ℕ) (f : R2 → ℝ) (j : Fin 2) :
    Analysis.cnormOn S n (∂[j] f) ≤ Analysis.cnormOn S (n + 1) f := by
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  rw [show ∂[j] f = iteratedPartialDeriv [j] f from rfl, ← Analysis.iterPartial_append]
  exact le_iSup₂_of_le (w ++ [j]) (by simp; omega) (le_iSup₂_of_le x hx le_rfl)

/-- A `C^{n+1}` bound from a pointwise bound on `f` and `C^n` bounds on both partials. -/
theorem cnormOn_succ_le {S : Set R2} {n : ℕ} {f : R2 → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ x ∈ S, |f x| ≤ b)
    (hj : ∀ j : Fin 2, Analysis.cnormOn S n (∂[j] f) ≤ ENNReal.ofReal b) :
    Analysis.cnormOn S (n + 1) f ≤ ENNReal.ofReal b := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  rcases List.eq_nil_or_concat w with rfl | ⟨u, j, rfl⟩
  · exact h0 x hx
  · rw [List.concat_eq_append] at hw ⊢
    rw [Analysis.iterPartial_append]
    have hu : u.length ≤ n := by simp at hw; omega
    exact abs_iterPartial_le_of_cnormOn hb (hj j) u hu x hx

/-- A `C^0` bound is the same as a pointwise bound. -/
theorem cnormOn_zero_le_iff {S : Set R2} {f : R2 → ℝ} {b : ℝ} (hb : 0 ≤ b) :
    Analysis.cnormOn S 0 f ≤ ENNReal.ofReal b ↔ ∀ x ∈ S, |f x| ≤ b := by
  constructor
  · intro h x hx
    exact abs_iterPartial_le_of_cnormOn hb h [] le_rfl x hx
  · intro h
    refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    exact h x hx

/-- Every nonempty iterated partial of a constant vanishes. -/
theorem cnormOn_const_le_aux (c : ℝ) : ∀ (i : Fin 2) (w : List (Fin 2)),
    iteratedPartialDeriv (i :: w) (fun _ : R2 ↦ c) = fun _ ↦ 0
  | i, [] => Analysis.partialDeriv_const i c
  | i, j :: w => by
    change PDE.partialDeriv i (iteratedPartialDeriv (j :: w) (fun _ : R2 ↦ c)) = fun _ ↦ 0
    rw [cnormOn_const_le_aux c j w, Analysis.partialDeriv_const]

/-- A constant `c` has `C^n` norm at most `|c|`. -/
theorem cnormOn_const_le (S : Set R2) (n : ℕ) (c : ℝ) :
    Analysis.cnormOn S n (fun _ ↦ c) ≤ ENNReal.ofReal |c| := by
  refine Analysis.cnormOn_le_of_forall fun w _ x _ ↦ ?_
  cases w with
  | nil => exact le_rfl
  | cons i w => rw [cnormOn_const_le_aux c i w]; simp

/-- A function smooth on an open set that contains its support is smooth on the plane. -/
theorem contDiff_of_contDiffOn_of_tsupport {S : Set R2} (hS : IsOpen S) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hsupp : tsupport f ⊆ S) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ S
  · exact hf.contDiffAt (hS.mem_nhds hx)
  · have hx' : x ∉ tsupport f := fun h' ↦ hx (hsupp h')
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    exact contDiffAt_const.congr_of_eventuallyEq hx'

/-- A smooth function `F` of smooth functions `uᵢ` with values in its domain is smooth. -/
theorem localOp_contDiffOn {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω : Set (Fin m → ℝ)}
    (hF : ContDiffOn ℝ ∞ F Ω) {S : Set R2} (u : Fin m → R2 → ℝ) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) S)
    (hΩ' : ∀ x ∈ S, (fun i ↦ u i x) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun x ↦ F (fun i ↦ u i x)) S := by
  have hU : ContDiffOn ℝ ∞ (fun x ↦ fun i ↦ u i x) S := contDiffOn_pi.2 hu
  exact hF.comp hU hΩ'

/-- A smooth function on a compact convex set inside its open domain is bounded and Lipschitz there.
-/
private theorem localOp_bound_aux_zero {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω K : Set (Fin m → ℝ)}
    (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKΩ : K ⊆ Ω) (hF : ContDiffOn ℝ ∞ F Ω) :
    ∃ B₀ L₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ L₀ ∧ (∀ y ∈ K, |F y| ≤ B₀) ∧
      ∀ y ∈ K, ∀ z ∈ K, |F y - F z| ≤ L₀ * ‖y - z‖ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKΩ)
  have hdF : ContinuousOn (fderiv ℝ F) Ω := hF.continuousOn_fderiv_of_isOpen hΩ (by simp)
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (hdF.mono hKΩ)
  refine ⟨max C 0, max C' 0, le_max_right _ _, le_max_right _ _, fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · have := hC y hy
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hdiff : ∀ x ∈ K, DifferentiableAt ℝ F x := fun x hx ↦
      (hF.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (hKΩ hx))
    have := hKc.norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun x hx ↦ (hC' x hx).trans (le_max_left C' 0)) hz hy
    rwa [Real.norm_eq_abs] at this

/-- Each partial derivative of a smooth function on an open set is smooth there. -/
theorem localOp_bound_aux_symb {m : ℕ} {F : (Fin m → ℝ) → ℝ} {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ F y (Pi.single i 1)) Ω :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hF).2.clm_apply contDiffOn_const

/-- A linear functional on `ℝ^m` in the standard basis. -/
private theorem localOp_bound_aux_lin {m : ℕ} (L : (Fin m → ℝ) →L[ℝ] ℝ) (v : Fin m → ℝ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  conv_lhs => rw [← (Pi.basisFun ℝ (Fin m)).sum_repr v]
  simp [map_sum, Pi.basisFun_apply, Pi.basisFun_repr, mul_comm]

/-- The chain rule for `F(u₁, ..., uₘ)`: `∂ⱼ F(u) = ∑ᵢ ∂ᵢF(u) ∂ⱼ uᵢ`. -/
theorem localOp_bound_aux_chain {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) {S : Set R2} (hS : IsOpen S) (u : Fin m → R2 → ℝ)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) S) {x : R2} (hx : x ∈ S)
    (hΩ' : (fun i ↦ u i x) ∈ Ω) (j : Fin 2) :
    ∂[j] (fun x ↦ F (fun i ↦ u i x)) x =
      ∑ i, fderiv ℝ F (fun i ↦ u i x) (Pi.single i 1) * ∂[j] (u i) x := by
  have hFd : DifferentiableAt ℝ F (fun i ↦ u i x) :=
    (hF.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hΩ')
  have hud : ∀ i, DifferentiableAt ℝ (u i) x := fun i ↦
    ((hu i).differentiableOn (by simp)).differentiableAt (hS.mem_nhds hx)
  have hU : DifferentiableAt ℝ (fun x ↦ fun i ↦ u i x) x := differentiableAt_pi.2 hud
  unfold PDE.partialDeriv
  rw [show (fun x ↦ F (fun i ↦ u i x)) = F ∘ (fun x ↦ fun i ↦ u i x) from rfl,
    fderiv_comp x hFd hU, ContinuousLinearMap.comp_apply, fderiv_pi hud, localOp_bound_aux_lin]
  rfl

/-- The partial derivative of a difference is the difference of the partial derivatives, on an open
set. -/
private theorem localOp_bound_aux_pd_sub {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (j : Fin 2) :
    EqOn (∂[j] (fun x ↦ f x - g x)) (fun x ↦ ∂[j] f x - ∂[j] g x)
      S := by
  intro x hx
  have hfd : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hx)
  have hgd : DifferentiableAt ℝ g x :=
    (hg.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hx)
  unfold PDE.partialDeriv
  rw [show (fun x ↦ f x - g x) = f - g from rfl, fderiv_sub hfd hgd]
  rfl

/-- Smooth functions of functions with values in a compact convex set `K`. There are `B` and `L`
such that `F(u)` has `C^n` norm at most `B` when the `uᵢ` have `C^n` norm at most `R`, and
`F(u) - F(v)` has `C^n` norm at most `L d` when `u - v` is bounded by `d`. -/
theorem localOp_bound {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω K : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKΩ : K ⊆ Ω) (hF : ContDiffOn ℝ ∞ F Ω) (n : ℕ) (R : ℝ) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ (S : Set R2), IsOpen S → ∀ (u v : Fin m → R2 → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (u i) S) → (∀ i, ContDiffOn ℝ ∞ (v i) S) →
      (∀ x ∈ S, (fun i ↦ u i x) ∈ K) → (∀ x ∈ S, (fun i ↦ v i x) ∈ K) →
      (∀ i, Analysis.cnormOn S n (u i) ≤ ENNReal.ofReal R) →
      (∀ i, Analysis.cnormOn S n (v i) ≤ ENNReal.ofReal R) →
      Analysis.cnormOn S n (fun x ↦ F (fun i ↦ u i x)) ≤ ENNReal.ofReal B ∧
      ∀ d : ℝ, 0 ≤ d → (∀ i, Analysis.cnormOn S n (fun x ↦ u i x - v i x) ≤ ENNReal.ofReal d) →
        Analysis.cnormOn S n (fun x ↦ F (fun i ↦ u i x) - F (fun i ↦ v i x)) ≤
          ENNReal.ofReal (L * d) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨B₀, L₀, hB₀, hL₀, hbd, hlip⟩ := localOp_bound_aux_zero F hΩ hK hKc hKΩ hF
    refine ⟨B₀, L₀, hB₀, hL₀, fun S _ u v _ _ huK hvK _ _ ↦ ⟨?_, fun d hd hdiff ↦ ?_⟩⟩
    · exact (cnormOn_zero_le_iff hB₀).2 fun x hx ↦ hbd _ (huK x hx)
    · refine (cnormOn_zero_le_iff (mul_nonneg hL₀ hd)).2 fun x hx ↦ ?_
      have hnorm : ‖(fun i ↦ u i x) - (fun i ↦ v i x)‖ ≤ d := by
        refine (pi_norm_le_iff_of_nonneg hd).2 fun i ↦ ?_
        have := (cnormOn_zero_le_iff hd).1 (hdiff i) x hx
        rw [Real.norm_eq_abs]
        exact this
      calc |F (fun i ↦ u i x) - F (fun i ↦ v i x)|
          ≤ L₀ * ‖(fun i ↦ u i x) - (fun i ↦ v i x)‖ := hlip _ (huK x hx) _ (hvK x hx)
        _ ≤ L₀ * d := mul_le_mul_of_nonneg_left hnorm hL₀
  | succ n ih =>
    obtain ⟨B₀, L₀, hB₀, hL₀, hbd, hlip⟩ := localOp_bound_aux_zero F hΩ hK hKc hKΩ hF
    have hFi : ∀ i : Fin m, ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ F y (Pi.single i 1)) Ω :=
      fun i ↦ localOp_bound_aux_symb hΩ hF i
    choose Bf Lf hBf hLf hPf using fun i ↦ ih (fun y ↦ fderiv ℝ F y (Pi.single i 1)) (hFi i)
    have hR' : 0 ≤ max R 0 := le_max_right _ _
    have hRR' : ENNReal.ofReal R ≤ ENNReal.ofReal (max R 0) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine ⟨max B₀ (∑ i, 2 ^ n * Bf i * max R 0),
        max L₀ (∑ i, (2 ^ n * Lf i * max R 0 + 2 ^ n * Bf i)),
      hB₀.trans (le_max_left _ _), hL₀.trans (le_max_left _ _),
        fun S hS u v hu hv huK hvK huR hvR ↦ ?_⟩
    have hBnn : 0 ≤ max B₀ (∑ i, 2 ^ n * Bf i * max R 0) := hB₀.trans (le_max_left _ _)
    have hLnn : 0 ≤ max L₀ (∑ i, (2 ^ n * Lf i * max R 0 + 2 ^ n * Bf i)) :=
      hL₀.trans (le_max_left _ _)
    have huΩ : ∀ x ∈ S, (fun i ↦ u i x) ∈ Ω := fun x hx ↦ hKΩ (huK x hx)
    have hvΩ : ∀ x ∈ S, (fun i ↦ v i x) ∈ Ω := fun x hx ↦ hKΩ (hvK x hx)
    have huRn : ∀ i, Analysis.cnormOn S n (u i) ≤ ENNReal.ofReal R :=
      fun i ↦ (cnormOn_mono_order n.le_succ _).trans (huR i)
    have hvRn : ∀ i, Analysis.cnormOn S n (v i) ≤ ENNReal.ofReal R :=
      fun i ↦ (cnormOn_mono_order n.le_succ _).trans (hvR i)
    have hupd : ∀ i j, Analysis.cnormOn S n (∂[j] (u i)) ≤ ENNReal.ofReal (max R 0) :=
      fun i j ↦ (cnormOn_partialDeriv_le n _ j).trans ((huR i).trans hRR')
    have IHuv := fun i ↦ hPf i S hS u v hu hv huK hvK huRn hvRn
    have IHvu := fun i ↦ hPf i S hS v u hv hu hvK huK hvRn huRn
    have hFu : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ F (fun k ↦ u k x) (Pi.single i 1)) S :=
      fun i ↦ localOp_contDiffOn (fun y ↦ fderiv ℝ F y (Pi.single i 1)) (hFi i) u hu huΩ
    have hFv : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ F (fun k ↦ v k x) (Pi.single i 1)) S :=
      fun i ↦ localOp_contDiffOn (fun y ↦ fderiv ℝ F y (Pi.single i 1)) (hFi i) v hv hvΩ
    have hupd' : ∀ i j, ContDiffOn ℝ ∞ (∂[j] (u i)) S :=
      fun i j ↦ ContDiffOn.partialDeriv (hu i) j hS (by simp)
    have hvpd' : ∀ i j, ContDiffOn ℝ ∞ (∂[j] (v i)) S :=
      fun i j ↦ ContDiffOn.partialDeriv (hv i) j hS (by simp)
    have hFcu : ContDiffOn ℝ ∞ (fun x ↦ F (fun i ↦ u i x)) S := localOp_contDiffOn F hF u hu huΩ
    have hFcv : ContDiffOn ℝ ∞ (fun x ↦ F (fun i ↦ v i x)) S := localOp_contDiffOn F hF v hv hvΩ
    constructor
    · apply cnormOn_succ_le hBnn
      · intro x hx
        exact (hbd _ (huK x hx)).trans (le_max_left _ _)
      · intro j
        have heq : EqOn (∂[j] (fun x ↦ F (fun i ↦ u i x)))
            (fun x ↦ ∑ i, fderiv ℝ F (fun k ↦ u k x) (Pi.single i 1) * ∂[j] (u i) x) S :=
          fun x hx ↦ localOp_bound_aux_chain F hΩ hF hS u hu hx (huΩ x hx) j
        rw [cnormOn_congr hS heq]
        refine (cnormOn_sum_le hS Finset.univ
          (fun i x ↦ fderiv ℝ F (fun k ↦ u k x) (Pi.single i 1) * ∂[j] (u i) x)
          (fun i _ ↦ (hFu i).mul (hupd' i j)) (fun i ↦ 2 ^ n * Bf i * max R 0) (fun i _ ↦ by
            have := hBf i; positivity)
          (fun i _ ↦ cnormOn_mul_le hS (hFu i) (hupd' i j) (hBf i) hR'
                (IHuv i).1 (hupd i j))).trans ?_
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · intro d hd hdiff
      have hdiffn : ∀ i, Analysis.cnormOn S n (fun x ↦ u i x - v i x) ≤ ENNReal.ofReal d :=
        fun i ↦ (cnormOn_mono_order n.le_succ _).trans (hdiff i)
      have hdpd : ∀ i j, Analysis.cnormOn S n (fun x ↦ ∂[j] (u i) x - ∂[j] (v i) x)
          ≤ ENNReal.ofReal d := by
        intro i j
        rw [← cnormOn_congr hS (localOp_bound_aux_pd_sub hS (hu i) (hv i) j)]
        exact (cnormOn_partialDeriv_le n _ j).trans (hdiff i)
      apply cnormOn_succ_le (mul_nonneg hLnn hd)
      · intro x hx
        have hnorm : ‖(fun i ↦ u i x) - (fun i ↦ v i x)‖ ≤ d := by
          refine (pi_norm_le_iff_of_nonneg hd).2 fun i ↦ ?_
          have := abs_iterPartial_le_of_cnormOn hd (hdiff i) [] (by simp) x hx
          rw [Real.norm_eq_abs]
          exact this
        calc |F (fun i ↦ u i x) - F (fun i ↦ v i x)|
            ≤ L₀ * ‖(fun i ↦ u i x) - (fun i ↦ v i x)‖ := hlip _ (huK x hx) _ (hvK x hx)
          _ ≤ L₀ * d := mul_le_mul_of_nonneg_left hnorm hL₀
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hd
      · intro j
        have heq : EqOn (∂[j] (fun x ↦ F (fun i ↦ u i x) - F (fun i ↦ v i x)))
            (fun x ↦ ∑ i, ((fderiv ℝ F (fun k ↦ u k x) (Pi.single i 1) -
                fderiv ℝ F (fun k ↦ v k x) (Pi.single i 1)) * ∂[j] (u i) x +
              fderiv ℝ F (fun k ↦ v k x) (Pi.single i 1) *
                (∂[j] (u i) x - ∂[j] (v i) x))) S := by
          intro x hx
          rw [localOp_bound_aux_pd_sub hS hFcu hFcv j hx]
          change ∂[j] (fun x ↦ F (fun i ↦ u i x)) x -
              ∂[j] (fun x ↦ F (fun i ↦ v i x)) x = _
          rw [localOp_bound_aux_chain F hΩ hF hS u hu hx (huΩ x hx) j,
            localOp_bound_aux_chain F hΩ hF hS v hv hx (hvΩ x hx) j, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [cnormOn_congr hS heq]
        refine (cnormOn_sum_le hS Finset.univ _
          (fun i _ ↦ (((hFu i).sub (hFv i)).mul (hupd' i j)).add
            ((hFv i).mul ((hupd' i j).sub (hvpd' i j))))
          (fun i ↦ 2 ^ n * (Lf i * d) * max R 0 + 2 ^ n * Bf i * d) (fun i _ ↦ by
            have := hBf i; have := hLf i; positivity)
          (fun i _ ↦ cnormOn_add_le hS (((hFu i).sub (hFv i)).mul (hupd' i j))
            ((hFv i).mul ((hupd' i j).sub (hvpd' i j)))
            (by have := hLf i; positivity) (by have := hBf i; positivity)
            (cnormOn_mul_le hS ((hFu i).sub (hFv i)) (hupd' i j) (mul_nonneg (hLf i) hd) hR'
              ((IHuv i).2 d hd hdiffn) (hupd i j))
            (cnormOn_mul_le hS (hFv i) ((hupd' i j).sub (hvpd' i j)) (hBf i) hd
                (IHvu i).1 (hdpd i j)))).trans
          ?_
        apply ENNReal.ofReal_le_ofReal
        calc ∑ i, (2 ^ n * (Lf i * d) * max R 0 + 2 ^ n * Bf i * d)
            = (∑ i, (2 ^ n * Lf i * max R 0 + 2 ^ n * Bf i)) * d := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hd

section Closure

variable {α : Type*} [TopologicalSpace α]

/-- On an open set, a partial derivative of a continuous family of smooth functions is such a
family. -/
theorem smoothFam_localOp_aux_pd {P : Set α} {S : Set R2} (hS : IsOpen S) {f : α → R2 → ℝ}
    (h : SmoothFam P S f) (j : Fin 2) : SmoothFam P S (fun p x ↦ ∂[j] (f p) x) := by
  refine ⟨fun p hp ↦ ContDiffOn.partialDeriv (h.smooth p hp) j hS (by simp), fun w ↦ ?_⟩
  have := h.joint (w ++ [j])
  simpa only [Analysis.iterPartial_append, iteratedPartialDeriv_word] using this

/-- The joint continuity clause of `smoothFam_localOp`, for any word of partial derivatives. -/
private theorem smoothFam_localOp_aux_joint {P : Set α} {S : Set R2} (hS : IsOpen S)
    (w : List (Fin 2)) :
    ∀ {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω : Set (Fin m → ℝ)}, IsOpen Ω → ContDiffOn ℝ ∞ F Ω →
      ∀ (u : Fin m → α → R2 → ℝ), (∀ i, SmoothFam P S (u i)) →
      (∀ p ∈ P, ∀ x ∈ S, (fun i ↦ u i p x) ∈ Ω) →
      ContinuousOn (fun q : α × R2 ↦
        iteratedPartialDeriv w (fun x ↦ F (fun i ↦ u i q.1 x)) q.2) (P ×ˢ S) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro m F Ω _ hF u hu hΩ'
    have hU : ContinuousOn (fun q : α × R2 ↦ fun i ↦ u i q.1 q.2) (P ×ˢ S) :=
      continuousOn_pi.2 fun i ↦ (hu i).joint []
    exact hF.continuousOn.comp hU fun q hq ↦ hΩ' q.1 hq.1 q.2 hq.2
  | append_singleton w j ih =>
    intro m F Ω hΩ hF u hu hΩ'
    have hπ : Continuous fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k) := by fun_prop
    have hπs : ContDiff ℝ ∞ fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k) :=
      contDiff_pi.2 fun k ↦ contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.castAdd m k)
    have hΩ'open : IsOpen ((fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k)) ⁻¹' Ω) :=
      hΩ.preimage hπ
    have hGs : ContDiffOn ℝ ∞ (fun z : Fin (m + m) → ℝ ↦
        ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k)) (Pi.single i 1) * z (Fin.natAdd m i))
        ((fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k)) ⁻¹' Ω) := by
      apply ContDiffOn.sum
      intro i _
      exact ((localOp_bound_aux_symb hΩ hF i).comp hπs.contDiffOn (fun z hz ↦ hz)).mul
        (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.natAdd m i)).contDiffOn
    have hUfam :
        ∀ k,
        SmoothFam P S ((Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α →
          R2 → ℝ) k) := by
      intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [Fin.addCases_left]
        exact hu i
      · simp only [Fin.addCases_right]
        exact smoothFam_localOp_aux_pd hS (hu i) j
    have hUΩ : ∀ p ∈ P, ∀ x ∈ S,
        (fun k ↦ (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ) k p x) ∈
        ((fun z : Fin (m + m) → ℝ ↦ fun k ↦ z (Fin.castAdd m k)) ⁻¹' Ω) := by
      intro p hp x hx
      change (fun k ↦ (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ)
          (Fin.castAdd m k) p x) ∈ Ω
      simp only [Fin.addCases_left]
      exact hΩ' p hp x hx
    have key := ih (fun z : Fin (m + m) → ℝ ↦
        ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k)) (Pi.single i 1) * z (Fin.natAdd m i))
        hΩ'open hGs (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ)
        hUfam hUΩ
    refine key.congr fun q hq ↦ ?_
    change iteratedPartialDeriv (w ++ [j]) (fun x ↦ F (fun i ↦ u i q.1 x)) q.2 =
      iteratedPartialDeriv w (fun x ↦
        (fun z : Fin (m + m) → ℝ ↦
          ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k))
          (Pi.single i 1) * z (Fin.natAdd m i)) (fun k ↦
          (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ) k q.1 x)) q.2
    rw [Analysis.iterPartial_append]
    apply iterPartial_congr hS _ w hq.2
    intro x hx
    change ∂[j] (fun x ↦ F (fun i ↦ u i q.1 x)) x =
        (fun z : Fin (m + m) → ℝ ↦
          ∑ i : Fin m, fderiv ℝ F (fun k ↦ z (Fin.castAdd m k))
          (Pi.single i 1) * z (Fin.natAdd m i)) (fun k ↦
          (Fin.addCases u (fun i p x ↦ ∂[j] (u i p) x) : Fin (m + m) → α → R2 → ℝ) k q.1 x)
    rw [localOp_bound_aux_chain F hΩ hF hS (fun i ↦ u i q.1) (fun i ↦ (hu i).smooth q.1 hq.1) hx
      (hΩ' q.1 hq.1 x hx) j]
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- A smooth function of continuous families of smooth functions on an open set is such a family. -/
theorem smoothFam_localOp {m : ℕ} (F : (Fin m → ℝ) → ℝ) {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) {P : Set α} {S : Set R2} (hS : IsOpen S) (u : Fin m → α → R2 → ℝ)
    (hu : ∀ i, SmoothFam P S (u i)) (hΩ' : ∀ p ∈ P, ∀ x ∈ S, (fun i ↦ u i p x) ∈ Ω) :
    SmoothFam P S (fun p x ↦ F (fun i ↦ u i p x)) := by
  refine ⟨fun p hp ↦ localOp_contDiffOn F hF (fun i ↦ u i p)
      (fun i ↦ (hu i).smooth p hp) (hΩ' p hp),
    fun w ↦ ?_⟩
  exact smoothFam_localOp_aux_joint hS w F hΩ hF u hu hΩ'

/-- A continuous family of smooth functions restricts to smaller sets of parameters and points. -/
theorem SmoothFam.mono {P P' : Set α} {S S' : Set R2} {f : α → R2 → ℝ}
    (h : SmoothFam P S f) (hP : P' ⊆ P)
    (hS : S' ⊆ S) : SmoothFam P' S' f := by
  exact ⟨fun p hp ↦ (h.smooth p (hP hp)).mono hS, fun w ↦ (h.joint w).mono (prod_mono hP hS)⟩

/-- Reparametrising a continuous family of smooth functions by a continuous map gives such a family.
-/
theorem SmoothFam.comp_param {β : Type*} [TopologicalSpace β] {P : Set α} {Q : Set β} {S : Set R2}
    {f : α → R2 → ℝ} (h : SmoothFam P S f) (φ : β → α) (hφ : ContinuousOn φ Q)
    (hPQ : MapsTo φ Q P) :
    SmoothFam Q S (fun q x ↦ f (φ q) x) := by
  refine ⟨fun q hq ↦ h.smooth (φ q) (hPQ hq), fun w ↦ ?_⟩
  have hmap : ContinuousOn (fun z : β × R2 ↦ (φ z.1, z.2)) (Q ×ˢ S) :=
    (hφ.comp continuousOn_fst fun _ ↦ And.left).prodMk continuousOn_snd
  exact (h.joint w).comp hmap fun z hz ↦ ⟨hPQ hz.1, hz.2⟩

/-- At a fixed point each iterated partial of the family is continuous in the parameter. -/
theorem SmoothFam.continuousOn_eval {P : Set α} {S : Set R2} {f : α → R2 → ℝ} (h : SmoothFam P S f)
    (w : List (Fin 2)) {x : R2} (hx : x ∈ S) :
      ContinuousOn (fun p ↦ iteratedPartialDeriv w (f p) x) P := by
  have hmap : ContinuousOn (fun p : α ↦ (p, x)) P := continuousOn_id.prodMk continuousOn_const
  exact (h.joint w).comp hmap fun p hp ↦ ⟨hp, hx⟩

/-- A continuous function of the parameter alone is a continuous family of smooth functions. -/
theorem smoothFam_const {P : Set α} (S : Set R2) {c : α → ℝ} (hc : ContinuousOn c P) :
    SmoothFam P S (fun p _ ↦ c p) := by
  refine ⟨fun p _ ↦ contDiffOn_const, fun w ↦ ?_⟩
  cases w with
  | nil => exact hc.comp continuousOn_fst fun q hq ↦ hq.1
  | cons i w =>
    simp only [cnormOn_const_le_aux]
    exact continuousOn_const

/-- A single smooth function is a continuous family of smooth functions. -/
theorem smoothFam_fixed (P : Set α) (S : Set R2) {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    SmoothFam P S (fun _ x ↦ g x) := by
  exact ⟨fun _ _ ↦ hg.contDiffOn, fun w ↦
    (contDiff_top_iteratedPartialDeriv hg w).continuous.comp_continuousOn continuousOn_snd⟩

/-- A coordinate function `x ↦ xᵢ` is a continuous family of smooth functions. -/
theorem smoothFam_coord (P : Set α) (S : Set R2) (i : Fin 2) : SmoothFam P S (fun _ x ↦ x i) := by
  exact smoothFam_fixed P S (Analysis.contDiff_coord i)

/-- The sum of two continuous families of smooth functions on an open set is such a family. -/
theorem smoothFam_add {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFam P S f)
    (hg : SmoothFam P S g) : SmoothFam P S (fun p x ↦ f p x + g p x) := by
  refine ⟨fun p hp ↦ (hf.smooth p hp).add (hg.smooth p hp), fun w ↦ ?_⟩
  exact ((hf.joint w).add (hg.joint w)).congr fun q hq ↦
    cnormOn_add_le_aux_eq hS (hf.smooth q.1 hq.1) (hg.smooth q.1 hq.1) w hq.2

/-- The difference of two continuous families of smooth functions on an open set is such a family.
-/
theorem smoothFam_sub {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFam P S f)
    (hg : SmoothFam P S g) : SmoothFam P S (fun p x ↦ f p x - g p x) := by
  refine ⟨fun p hp ↦ (hf.smooth p hp).sub (hg.smooth p hp), fun w ↦ ?_⟩
  exact ((hf.joint w).sub (hg.joint w)).congr fun q hq ↦
    cnormOn_sub_le_aux_eq hS (hf.smooth q.1 hq.1) (hg.smooth q.1 hq.1) w hq.2

/-- The product of two continuous families of smooth functions on an open set is such a family. -/
theorem smoothFam_mul {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFam P S f)
    (hg : SmoothFam P S g) : SmoothFam P S (fun p x ↦ f p x * g p x) := by
  have hu : ∀ i : Fin 2, SmoothFam P S ((![f, g] : Fin 2 → α → R2 → ℝ) i) :=
    Fin.forall_fin_two.2 ⟨by simpa using hf, by simpa using hg⟩
  have key := smoothFam_localOp (fun y : Fin 2 → ℝ ↦ y 0 * y 1) isOpen_univ
    (((contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 2)).mul
      (contDiff_apply ℝ (fun _ ↦ ℝ) (1 : Fin 2))).contDiffOn) hS
    (![f, g] : Fin 2 → α → R2 → ℝ) hu (fun _ _ _ _ ↦ mem_univ _)
  simpa using key

/-- A finite sum of continuous families of smooth functions on an open set is such a family. -/
theorem smoothFam_sum {ι : Type*} {P : Set α} {S : Set R2} (hS : IsOpen S) (s : Finset ι)
    (f : ι → α → R2 → ℝ)
    (hf : ∀ i ∈ s, SmoothFam P S (f i)) : SmoothFam P S (fun p x ↦ ∑ i ∈ s, f i p x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact smoothFam_const S continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact smoothFam_add hS (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Composing a continuous family of smooth functions with a smooth `φ : ℝ → ℝ` gives such a family.
-/
theorem smoothFam_comp_smooth {P : Set α} {S : Set R2} (hS : IsOpen S) {f : α → R2 → ℝ}
    (hf : SmoothFam P S f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : SmoothFam P S (fun p x ↦ φ (f p x)) := by
  have hu : ∀ i : Fin 1, SmoothFam P S ((![f] : Fin 1 → α → R2 → ℝ) i) := by
    intro i
    fin_cases i
    simpa using hf
  have key := smoothFam_localOp (fun y : Fin 1 → ℝ ↦ φ (y 0)) isOpen_univ
    ((hφ.comp (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1))).contDiffOn) hS
    (![f] : Fin 1 → α → R2 → ℝ) hu (fun _ _ _ _ ↦ mem_univ _)
  simpa using key

/-- The quotient of two continuous families of smooth functions on an open set is such a family
where the denominator does not vanish. -/
theorem smoothFam_div {P : Set α} {S : Set R2} (hS : IsOpen S) {f g : α → R2 → ℝ}
    (hf : SmoothFam P S f)
    (hg : SmoothFam P S g) (hg0 : ∀ p ∈ P, ∀ x ∈ S, g p x ≠ 0) :
      SmoothFam P S (fun p x ↦ f p x / g p x) := by
  have hu : ∀ i : Fin 2, SmoothFam P S ((![f, g] : Fin 2 → α → R2 → ℝ) i) :=
    Fin.forall_fin_two.2 ⟨by simpa using hf, by simpa using hg⟩
  have hΩ : IsOpen {y : Fin 2 → ℝ | y 1 ≠ 0} := isOpen_ne_fun (continuous_apply 1) continuous_const
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 0 / y 1) {y : Fin 2 → ℝ | y 1 ≠ 0} :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 2)).contDiffOn.div
      (contDiff_apply ℝ (fun _ ↦ ℝ) (1 : Fin 2)).contDiffOn fun y hy ↦ hy
  have key := smoothFam_localOp (fun y : Fin 2 → ℝ ↦ y 0 / y 1) hΩ hF hS
    (![f, g] : Fin 2 → α → R2 → ℝ) hu (fun p hp x hx ↦ by simpa using hg0 p hp x hx)
  simpa using key

end Closure

/-- Over a compact parameter set, a continuous family of smooth functions has uniformly bounded
`C^n` norm on any set whose compact closure lies in the domain. -/
theorem SmoothFam.exists_cnormOn_le {α : Type*} [TopologicalSpace α] {P : Set α} {S S' : Set R2}
    {f : α → R2 → ℝ} (h : SmoothFam P S f) (hP : IsCompact P) (hS' : IsCompact (closure S'))
    (hSS' : closure S' ⊆ S) (n : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ P, Analysis.cnormOn S' n (f p) ≤ ENNReal.ofReal b := by
  have hK : IsCompact (P ×ˢ closure S') := hP.prod hS'
  have hbd : ∀ w : List (Fin 2), ∃ C : ℝ, ∀ z ∈ P ×ˢ closure S',
      ‖iteratedPartialDeriv w (f z.1) z.2‖ ≤ C :=
    fun w ↦ hK.exists_bound_of_continuousOn ((h.joint w).mono (prod_mono subset_rfl hSS'))
  choose C hC using hbd
  obtain ⟨T, hT⟩ : ∃ T : Finset (List (Fin 2)), ∀ w : List (Fin 2), w.length ≤ n → w ∈ T :=
    ⟨(List.finite_length_le (Fin 2) n).toFinset, fun w hw ↦ by simpa using hw⟩
  refine ⟨∑ w ∈ T, |C w|, Finset.sum_nonneg fun w _ ↦ abs_nonneg _, fun p hp ↦ ?_⟩
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have h1 := hC w (p, x) ⟨hp, subset_closure hx⟩
  rw [Real.norm_eq_abs] at h1
  exact (h1.trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun w ↦ |C w|) (fun w _ ↦ abs_nonneg _) (hT w hw))

/-- A function that vanishes outside the ball of radius `ρ` has support in the closed ball. -/
theorem tsupport_subset_of_vanish {g : R2 → ℝ} {ρ : ℝ} (h : ∀ x, ρ < ‖x‖ → g x = 0) :
    tsupport g ⊆ closedBall (0 : R2) ρ := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  exact not_lt.1 fun h' ↦ hx (h x h')

/-- A continuous family of smooth functions on the ball of radius `r₀` that vanishes outside the
smaller radius `ρ` is such a family on the whole plane. -/
theorem smoothFam_univ_of_vanish {α : Type*} [TopologicalSpace α] {P : Set α}
    {ρ r₀ : ℝ} (hρ : ρ < r₀)
    {g : α → R2 → ℝ} (h : SmoothFam P (ball (0 : R2) r₀) g)
    (hz : ∀ p ∈ P, ∀ x, ρ < ‖x‖ → g p x = 0) :
    SmoothFam P univ g := by
  have hsub : ∀ p ∈ P, tsupport (g p) ⊆ ball (0 : R2) r₀ := fun p hp ↦
    (tsupport_subset_of_vanish (hz p hp)).trans (closedBall_subset_ball hρ)
  have hU : IsOpen {y : R2 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hzero : ∀ p ∈ P, ∀ w : List (Fin 2), ∀ y : R2, ρ < ‖y‖ →
      iteratedPartialDeriv w (g p) y = 0 := by
    intro p hp w y hy
    have hEq : EqOn (g p) (fun _ ↦ (0 : ℝ)) {y : R2 | ρ < ‖y‖} := fun z hz' ↦ hz p hp z hz'
    rw [iterPartial_congr hU hEq w hy, Analysis.iterPartial_zero w]
  refine ⟨fun p hp ↦
      (contDiff_of_contDiffOn_of_tsupport isOpen_ball (h.smooth p hp) (hsub p hp)).contDiffOn,
    fun w ↦ ?_⟩
  intro q hq
  rcases lt_or_ge ‖q.2‖ r₀ with hin | hout
  · have hq' : q ∈ P ×ˢ ball (0 : R2) r₀ := ⟨hq.1, mem_ball_zero_iff.2 hin⟩
    have hmem : P ×ˢ ball (0 : R2) r₀ ∈ 𝓝[P ×ˢ univ] q := by
      have h1 : (univ : Set α) ×ˢ ball (0 : R2) r₀ ∈ 𝓝 q :=
        prod_mem_nhds univ_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hin))
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ h1) fun z hz ↦ ⟨hz.1.1, hz.2.2⟩
    exact ((h.joint w) q hq').mono_of_mem_nhdsWithin hmem
  · have hx : ρ < ‖q.2‖ := hρ.trans_le hout
    have hmem : P ×ˢ {y : R2 | ρ < ‖y‖} ∈ 𝓝[P ×ˢ univ] q := by
      have h1 : (univ : Set α) ×ˢ {y : R2 | ρ < ‖y‖} ∈ 𝓝 q :=
        prod_mem_nhds univ_mem (hU.mem_nhds hx)
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ h1) fun z hz ↦ ⟨hz.1.1, hz.2.2⟩
    have hev : (fun z : α × R2 ↦ iteratedPartialDeriv w (g z.1) z.2) =ᶠ[𝓝[P ×ˢ univ] q] fun _ ↦ 0 :=
      Filter.eventually_of_mem hmem fun z hz ↦ hzero z.1 hz.1 w z.2 hz.2
    exact (continuousWithinAt_const.congr_of_eventuallyEq hev (hzero q.1 hq.1 w q.2 hx))

/-- For a function that vanishes outside the ball of radius `ρ < r₀`, the `C^n` norm on the plane
equals the `C^n` norm on the ball of radius `r₀`. -/
theorem cnorm_eq_cnormOn_ball_of_vanish {g : R2 → ℝ} {ρ r₀ : ℝ} (hρ : ρ < r₀)
    (h : ∀ x, ρ < ‖x‖ → g x = 0)
    (n : ℕ) : Analysis.cnorm n g = Analysis.cnormOn (ball (0 : R2) r₀) n g := by
  have hU : IsOpen {y : R2 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hEq : EqOn g (fun _ ↦ (0 : ℝ)) {y : R2 | ρ < ‖y‖} := fun z hz ↦ h z hz
  refine le_antisymm ?_ ((Analysis.cnormOn_mono_set (subset_univ _) n g).trans
      (Analysis.cnormOn_univ n g).le)
  unfold Analysis.cnorm Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  by_cases hx : x ∈ ball (0 : R2) r₀
  · exact le_iSup₂_of_le w hw (le_iSup₂_of_le x hx le_rfl)
  · have hx' : ρ < ‖x‖ := hρ.trans_le (not_lt.1 fun h' ↦ hx (mem_ball_zero_iff.2 h'))
    rw [iterPartial_congr hU hEq w hx', Analysis.iterPartial_zero w, nnNorm_zero, ENNReal.coe_zero]
    exact bot_le

/-- A function vanishing outside the ball of radius `R` has partial derivatives vanishing there
too. -/
theorem pd_eq_zero_of_vanish {F : R2 → ℝ} {R : ℝ} (hF : ∀ x : R2, R < ‖x‖ → F x = 0) (i : Fin 2) :
    ∀ x : R2, R < ‖x‖ → pd i F x = 0 := by
  intro x hx
  have hnot : x ∉ tsupport F := by
    intro hmem
    have h := tsupport_subset_of_vanish hF hmem
    rw [mem_closedBall, dist_zero_right] at h
    linarith
  change fderiv ℝ F x (e i) = 0
  rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]

end Evolution
end BoussinesqBlowup
