/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Data.Set.Finite.List

public import BoussinesqBlowup.Analysis.Basic
import PDE.FDeriv.PartialDeriv.Support.Iterated
import PDE.Analysis.Calculus.PowerBounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Calculus toolkit of the Cm24 library

Working rules for the `C^j` norms and the planar partial derivatives of the Cm24 library. `cn` is
the `C^j` norm as a real number, finite for `C^j` functions with compact support
(`cnorm_lt_top`), and it is monotone in `j`, subadditive and submultiplicative up to `2^j`
(`cn_add_le`, `cn_mul_le`). The partial derivative rules for sums, constant multiples, products
and powers are LeanPDE's, stated between functions for `∂[i]` on the plane. Mixed partials of the
monomials `monom p q = x₀^p x₁^q` are computed exactly, iterated partials may be reordered for
`C^k` functions (`iterPartial_eq_mixedPartial`), and the derivatives of an odd function alternate
between odd and even (`iterPartial_parity`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

/-- The `C^j` norm `cnorm j g` as a real number, zero when the norm is infinite. -/
@[expose] def cn (j : ℕ) (g : ℝ^2 → ℝ) : ℝ := (cnorm j g).toReal

/-- A planar function is even when `f (-x) = f x` for every `x`. -/
@[expose] def IsEven (f : ℝ^2 → ℝ) : Prop := ∀ x, f (-x) = f x

/-- An iterated partial derivative along `w` of a `C^n` function is `C^m` when `|w| + m ≤ n`. -/
theorem cnorm_lt_top_aux2 {g : ℝ^2 → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) :
    ∀ (w : List (Fin 2)) (m : ℕ), w.length + m ≤ n → ContDiff ℝ m (iteratedPartialDeriv w g) :=
  fun w m h ↦ (contDiff_iteratedPartialDeriv_of_le hg w (by omega)).of_le
    (by exact_mod_cast (by omega))

/-- A `C^j` function with compact support has finite `C^j` norm. -/
theorem cnorm_lt_top {j : ℕ} {g : ℝ^2 → ℝ} (hg : ContDiff ℝ j g) (hc : HasCompactSupport g) :
    cnorm j g < ⊤ := by
  have hb : ∀ w : List (Fin 2), w.length ≤ j →
      (⨆ x : ℝ^2, (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)) < ⊤ := by
    intro w hw
    have hcont : Continuous (iteratedPartialDeriv w g) :=
      (cnorm_lt_top_aux2 hg w 0 (by simpa using hw)).continuous
    obtain ⟨C, hC⟩ :=
      hcont.bounded_above_of_compact_support (HasCompactSupport.iteratedPartialDeriv hc w)
    refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    calc (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖iteratedPartialDeriv w g x‖ :=
          (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC x)
  have hS := List.finite_length_le (Fin 2) j
  unfold cnorm
  refine lt_of_le_of_lt (iSup₂_le fun w hw ↦ ?_)
    (ENNReal.sum_lt_top.mpr fun w hw ↦ hb w (by simpa using hw) :
      ∑ w ∈ hS.toFinset, (⨆ x : ℝ^2, (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)) < ⊤)
  exact Finset.single_le_sum (f := fun w ↦ ⨆ x : ℝ^2, (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞))
    (fun _ _ ↦ zero_le) (hS.mem_toFinset.mpr hw)

/-- Each iterated partial of order at most `j` is bounded by the real `C^j` norm, when that norm is
finite. -/
theorem abs_iterPartial_le_cn {j : ℕ} {g : ℝ^2 → ℝ} (h : cnorm j g ≠ ⊤) (w : List (Fin 2))
    (hw : w.length ≤ j) (x : ℝ^2) : |iteratedPartialDeriv w g x| ≤ cn j g := by
  have h1 : (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ cnorm j g :=
    le_iSup_of_le w (le_iSup_of_le hw
      (le_iSup (fun y : ℝ^2 ↦ (‖iteratedPartialDeriv w g y‖₊ : ℝ≥0∞)) x))
  simpa [cn, Real.norm_eq_abs] using ENNReal.toReal_mono h h1

/-- A common bound `r ≥ 0` on every iterated partial of order at most `j` bounds the real `C^j`
norm. -/
theorem cn_le_of_forall_le {j : ℕ} {g : ℝ^2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : List (Fin 2), w.length ≤ j → ∀ x, |iteratedPartialDeriv w g x| ≤ r) :
      cn j g ≤ r := by
  unfold cn cnorm
  refine ENNReal.toReal_le_of_le_ofReal hr (iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_)
  calc (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) =
        ENNReal.ofReal ‖iteratedPartialDeriv w g x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).le.trans (h w hw x))

/-- The real `C^j` norm is nonnegative. -/
theorem cn_nonneg (j : ℕ) (g : ℝ^2 → ℝ) : 0 ≤ cn j g := by cas

/-- The real `C^j` norm is monotone in `j` for a function whose `C^j` norm is finite. -/
theorem cn_mono {i j : ℕ} (hij : i ≤ j) {g : ℝ^2 → ℝ} (h : cnorm j g ≠ ⊤) : cn i g ≤ cn j g := by
  unfold cn cnorm at *
  exact ENNReal.toReal_mono h
    (iSup₂_le fun w hw ↦ le_iSup_of_le w (le_iSup_of_le (hw.trans hij) le_rfl))

/-- Iterated partials of order at most `n` are additive on `C^n` functions. -/
theorem iterPartial_add {f g : ℝ^2 → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ∀ w : List (Fin 2), w.length ≤ n → iteratedPartialDeriv w (fun x ↦ f x + g x) =
      fun x ↦ iteratedPartialDeriv w f x + iteratedPartialDeriv w g x :=
  fun w hw ↦ iteratedPartialDeriv_add_of_contDiff w (hf.of_le (by exact_mod_cast hw))
    (hg.of_le (by exact_mod_cast hw))

/-- Iterated partial derivatives commute with negation. -/
theorem iteratedPartialDeriv_neg (f : ℝ^2 → ℝ) :
    ∀ w : List (Fin 2),
      iteratedPartialDeriv w (fun x ↦ -f x) = fun x ↦ -iteratedPartialDeriv w f x
  | [] => rfl
  | i :: w => by
    funext x
    change ∂[i] (iteratedPartialDeriv w (fun x ↦ -f x)) x = -∂[i] (iteratedPartialDeriv w f) x
    rw [iteratedPartialDeriv_neg f w]
    exact partialDeriv_neg

/-- The real `C^j` norm is subadditive on `C^j` functions with finite norm. -/
theorem cn_add_le {j : ℕ} {f g : ℝ^2 → ℝ} (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (hf' : cnorm j f ≠ ⊤) (hg' : cnorm j g ≠ ⊤) :
    cn j (fun x ↦ f x + g x) ≤ cn j f + cn j g := by
  refine cn_le_of_forall_le (add_nonneg (cn_nonneg j f) (cn_nonneg j g)) fun w hw x ↦ ?_
  rw [iterPartial_add hf hg w hw]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_iterPartial_le_cn hf' w hw x) (abs_iterPartial_le_cn hg' w hw x))

/-- Iterated partials commute with multiplication by a constant. -/
theorem iterPartial_const_mul (c : ℝ) (f : ℝ^2 → ℝ) (w : List (Fin 2)) :
    iteratedPartialDeriv w (fun x ↦ c * f x) = fun x ↦ c * iteratedPartialDeriv w f x :=
  iteratedPartialDeriv_const_smul c w f

/-- Iterated partials of smooth functions are linear: `∂^w (c f + d g) = c ∂^w f + d ∂^w g`. -/
theorem iterPartial_comb (f g : ℝ^2 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c d : ℝ)
    (w : List (Fin 2)) (x : ℝ^2) :
    iteratedPartialDeriv w (fun y ↦ c * f y + d * g y) x = c * iteratedPartialDeriv w f x +
      d * iteratedPartialDeriv w g x := by
  rw [iterPartial_add (contDiff_infty.mp (contDiff_const.mul hf) _)
      (contDiff_infty.mp (contDiff_const.mul hg) _) w
    le_rfl]
  change iteratedPartialDeriv w (fun y ↦ c * f y) x + iteratedPartialDeriv w (fun y ↦ d * g y) x = _
  rw [iterPartial_const_mul c f w, iterPartial_const_mul d g w]

/-- The real `C^j` norm is absolutely homogeneous: `cn j (a g) = |a| cn j g`. -/
theorem cn_smul {j : ℕ} {g : ℝ^2 → ℝ} (a : ℝ) :
    cn j (fun x ↦ a * g x) = |a| * cn j g := by
  unfold cn cnorm
  simp_rw [iterPartial_const_mul a]
  have h : ∀ (w : List (Fin 2)) (x : ℝ^2),
      (‖a * iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) = ‖a‖₊ * ‖iteratedPartialDeriv w g x‖₊ := by
    norm_num
  simp_rw [h, ← ENNReal.mul_iSup, ENNReal.toReal_mul]
  simp

/-- An iterated partial along a concatenated word `u ++ v` differentiates along `v` first and then
along `u`. -/
lemma iterPartial_append (u v : List (Fin 2)) (g : ℝ^2 → ℝ) :
    iteratedPartialDeriv (u ++ v) g = iteratedPartialDeriv u (iteratedPartialDeriv v g) :=
  funext (iteratedPartialDeriv_append u v g)

/-- The Leibniz bound behind `cn_mul_le`: if the partials of `f` and `g` of order at most `|w|` are
bounded by `A` and `B`, the iterated partial of `f g` along `w` is at most `2^|w| A B`. -/
lemma leibniz_bound_aux6 : ∀ (w : List (Fin 2)) (f g : ℝ^2 → ℝ) (A B : ℝ),
    ContDiff ℝ w.length f → ContDiff ℝ w.length g →
    (∀ v : List (Fin 2), v.length ≤ w.length → ∀ x, |iteratedPartialDeriv v f x| ≤ A) →
    (∀ v : List (Fin 2), v.length ≤ w.length → ∀ x, |iteratedPartialDeriv v g x| ≤ B) →
    ∀ x, |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤ 2 ^ w.length * A * B := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro f g A B _ _ hA hB x
      have h1 := hA [] le_rfl x
      have h2 := hB [] le_rfl x
      change |f x| ≤ A at h1
      change |g x| ≤ B at h2
      change |f x * g x| ≤ 2 ^ 0 * A * B
      rw [pow_zero, one_mul, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  | append_singleton u i ih =>
      intro f g A B hf hg hA hB x
      simp only [List.length_append, List.length_singleton] at hf hg hA hB ⊢
      have hf1 : ContDiff ℝ u.length (∂[i] f) := contDiff_partialDeriv_of_succ (i := i) hf
      have hg1 : ContDiff ℝ u.length (∂[i] g) := contDiff_partialDeriv_of_succ (i := i) hg
      have hf0 : ContDiff ℝ u.length f := hf.of_le (by exact_mod_cast Nat.le_succ _)
      have hg0 : ContDiff ℝ u.length g := hg.of_le (by exact_mod_cast Nat.le_succ _)
      have hne : ((u.length + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_num
      have hfd : Differentiable ℝ f := hf.differentiable hne
      have hgd : Differentiable ℝ g := hg.differentiable hne
      have hA0 : ∀ v : List (Fin 2), v.length ≤ u.length → ∀ x, |iteratedPartialDeriv v f x| ≤ A :=
        fun v hv x ↦ hA v (by omega) x
      have hB0 : ∀ v : List (Fin 2), v.length ≤ u.length → ∀ x, |iteratedPartialDeriv v g x| ≤ B :=
        fun v hv x ↦ hB v (by omega) x
      have hA1 : ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ x, |iteratedPartialDeriv v (∂[i] f) x| ≤ A := by
        intro v hv x
        have h := hA (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) x
        rwa [iterPartial_append] at h
      have hB1 : ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ x, |iteratedPartialDeriv v (∂[i] g) x| ≤ B := by
        intro v hv x
        have h := hB (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) x
        rwa [iterPartial_append] at h
      have h1 := ih f (∂[i] g) A B hf0 hg1 hA0 hB1 x
      have h2 := ih g (∂[i] f) B A hg0 hf1 hB0 hA1 x
      have hsum : iteratedPartialDeriv (u ++ [i]) (fun y ↦ f y * g y)
          = fun y ↦ iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) y
              + iteratedPartialDeriv u (fun y ↦ g y * ∂[i] f y) y := by
        rw [iterPartial_append]
        change iteratedPartialDeriv u (∂[i] (fun y ↦ f y * g y)) = _
        rw [show ∂[i] (fun y ↦ f y * g y) = fun y ↦ f y * ∂[i] g y + g y * ∂[i] f y from
          funext fun y ↦ by rw [PDE.partialDeriv_mul (hfd y) (hgd y)]; ring]
        exact iterPartial_add (hf0.mul hg1) (hg0.mul hf1) u le_rfl
      rw [hsum]
      calc |iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) x
              + iteratedPartialDeriv u (fun y ↦ g y * ∂[i] f y) x|
          ≤ 2 ^ u.length * A * B + 2 ^ u.length * B * A :=
            (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = 2 ^ (u.length + 1) * A * B := by ring

/-- The real `C^j` norm is submultiplicative up to a factor: `cn j (f g) ≤ 2^j cn j f cn j g`. -/
theorem cn_mul_le {j : ℕ} {f g : ℝ^2 → ℝ} (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (hf' : cnorm j f ≠ ⊤) (hg' : cnorm j g ≠ ⊤) :
    cn j (fun x ↦ f x * g x) ≤ 2 ^ j * cn j f * cn j g := by
  have h0 : 0 ≤ cn j f := cn_nonneg j f
  have h0' : 0 ≤ cn j g := cn_nonneg j g
  refine cn_le_of_forall_le (by positivity) fun w hw x ↦ ?_
  have hfw : ContDiff ℝ w.length f := hf.of_le (by exact_mod_cast hw)
  have hgw : ContDiff ℝ w.length g := hg.of_le (by exact_mod_cast hw)
  have key := leibniz_bound_aux6 w f g (cn j f) (cn j g) hfw hgw
    (fun v hv y ↦ abs_iterPartial_le_cn hf' v (hv.trans hw) y)
    (fun v hv y ↦ abs_iterPartial_le_cn hg' v (hv.trans hw) y) x
  refine key.trans ?_
  have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hw
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h0) h0'

/-- For a function of finite `C^j` norm, `cnorm j g ≤ r` holds exactly when `cn j g ≤ r`. -/
theorem cnorm_le_ofReal_iff {j : ℕ} {g : ℝ^2 → ℝ} (h : cnorm j g ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    cnorm j g ≤ ENNReal.ofReal r ↔ cn j g ≤ r := by
  exact ENNReal.le_ofReal_iff_toReal_le h hr

/-- Iterated partials of order at most `k` of a `C^k` function do not depend on the order of the
word, a step of `iterPartial_eq_mixedPartial`. -/
private lemma iterPartial_perm_aux1 {k : ℕ} {g : ℝ^2 → ℝ} (hg : ContDiff ℝ k g)
    {w w' : List (Fin 2)} (hp : w.Perm w') (hw : w.length ≤ k) :
    iteratedPartialDeriv w g = iteratedPartialDeriv w' g := by
  induction hp with
  | nil => rfl
  | cons i _ ih =>
      have hw' : _ := hw
      simp only [List.length_cons] at hw'
      simp only [iteratedPartialDeriv_word, ih (by omega)]
  | swap i j l =>
      have hl : l.length + 2 ≤ k := by simp only [List.length_cons] at hw; omega
      have h2 : ContDiff ℝ 2 (iteratedPartialDeriv l g) := by
        simpa using contDiff_iteratedPartialDeriv_of_le (k := l.length + 2)
          (hg.of_le (by exact_mod_cast hl)) l (by omega)
      simp only [iteratedPartialDeriv_word]
      exact partialDeriv_partialDeriv_comm_of_contDiff _ _ h2
  | trans h1 _ ih1 ih2 => rw [ih1 hw, ih2 (h1.length_eq ▸ hw)]

/-- An iterated partial of order at most `k` of a `C^k` function is the mixed partial
`∂₀^a ∂₁^b`, with `a` and `b` the numbers of zeros and ones in the word. -/
theorem iterPartial_eq_mixedPartial {k : ℕ} {g : ℝ^2 → ℝ} (hg : ContDiff ℝ k g) (w : List (Fin 2))
    (hw : w.length ≤ k) : iteratedPartialDeriv w g = mixedPartial (w.count 0) (w.count 1) g := by
  apply iterPartial_perm_aux1 hg _ hw
  rw [List.perm_replicate_append_replicate (by decide)]
  refine ⟨rfl, rfl, fun i _ ↦ ?_⟩
  fin_cases i <;> simp

/-- The chain rule for the reflection `y ↦ -y`: the derivative of `f (-y)` at `x` in the direction
`v` is minus the derivative of `f` at `-x` in that direction. -/
private lemma fderiv_comp_neg_aux2 {f : ℝ^2 → ℝ} (hf : Differentiable ℝ f) (x v : ℝ^2) :
    fderiv ℝ (fun y ↦ f (-y)) x v = -fderiv ℝ f (-x) v := by
  have h2 : HasFDerivAt (fun y ↦ f (-y))
      ((fderiv ℝ f (-x)).comp (-(ContinuousLinearMap.id ℝ (ℝ^2)))) x :=
    (hf (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  rw [h2.fderiv]
  simp

/-- A partial derivative of a differentiable odd function is even. -/
theorem partialDeriv_isEven_of_isOdd {f : ℝ^2 → ℝ} (hf : Differentiable ℝ f) (ho : IsOdd f)
    (i : Fin 2) : IsEven (∂[i] f) := by
  intro x
  unfold PDE.partialDeriv
  have hfun : (fun y ↦ f (-y)) = fun y ↦ -f y := funext ho
  have h := fderiv_comp_neg_aux2 hf x (EuclideanSpace.single i (1 : ℝ))
  rw [hfun, fderiv_fun_neg] at h
  simp only [neg_apply, neg_inj] at h
  exact h.symm

/-- A partial derivative of a differentiable even function is odd. -/
private theorem partialDeriv_isOdd_of_isEven {f : ℝ^2 → ℝ} (hf : Differentiable ℝ f) (he : IsEven f)
    (i : Fin 2) : IsOdd (∂[i] f) := by
  intro x
  unfold PDE.partialDeriv
  have hfun : (fun y ↦ f (-y)) = f := funext he
  have h := fderiv_comp_neg_aux2 hf x (EuclideanSpace.single i (1 : ℝ))
  rw [hfun] at h
  linarith

/-- The `C^j` norm over the whole plane is `cnorm`. -/
theorem cnormOn_univ (j : ℕ) (g : ℝ^2 → ℝ) : cnormOn univ j g = cnorm j g := by
  unfold cnormOn cnorm
  simp only [Set.mem_univ, iSup_true]

/-- The `C^j` norm on a set is monotone in the set. -/
theorem cnormOn_mono_set {S T : Set (ℝ^2)} (h : S ⊆ T) (j : ℕ) (g : ℝ^2 → ℝ) :
    cnormOn S j g ≤ cnormOn T j g := by
  unfold cnormOn
  exact iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ le_iSup₂_of_le w hw (le_iSup₂_of_le x (h hx) le_rfl)

/-- The `C^k` norm on a set is at most the global one. -/
theorem cnormOn_le_cnorm (S : Set (ℝ^2)) (k : ℕ) (g : ℝ^2 → ℝ) : cnormOn S k g ≤ cnorm k g :=
  (cnormOn_mono_set (subset_univ S) k g).trans (cnormOn_univ k g).le

/-- The `C^j` norm on a set that contains the closed support of `g` is the full `C^j` norm. -/
theorem cnormOn_eq_cnorm_of_tsupport_subset {S : Set (ℝ^2)} {j : ℕ} {g : ℝ^2 → ℝ}
    (hsupp : tsupport g ⊆ S) : cnormOn S j g = cnorm j g := by
  refine le_antisymm ((cnormOn_mono_set (subset_univ S) j g).trans (cnormOn_univ j g).le) ?_
  unfold cnorm cnormOn
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  by_cases hx : x ∈ S
  · exact le_iSup₂_of_le w hw (le_iSup₂_of_le x hx le_rfl)
  · have hx' : x ∉ tsupport (iteratedPartialDeriv w g) :=
      fun h ↦ hx (hsupp ((tsupport_iteratedPartialDeriv_subset w _) h))
    rw [image_eq_zero_of_notMem_tsupport hx', nnnorm_zero, ENNReal.coe_zero]
    exact bot_le

/-- The partial `∂ᵢ` of the coordinate `x ↦ x j` is one when `j = i` and zero otherwise. -/
theorem partialDeriv_coord (i j : Fin 2) :
    ∂[i] (fun x : ℝ^2 ↦ x j) = fun _ ↦ if j = i then 1 else 0 := by
  funext x; exact (PDE.partialDeriv_coord i j x).trans (if_congr eq_comm rfl rfl)

/-- A constant function has partial derivative zero. -/
theorem partialDeriv_const (i : Fin 2) (c : ℝ) : PDE.partialDeriv i (fun _ : ℝ^2 ↦ c) =
    fun _ ↦ 0 := by
  funext x; simp [PDE.partialDeriv]

/-- The partial derivative of a sum of differentiable functions is the sum of the partials. -/
theorem partialDeriv_add {f g : ℝ^2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 2) :
    ∂[i] (fun x ↦ f x + g x) = fun x ↦ ∂[i] f x + ∂[i] g x :=
  funext fun x ↦ PDE.partialDeriv_add (hf x) (hg x)

/-- The partial derivative commutes with multiplication by a constant. -/
theorem partialDeriv_const_mul (f : ℝ^2 → ℝ) (c : ℝ) (i : Fin 2) :
    ∂[i] (fun x ↦ c * f x) = fun x ↦ c * ∂[i] f x :=
  funext fun _ ↦ partialDeriv_const_smul c

/-- The partial derivative of a finite sum of differentiable functions is the sum of partials. -/
theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin 2) :
    ∂[i] (fun x ↦ ∑ k ∈ s, f k x) = fun x ↦ ∑ k ∈ s, ∂[i] (f k) x :=
  funext fun x ↦ partialDeriv_sum s (fun k hk ↦ hf k hk x) i

/-- The power rule `∂ᵢ (f^n) = n f^(n-1) ∂ᵢ f` for a differentiable planar function. -/
theorem partialDeriv_pow {f : ℝ^2 → ℝ} (hf : Differentiable ℝ f) (n : ℕ) (i : Fin 2) :
    ∂[i] (fun x ↦ f x ^ n) = fun x ↦ n * f x ^ (n - 1) * ∂[i] f x := by
  funext x; simp only [PDE.partialDeriv]; rw [fderiv_fun_pow n (hf x)]
  simp [smul_eq_mul, nsmul_eq_mul]

/-- A planar vector is the combination `w₀ e₀ + w₁ e₁` of the standard basis vectors. -/
theorem R11_dw_aux_basis (w : ℝ^2) : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) +
    w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- A coordinate function of the plane is differentiable. -/
theorem differentiable_coord (j : Fin 2) : Differentiable ℝ (fun x : ℝ^2 ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable

/-- A coordinate function of the plane is smooth. -/
theorem contDiff_coord (j : Fin 2) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ^2 ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- The monomial `x₀^p x₁^q`. -/
@[expose] def monom (p q : ℕ) (x : ℝ^2) : ℝ := (x 0) ^ p * (x 1) ^ q

/-- Monomials are smooth. -/
theorem monom_contDiff (p q : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (monom p q) :=
  ((contDiff_coord 0).pow p).mul ((contDiff_coord 1).pow q)

/-- Monomials are differentiable. -/
theorem monom_differentiable (p q : ℕ) : Differentiable ℝ (monom p q) :=
  (monom_contDiff p q (n := 1)).differentiable one_ne_zero

/-- A constant multiple of a monomial is smooth. -/
theorem const_mul_monom_contDiff (p q : ℕ) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ c * monom p q x) := contDiff_const.mul (monom_contDiff p q)

/-- A monomial at the origin is one for the constant monomial and zero otherwise. -/
theorem monom_zero (p q : ℕ) : monom p q 0 = if p = 0 ∧ q = 0 then 1 else 0 := by
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [monom, hp, hq]

/-- A power of a coordinate function is differentiable. -/
private theorem pow_coord_differentiable (j : Fin 2) (p : ℕ) :
    Differentiable ℝ (fun x : ℝ^2 ↦ x j ^ p) := (differentiable_coord j).pow p

/-- `∂₁ (x₀^p x₁^q) = q x₀^p x₁^(q-1)`. -/
theorem partialDeriv_one_monom (p q : ℕ) :
    ∂[1] (monom p q) = fun x ↦ (q : ℝ) * monom p (q - 1) x := by
  unfold monom
  rw [PDE.Analysis.partialDeriv_mul_eq (pow_coord_differentiable 0 p)
      (pow_coord_differentiable 1 q),
    partialDeriv_pow (differentiable_coord 0), partialDeriv_pow (differentiable_coord 1),
    partialDeriv_coord, partialDeriv_coord]
  funext x; simp; ring

/-- `∂₀ (x₀^p x₁^q) = p x₀^(p-1) x₁^q`. -/
theorem partialDeriv_zero_monom (p q : ℕ) :
    ∂[0] (monom p q) = fun x ↦ (p : ℝ) * monom (p - 1) q x := by
  unfold monom
  rw [PDE.Analysis.partialDeriv_mul_eq (pow_coord_differentiable 0 p)
      (pow_coord_differentiable 1 q),
    partialDeriv_pow (differentiable_coord 0), partialDeriv_pow (differentiable_coord 1),
    partialDeriv_coord, partialDeriv_coord]
  funext x; simp; ring

/-- Every iterated partial of the zero function is zero. -/
theorem iterPartial_zero : ∀ w : List (Fin 2),
    iteratedPartialDeriv w (fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
  fun w ↦ funext (iteratedPartialDeriv_zero w)

/-- Iterated partials of a finite sum of smooth functions are the sums of the iterated partials. -/
theorem iterPartial_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f k)) (w : List (Fin 2)) :
    iteratedPartialDeriv w (fun x ↦ ∑ k ∈ s, f k x) = fun x ↦
      ∑ k ∈ s, iteratedPartialDeriv w (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iterPartial_zero w
  | insert a s ha ih =>
      have hS : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ k ∈ s, f k x) :=
        ContDiff.sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      have hfa : ContDiff ℝ (⊤ : ℕ∞) (f a) := hf a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      rw [contDiff_infty] at hS hfa
      rw [iterPartial_add (hfa w.length) (hS w.length) w le_rfl,
        ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- Differentiating `c x₀^p x₁^q` `b` times in the second variable gives
`c q (q - 1) ⋯ (q - b + 1) x₀^p x₁^(q-b)`. -/
theorem iterPartial_one_monom (b : ℕ) : ∀ (p q : ℕ) (c : ℝ),
    iteratedPartialDeriv (List.replicate b 1) (fun x ↦ c * monom p q x)
      = fun x ↦ c * q.descFactorial b * monom p (q - b) x := by
  induction b with
  | zero => intro p q c; funext x; simp [iteratedPartialDeriv_word]
  | succ b ih =>
      intro p q c; funext x
      rw [List.replicate_succ]
      change ∂[1] (iteratedPartialDeriv (List.replicate b 1) fun x ↦ c * monom p q x) x = _
      rw [ih p q c, partialDeriv_const_mul, partialDeriv_one_monom]
      simp only [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_add_eq]
      ring

/-- Differentiating `c x₀^p x₁^q` `a` times in the first variable gives
`c p (p - 1) ⋯ (p - a + 1) x₀^(p-a) x₁^q`. -/
theorem iterPartial_zero_monom (a : ℕ) : ∀ (p q : ℕ) (c : ℝ),
    iteratedPartialDeriv (List.replicate a 0) (fun x ↦ c * monom p q x)
      = fun x ↦ c * p.descFactorial a * monom (p - a) q x := by
  induction a with
  | zero => intro p q c; funext x; simp [iteratedPartialDeriv_word]
  | succ a ih =>
      intro p q c; funext x
      rw [List.replicate_succ]
      change ∂[0] (iteratedPartialDeriv (List.replicate a 0) fun x ↦ c * monom p q x) x = _
      rw [ih p q c, partialDeriv_const_mul, partialDeriv_zero_monom]
      simp only [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_add_eq]
      ring

/-- The mixed partial `∂₀^a ∂₁^b` of `c x₀^p x₁^q` at the origin is `c p! q!` when `(a, b) = (p, q)`
and zero otherwise. -/
theorem mixedPartial_const_mul_monom_zero (a b p q : ℕ) (c : ℝ) :
    mixedPartial a b (fun x ↦ c * monom p q x) 0
      = if a = p ∧ b = q then c * (Nat.factorial p : ℝ) * (Nat.factorial q) else 0 := by
  unfold mixedPartial
  rw [iterPartial_append, iterPartial_one_monom, iterPartial_zero_monom]
  simp only [monom_zero]
  by_cases h : a = p ∧ b = q
  · obtain ⟨rfl, rfl⟩ := h
    simp [Nat.descFactorial_self]; ring
  · rw [ite_eq_right h]
    by_cases ha : p < a
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr ha]
    by_cases hb : q < b
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hb]
    have : ¬ (p - a = 0 ∧ q - b = 0) := by omega
    simp [this]

/-- Mixed partials of a finite sum of smooth functions are the sums of the mixed partials. -/
theorem mixedPartial_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f k)) (a b : ℕ) (x : ℝ^2) :
    mixedPartial a b (fun x ↦ ∑ k ∈ s, f k x) x = ∑ k ∈ s, mixedPartial a b (f k) x := by
  unfold mixedPartial; rw [iterPartial_finset_sum s f hf]

/-- The Taylor polynomial at the origin written as a combination of the monomials `monom j (i-j)`
with coefficients `∂₀^j ∂₁^(i-j) g 0 / (j! (i-j)!)`. -/
theorem taylorTrunc_eq_sum_monom (k : ℕ) (g : ℝ^2 → ℝ) : taylorTrunc k g = fun x ↦
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1),
      (mixedPartial j (i - j) g 0 / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)))
        * monom j (i - j) x := by
  funext x; unfold taylorTrunc monom
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- An odd function vanishes at the origin. -/
theorem IsOdd.apply_zero {f : ℝ^2 → ℝ} (h : IsOdd f) : f 0 = 0 := by
  have := h 0; rw [neg_zero] at this; linarith

/-- For an odd `C^n` function, an iterated partial along a word of length at most `n` is odd when
the length is even and even when it is odd. -/
theorem iterPartial_parity {g : ℝ^2 → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) (ho : IsOdd g) :
    ∀ w : List (Fin 2), w.length ≤ n →
      (Even w.length → IsOdd (iteratedPartialDeriv w g)) ∧
      (Odd w.length → IsEven (iteratedPartialDeriv w g))
  | [], _ => ⟨fun _ ↦ ho, fun h ↦ absurd h (by simp)⟩
  | i :: w, h => by
      have hw : w.length + 1 ≤ n := by simpa using h
      have hd : Differentiable ℝ (iteratedPartialDeriv w g) :=
        (cnorm_lt_top_aux2 hg w 1 hw).differentiable one_ne_zero
      obtain ⟨hev, hod⟩ := iterPartial_parity hg ho w (by omega)
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
      · have : Odd w.length := by grind
        exact partialDeriv_isOdd_of_isEven hd (hod this) i
      · have : Even w.length := by grind
        exact partialDeriv_isEven_of_isOdd hd (hev this) i

/-- For an odd `C^n` function, every mixed partial of even order `p + q ≤ n` vanishes at the
origin. -/
theorem mixedPartial_zero_of_isOdd {g : ℝ^2 → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) (ho : IsOdd g)
    (p q : ℕ) (hpq : p + q ≤ n) (he : Even (p + q)) : mixedPartial p q g 0 = 0 :=
  IsOdd.apply_zero ((iterPartial_parity hg ho _ (by simpa using hpq)).1 (by simpa using he))

/-- Reflecting a monomial multiplies it by `(-1)^(p+q)`. -/
theorem monom_neg (p q : ℕ) (x : ℝ^2) : monom p q (-x) = (-1) ^ (p + q) * monom p q x := by cas

/-- A curve in the plane has a derivative within `s` at `t` exactly when both of its coordinates
have the corresponding derivatives. -/
theorem hasDerivWithinAt_euclidean {θ : ℝ → ℝ^2} {θ' : ℝ^2} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt θ θ' s t ↔ ∀ i, HasDerivWithinAt (fun x ↦ θ x i) (θ' i) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  rw [show (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ θ')
      = ContinuousLinearMap.toSpanSingleton ℝ (θ' i) by ext; simp]

/-- A common bound `r` on every iterated partial of order at most `j` bounds the `C^j` norm. -/
theorem cnorm_le_of_forall_le {j : ℕ} {g : ℝ^2 → ℝ} {r : ℝ}
    (h : ∀ w : List (Fin 2), w.length ≤ j → ∀ x, |iteratedPartialDeriv w g x| ≤ r) :
    cnorm j g ≤ ENNReal.ofReal r := by
  unfold cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  calc (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) =
        ENNReal.ofReal ‖iteratedPartialDeriv w g x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).le.trans (h w hw x))

/-- The zero function has every `C^k` norm at most any `C ≥ 0`. -/
theorem cnorm_zero_le (k : ℕ) (C : ℝ) (hC : 0 ≤ C) : cnorm k (fun _ : ℝ^2 ↦ (0 : ℝ)) ≤
    ENNReal.ofReal C :=
  cnorm_le_of_forall_le fun w _ x ↦ by rw [iterPartial_zero w]; simpa using hC

/-- A bound `r ≥ 0` on the `C^j` norm bounds every iterated partial of order at most `j`
pointwise. -/
theorem abs_iterPartial_le_of_cnorm_le {j : ℕ} {g : ℝ^2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : cnorm j g ≤ ENNReal.ofReal r) (w : List (Fin 2)) (hw : w.length ≤ j) (x : ℝ^2) :
    |iteratedPartialDeriv w g x| ≤ r := by
  have hne : cnorm j g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  exact (abs_iterPartial_le_cn hne w hw x).trans (ENNReal.toReal_le_of_le_ofReal hr h)

/-- Every partial derivative of a constant function vanishes. -/
theorem iterPartial_const (c : ℝ) :
    ∀ v : List (Fin 2), v ≠ [] → iteratedPartialDeriv v (fun _ : ℝ^2 ↦ c) = fun _ ↦ 0
  | [], hv => (hv rfl).elim
  | [k], _ => by
      change PDE.partialDeriv k (fun _ : ℝ^2 ↦ c) = fun _ ↦ 0
      exact partialDeriv_const k c
  | k :: k' :: v, _ => by
      change PDE.partialDeriv k (iteratedPartialDeriv (k' :: v) (fun _ : ℝ^2 ↦ c)) = fun _ ↦ 0
      rw [iterPartial_const c (k' :: v) (List.cons_ne_nil _ _)]
      exact partialDeriv_const k 0

/-- Summing `Φ` over the list that replaces each `p` by `[a p, b p]` is summing
`Φ (a p) + Φ (b p)` over the original list. -/
theorem sum_map_flatMap_pair {ι : Type*} (Φ : ι → ℝ) (a b : ι → ι) :
    ∀ L : List ι, ((L.flatMap fun p ↦ [a p, b p]).map Φ).sum = (L.map fun p ↦ Φ (a p) + Φ (b p)).sum
  | [] => by simp
  | p :: L => by
      rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap_pair Φ a b L]
      simp

/-- The iterated derivatives of the zero function vanish. -/
theorem iteratedDerivWithin_zero_fun (s : Set ℝ) :
    ∀ (j : ℕ) (t : ℝ), iteratedDerivWithin j (fun _ : ℝ ↦ (0 : ℝ)) s t = 0 := by
  norm_num

section IteratedDerivWithin

open scoped ContDiff

/-- Each iterated derivative of a smooth function on `[a, b]` is bounded. -/
theorem exists_bound_iteratedDerivWithin {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (n : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, |iteratedDerivWithin n f (Icc a b) t| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab) (m := n))
  exact ⟨C, fun t ht ↦ by have := hC t ht; rwa [Real.norm_eq_abs] at this⟩

/-- Iterated derivatives within `[0, T₂]` and within `[0, ∞)` agree below `T₂`. -/
theorem iteratedDerivWithin_Icc_eq_Ici (f : ℝ → ℝ) (T₂ t : ℝ) (ht : t < T₂) (j : ℕ) :
    iteratedDerivWithin j f (Icc 0 T₂) t = iteratedDerivWithin j f (Ici 0) t := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Iio_mem_nhds ht] with s hs
  apply propext
  show s ∈ Icc 0 T₂ ↔ s ∈ Ici 0
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_of_lt hs⟩⟩

/-- Iterated derivatives within `[0, τ]` and `[0, τ']` agree on `[0, τ]` for a function smooth on
`[0, τ']`, `τ ≤ τ'`. -/
theorem iteratedDerivWithin_Icc_eq_of_le (f : ℝ → ℝ) (τ τ' : ℝ) (hτ0 : 0 < τ) (hττ' : τ ≤ τ')
    (hf : ContDiffOn ℝ ∞ f (Icc 0 τ')) :
    ∀ (j : ℕ), ∀ t ∈ Icc 0 τ, iteratedDerivWithin j f (Icc 0 τ) t =
      iteratedDerivWithin j f (Icc 0 τ') t := by
  intro j
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have hsub : Icc 0 τ ⊆ Icc 0 τ' := Icc_subset_Icc le_rfl hττ'
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
        derivWithin_congr (fun s hs ↦ ih s hs) (ih t ht)]
    have hg : DifferentiableWithinAt ℝ (iteratedDerivWithin j f (Icc 0 τ')) (Icc 0 τ') t :=
      (hf.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast ENat.natCast_lt_top j)
        (uniqueDiffOn_Icc (by linarith))) t (hsub ht)
    exact (hg.hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc hτ0 t ht)

/-- Iterated derivatives within `[0, τ]` and `[0, ∞)` agree on `[0, τ]` for `τ < T₂`, for `f`
smooth on `[0, T₂]`. -/
theorem iteratedDerivWithin_Icc_eq_Ici_of_lt (f : ℝ → ℝ) (τ T₂ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T₂)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T₂)) (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
    iteratedDerivWithin j f (Icc 0 τ) t = iteratedDerivWithin j f (Ici 0) t := by
  rw [iteratedDerivWithin_Icc_eq_of_le f τ T₂ hτ0 hτ.le hf j t ht,
    iteratedDerivWithin_Icc_eq_Ici f T₂ t (lt_of_le_of_lt ht.2 hτ) j]

end IteratedDerivWithin

end BoussinesqBlowup.Analysis
