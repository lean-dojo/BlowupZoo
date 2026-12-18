/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

public import BoussinesqBlowup.Analysis.PolynomialTransport.Truncation
public import BoussinesqBlowup.Analysis.LinearFlow
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Transported polynomials in the moving frame

Studies solutions `G` of the truncated transport equation `SolvesTrunc` whose data at `T` is the
jet of a linear form `θ · x` (`jet_linForm`). With `Φ` a fundamental matrix of the linearised flow
at the origin, the conjugated jet `conjJet` solves a truncated equation of the same kind
(`conjJet_solvesTrunc`) for the velocity `wField` in the moving frame with its linear part
removed. That velocity is odd, has no jets of order at most two, and its jets are bounded by powers
of the bound on `Φ` (`LA9_i` to `LA9_iv`). Names such as `LA8` and `LA9_iv` follow the numbering of
the source.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

/-- The jets of order at most one of `u s` at the origin vanish for every `s ∈ J`, so the velocity
and its gradient vanish there. -/
@[expose] def P1Vanishes (u : ℝ → ℝ^2 → ℝ^2) (J : Set ℝ) : Prop :=
  ∀ s ∈ J, ∀ (m : Fin 2) (p q : ℕ), p + q ≤ 1 → vjet (u s) m p q = 0

/-- The velocity in the frame moved by `Φ`, with its linear part removed:
`x ↦ Φ(s)⁻¹ (T_k u s (Φ(s) x) - T_1 u s (Φ(s) x))`, where `T_k` is the Taylor polynomial of
degree `k` at the origin. -/
@[expose]
def wField (k : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (x : ℝ^2) : ℝ^2 :=
  linMap (Φ s)⁻¹ (taylorTruncVec k (u s) (linMap (Φ s) x) - taylorTruncVec 1 (u s) (linMap (Φ s) x))

/-- The conjugated jet: the jet of order `l` at the origin of `x ↦ (G s).eval (Φ(s) x)`. -/
@[expose]
def conjJet (l : ℕ) (G : ℝ → Poly l) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : Poly l :=
  jet l (fun x ↦ (G s).eval (linMap (Φ s) x))

/-- The mixed partials of the linear form `θ · x` at the origin are `θ₀` in the direction
`(1, 0)`, `θ₁` in the direction `(0, 1)`, and zero otherwise. -/
theorem jet_linForm_aux (a b : ℕ) (θ : ℝ^2) :
    mixedPartial a b (linForm θ) 0 =
      (if a = 1 ∧ b = 0 then θ 0 else 0) + (if a = 0 ∧ b = 1 then θ 1 else 0) := by
  have h : linForm θ = fun x ↦ θ 0 * monom 1 0 x + θ 1 * monom 0 1 x := by
    funext x; simp [linForm, monom]
  have h1 := mixedPartial_const_mul_monom_zero a b 1 0 (θ 0)
  have h2 := mixedPartial_const_mul_monom_zero a b 0 1 (θ 1)
  rw [h]
  unfold mixedPartial at h1 h2 ⊢
  rw [iterPartial_add (contDiff_infty.mp (const_mul_monom_contDiff 1 0 (θ 0)) _)
    (contDiff_infty.mp (const_mul_monom_contDiff 0 1 (θ 1)) _) _ le_rfl]
  simp only [h1, h2, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one]

/-- The jet of order `l` of the linear form `θ · x`: coefficient `θ₀` at `(1, 0)`, `θ₁` at `(0, 1)`
when `l ≥ 1`, and zero elsewhere. -/
theorem jet_linForm (l : ℕ) (θ : ℝ^2) (i j : ℕ) :
    (jet l (linForm θ)).coeff i j =
      (if i = 1 ∧ j = 0 ∧ 1 ≤ l then θ 0 else if i = 0 ∧ j = 1 ∧ 1 ≤ l then θ 1 else 0) := by
  simp only [Poly.coeff, jet]
  split_ifs <;> (try simp only [jet_linForm_aux]) <;> simp_all; split_ifs <;> simp_all

/-- Each derivative of order at most `k` of `v` at the origin is bounded by `jetNorm k v`. -/
theorem abs_vjet_le_jetNorm (k : ℕ) (v : ℝ^2 → ℝ^2) (m : Fin 2) (p q : ℕ) (h : p + q ≤ k) :
    |vjet v m p q| ≤ jetNorm k v := by
  unfold jetNorm
  exact le_ciSup (f := fun mij : Fin 2 × Idx k ↦ |vjet v mij.1 mij.2.val.1 mij.2.val.2|)
    (Set.finite_range _).bddAbove ⟨m, ⟨(⟨p, by omega⟩, ⟨q, by omega⟩), h⟩⟩

/-- When the velocity and its gradient vanish at the origin on `[t, T]` and the data at `T` is the
jet of `θ · x`, the linear coefficients of the solution stay equal to `θ` on the whole interval. -/
theorem linearCoeff_eq_of_p1Vanishes (k l : ℕ) (hl : 1 ≤ l) (u : ℝ → ℝ^2 → ℝ^2) (t T : ℝ)
    (hP1 : P1Vanishes u (uIcc t T))
    (G : ℝ → Poly l) (hG : SolvesTrunc k l u (uIcc t T) G) (θ : ℝ^2)
    (hdat : G T = jet l (linForm θ)) :
    ∀ s ∈ uIcc t T, (G s).coeff 1 0 = θ 0 ∧ (G s).coeff 0 1 = θ 1 := by
  set i10 : Idx l := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), show 1 + 0 ≤ l by omega⟩ with hi10
  set i01 : Idx l := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), show 0 + 1 ≤ l by omega⟩ with hi01
  have hc10 : ∀ P : Poly l, P.coeff 1 0 = P i10 := by
    intro P; rw [Poly.coeff, dite_eq_left (show 1 + 0 ≤ l by omega)]
  have hc01 : ∀ P : Poly l, P.coeff 0 1 = P i01 := by
    intro P; rw [Poly.coeff, dite_eq_left (show 0 + 1 ≤ l by omega)]
  have hz : ∀ s ∈ uIcc t T, ∀ (m : Fin 2), truncJet k (u s) m 0 0 = 0 ∧ truncJet k (u s) m 1 0 = 0 ∧
      truncJet k (u s) m 0 1 = 0 := by
    intro s hs m
    simp [truncJet, hP1 s hs m 0 0 (by norm_num), hP1 s hs m 1 0 (by norm_num),
      hP1 s hs m 0 1 (by norm_num)]
  have hder10 : ∀ s ∈ uIcc t T, HasDerivWithinAt (fun r ↦ G r i10) 0 (uIcc t T) s := by
    intro s hs
    have h := hasDerivWithinAt_pi.mp (hG s hs) i10
    have hf : truncField k l u s (G s) i10 = 0 := by
      simp [truncField, Poly.ofFn, hi10, Finset.sum_range_succ, (hz s hs _).1, (hz s hs _).2.1]
    rwa [hf] at h
  have hder01 : ∀ s ∈ uIcc t T, HasDerivWithinAt (fun r ↦ G r i01) 0 (uIcc t T) s := by
    intro s hs
    have h := hasDerivWithinAt_pi.mp (hG s hs) i01
    have hf : truncField k l u s (G s) i01 = 0 := by
      simp [truncField, Poly.ofFn, hi01, Finset.sum_range_succ, (hz s hs _).1, (hz s hs _).2.2]
    rwa [hf] at h
  have hconst10 := constant_of_has_deriv_right_zero (a := min t T) (b := max t T)
    (fun r hr ↦ (hder10 r hr).continuousWithinAt)
    (fun r hr ↦ (hder10 r (mem_Icc_of_Ico hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
  have hconst01 := constant_of_has_deriv_right_zero (a := min t T) (b := max t T)
    (fun r hr ↦ (hder01 r hr).continuousWithinAt)
    (fun r hr ↦ (hder01 r (mem_Icc_of_Ico hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
  have hT : T ∈ uIcc t T := right_mem_uIcc
  intro s hs
  constructor
  · rw [hc10, hconst10 s hs, ← hconst10 T hT, ← hc10 (G T), hdat, jet_linForm]
    simp [hl]
  · rw [hc01, hconst01 s hs, ← hconst01 T hT, ← hc01 (G T), hdat, jet_linForm]
    simp [hl]

/-- The quotient `i! / (a! (i - a)!)` is the binomial coefficient `(i choose a)`. -/
theorem factorial_div_eq_choose (i a : ℕ) (ha : a ≤ i) :
    (Nat.factorial i : ℝ) / (Nat.factorial a * Nat.factorial (i - a)) = (i.choose a : ℝ) :=
  (Nat.cast_choose ℝ ha).symm

/-- A double sum over `a ≤ i` and `b ≤ j` of terms bounded by `B` is at most `(i + 1)(j + 1) B`. -/
theorem abs_sum_range_sum_range_le (i j : ℕ) (F : ℕ → ℕ → ℝ) (B : ℝ)
    (h : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1), |F a b| ≤ B) :
    |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), F a b| ≤
      ((i : ℝ) + 1) * ((j : ℝ) + 1) * B := by
  calc |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), F a b|
        ≤ ∑ a ∈ Finset.range (i + 1), |∑ b ∈ Finset.range (j + 1), F a b| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), |F a b| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ _ ∈ Finset.range (j + 1), B :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ h a ha b hb
    _ = ((i : ℝ) + 1) * ((j : ℝ) + 1) * B := by cas

/-- The linearised flow: for an odd velocity with continuous jets and a fundamental matrix `Φ`
of its gradient at the origin, normalised at `T` and bounded by `M`, the curve `r ↦ Φ(r) x` has
derivative `T_1 u s (Φ(s) x)`, the determinant of `Φ` is positive on `[t, T]`, and `1 ≤ M`. -/
theorem fundamental_hasDeriv_det_pos (k : ℕ) (hk : 1 ≤ k) (u : ℝ → ℝ^2 → ℝ^2) (t T : ℝ)
    (hodd : OddVelocity u (uIcc t T))
    (hcont : JetsContinuousOn k u (uIcc t T)) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : IsFundamental (fun s ↦ jacobianAtZero (u s)) T Φ (uIcc t T)) (M : ℝ)
    (hM : ∀ s ∈ uIcc t T, ∀ i j : Fin 2, |Φ s i j| ≤ M) :
    (∀ s ∈ uIcc t T, ∀ x : ℝ^2, HasDerivWithinAt (fun r ↦ linMap (Φ r) x)
        (taylorTruncVec 1 (u s) (linMap (Φ s) x)) (uIcc t T) s) ∧
      (∀ s ∈ uIcc t T, 0 < Matrix.det (Φ s)) ∧ 1 ≤ M := by
  have hT : T ∈ uIcc t T := right_mem_uIcc
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x
    have h0 : u s 0 = 0 := by ext m; exact (hodd s hs m).apply_zero
    have hd := hΦ.2 s hs
    rw [E25_linear (u s) h0, hasDerivWithinAt_euclidean]
    intro i
    have e1 : (fun r ↦ linMap (Φ r) x i) = fun r ↦ Φ r i 0 * x 0 + Φ r i 1 * x 1 := by
      funext r; fin_cases i <;> simp [linMap]
    rw [e1]
    refine (((hd i 0).mul_const (x 0)).add ((hd i 1).mul_const (x 1))).congr_deriv ?_
    fin_cases i <;> simp [linMap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have htr : ∀ s ∈ uIcc t T, HasDerivWithinAt (fun r ↦ (Φ r).det)
        ((jacobianAtZero (u s) 0 0 + jacobianAtZero (u s) 1 1) * (Φ s).det) (uIcc t T) s := by
      intro s hs
      have hd := hΦ.2 s hs
      have e : (fun r ↦ (Φ r).det) = fun r ↦ Φ r 0 0 * Φ r 1 1 - Φ r 0 1 * Φ r 1 0 :=
        funext fun r ↦ Matrix.det_fin_two _
      rw [e]
      refine (((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))).congr_deriv ?_
      simp only [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hac : ContinuousOn (fun s ↦ (jacobianAtZero (u s) 0 0 + jacobianAtZero (u s) 1 1))
        (uIcc t T) := by
      refine ((hcont 0 1 0 (by omega)).add (hcont 1 0 1 (by omega))).congr fun s _ ↦ ?_
      simp [jacobianAtZero, vjet, mixedPartial, iteratedPartialDeriv_word]
    obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hac
    have hLip : ∀ s ∈ uIcc t T, LipschitzOnWith (Real.toNNReal K)
        (fun y : ℝ ↦ (jacobianAtZero (u s) 0 0 + jacobianAtZero (u s) 1 1) * y) univ := by
      intro s hs
      refine (LipschitzWith.of_dist_le' fun y y' ↦ ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK s hs) (norm_nonneg _)
    have hDc : ContinuousOn (fun r ↦ (Φ r).det) (uIcc t T) :=
      fun s hs ↦ (htr s hs).continuousWithinAt
    have hTdet : (Φ T).det = 1 := by rw [hΦ.1, Matrix.det_one]
    have hz : ∀ (s : ℝ) (S : Set ℝ),
        HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        ((jacobianAtZero (u s) 0 0 + jacobianAtZero (u s) 1 1) * 0) S s :=
      fun s S ↦ by simpa using hasDerivWithinAt_const s S (0 : ℝ)
    have hne : ∀ s₁ ∈ uIcc t T, (Φ s₁).det ≠ 0 := by
      intro s₁ hs₁ hzero
      suffices h : (Φ T).det = 0 by rw [hTdet] at h; exact one_ne_zero h
      rcases le_total s₁ T with hle | hle
      · have hsub : Icc s₁ (max t T) ⊆ uIcc t T := Icc_subset_Icc_left hs₁.1
        have hsub' : Ico s₁ (max t T) ⊆ uIcc t T := fun s hs ↦ hsub (Ico_subset_Icc_self hs)
        have heq := ODE_solution_unique_of_mem_Icc_right
          (v := fun s y ↦ (jacobianAtZero (u s) 0 0 + jacobianAtZero (u s) 1 1) * y)
            (s := fun _ ↦ univ)
          (f := fun r ↦ (Φ r).det) (g := fun _ ↦ (0 : ℝ))
          (fun s hs ↦ hLip s (hsub' hs)) (hDc.mono hsub)
          (fun s hs ↦ ((htr s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE_of_mem hs))
          (fun _ _ ↦ mem_univ _) continuousOn_const (fun s _ ↦ hz s _) (fun _ _ ↦ mem_univ _)
          hzero
        exact heq ⟨hle, hT.2⟩
      · have hsub : Icc (min t T) s₁ ⊆ uIcc t T := Icc_subset_Icc_right hs₁.2
        have hsub' : Ioc (min t T) s₁ ⊆ uIcc t T := fun s hs ↦ hsub (Ioc_subset_Icc_self hs)
        have heq := ODE_solution_unique_of_mem_Icc_left
          (v := fun s y ↦ (jacobianAtZero (u s) 0 0 + jacobianAtZero (u s) 1 1) * y)
            (s := fun _ ↦ univ)
          (f := fun r ↦ (Φ r).det) (g := fun _ ↦ (0 : ℝ))
          (fun s hs ↦ hLip s (hsub' hs)) (hDc.mono hsub)
          (fun s hs ↦ ((htr s (hsub' hs)).mono hsub).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE_of_mem hs))
          (fun _ _ ↦ mem_univ _) continuousOn_const (fun s _ ↦ hz s _) (fun _ _ ↦ mem_univ _)
          hzero
        exact heq ⟨hT.1, hle⟩
    intro s hs
    by_contra hneg
    have hle := not_lt.mp hneg
    have hsub : uIcc s T ⊆ uIcc t T := uIcc_subset_uIcc hs hT
    have hmem : (0 : ℝ) ∈ uIcc ((fun r ↦ (Φ r).det) s) ((fun r ↦ (Φ r).det) T) := by
      rw [mem_uIcc]; left; exact ⟨hle, by simp [hTdet]⟩
    obtain ⟨s₁, hs₁, hs₁0⟩ := intermediate_value_uIcc (hDc.mono hsub) hmem
    exact hne s₁ (hsub hs₁) hs₁0
  · have h := hM T hT 0 0
    rw [hΦ.1, Matrix.one_apply_eq, abs_one] at h
    exact h

/-- Taylor truncation commutes with finite sums of smooth functions. -/
theorem LA8_aux1 (l : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f k)) :
    taylorTrunc l (fun x ↦ ∑ k ∈ s, f k x) = fun x ↦ ∑ k ∈ s, taylorTrunc l (f k) x := by
  funext x
  unfold taylorTrunc
  simp only [mixedPartial_finset_sum s f hf, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- Truncating `c x₀^p x₁^q` at degree `l` keeps it when `p + q ≤ l` and gives zero otherwise. -/
theorem LA8_aux2 (l p q : ℕ) (c : ℝ) :
    taylorTrunc l (fun x ↦ c * monom p q x) = fun x ↦ if p + q ≤ l then c * monom p q x else 0 := by
  funext x
  rw [taylorTrunc_eq_sum_monom]
  simp only [mixedPartial_const_mul_monom_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (p + q)]
    · rw [Finset.sum_eq_single p]
      · have h1 : p + q - p = q := by omega
        have hp : (Nat.factorial p : ℝ) ≠ 0 := by positivity
        have hq : (Nat.factorial q : ℝ) ≠ 0 := by positivity
        rw [h1, ite_eq_left ⟨rfl, rfl⟩]
        field_simp
      · intro j _ hj
        rw [ite_eq_right (by omega)]; simp
      · intro hp; simp only [Finset.mem_range] at hp; omega
    · intro i _ hi
      exact Finset.sum_eq_zero fun j hj ↦ by grind
    · intro hi; simp only [Finset.mem_range] at hi; omega
  · exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by grind

/-- Truncating a double sum of monomials of the same degree `n` at degree `l` keeps it when
`n ≤ l` and gives zero otherwise. -/
private theorem LA8_aux3 (l i j n : ℕ) (e : ℕ → ℕ → ℝ) (p q : ℕ → ℕ → ℕ)
    (h : ∀ r ∈ Finset.range (i + 1), ∀ s ∈ Finset.range (j + 1), p r s + q r s = n) :
    taylorTrunc l (fun x ↦ ∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
        e r s * monom (p r s) (q r s) x)
      = fun x ↦ if n ≤ l then ∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
          e r s * monom (p r s) (q r s) x else 0 := by
  rw [LA8_aux1 l (Finset.range (i + 1))
    (fun r x ↦ ∑ s ∈ Finset.range (j + 1), e r s * monom (p r s) (q r s) x)
    (fun r _ ↦ ContDiff.sum fun s _ ↦ const_mul_monom_contDiff _ _ _)]
  have inner : ∀ r : ℕ, taylorTrunc l (fun x ↦ ∑ s ∈ Finset.range (j + 1),
      e r s * monom (p r s) (q r s) x)
      = fun x ↦ ∑ s ∈ Finset.range (j + 1),
        taylorTrunc l (fun x ↦ e r s * monom (p r s) (q r s) x) x :=
    fun r ↦ LA8_aux1 l (Finset.range (j + 1)) (fun s x ↦ e r s * monom (p r s) (q r s) x)
      (fun s _ ↦ const_mul_monom_contDiff _ _ _)
  funext x
  simp only [inner, LA8_aux2]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    rw [ite_eq_left (by rw [h r hr s hs]; exact hn)]
  · refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
    rw [ite_eq_right (by rw [h r hr s hs]; exact hn)]

/-- Taylor truncation commutes with a linear change of variables for polynomial functions:
`T_l (H ∘ A) = (T_l H) ∘ A`. -/
theorem LA8 (l l' : ℕ) (H : Poly l') (Am : Matrix (Fin 2) (Fin 2) ℝ) :
    taylorTrunc l (fun x ↦ Poly.eval H (linMap Am x)) = fun x ↦
      taylorTrunc l (Poly.eval H) (linMap Am x) := by
  have he : Poly.eval H = fun y ↦ ∑ ij : Idx l',
      (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        monom ij.val.1 ij.val.2 y := by
    funext y; unfold Poly.eval monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmon : ∀ (i j : ℕ) (x : ℝ^2), monom i j (linMap Am x) =
      (Am 0 0 * x 0 + Am 0 1 * x 1) ^ i * (Am 1 0 * x 0 + Am 1 1 * x 1) ^ j := by
    intro i j x; simp [monom, linMap]
  have hy0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ Am 0 0 * x 0 + Am 0 1 * x 1) :=
    (contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1))
  have hy1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ Am 1 0 * x 0 + Am 1 1 * x 1) :=
    (contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1))
  have hsm : ∀ (i j : ℕ) (d : ℝ), ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ^2 ↦ d * monom i j (linMap Am x)) := by
    intro i j d
    have hf : (fun x : ℝ^2 ↦ d * monom i j (linMap Am x)) =
        fun x ↦ d * ((Am 0 0 * x 0 + Am 0 1 * x 1) ^ i * (Am 1 0 * x 0 + Am 1 1 * x 1) ^ j) := by
      rfl
    rw [hf]
    exact contDiff_const.mul ((hy0.pow i).mul (hy1.pow j))
  have hexp : ∀ (i j : ℕ) (d : ℝ), ∃ e : ℕ → ℕ → ℝ, ∀ x : ℝ^2, d * monom i j (linMap Am x) =
      ∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
        e r s * monom (r + s) (i - r + (j - s)) x := by
    intro i j d
    refine ⟨fun r s ↦ d * (Am 0 0 ^ r * Am 0 1 ^ (i - r) * (i.choose r : ℝ)) *
      (Am 1 0 ^ s * Am 1 1 ^ (j - s) * (j.choose s : ℝ)), fun x ↦ ?_⟩
    rw [hmon, add_pow, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [monom]; ring
  have hL : ∀ (i j : ℕ) (d : ℝ), taylorTrunc l (fun x ↦ d * monom i j (linMap Am x)) =
      fun x ↦ if i + j ≤ l then d * monom i j (linMap Am x) else 0 := by
    intro i j d
    obtain ⟨e, he'⟩ := hexp i j d
    have hfun : (fun x ↦ d * monom i j (linMap Am x)) = fun x ↦
        ∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
          e r s * monom (r + s) (i - r + (j - s)) x := funext he'
    rw [hfun, LA8_aux3 l i j (i + j) e (fun r s ↦ r + s) (fun r s ↦ i - r + (j - s))
      (by intro r hr s hs; simp only [Finset.mem_range] at hr hs; omega)]
    funext x
    simp only [he']
  have hR : taylorTrunc l (Poly.eval H) = fun y ↦ ∑ ij : Idx l',
      if (ij.val.1 : ℕ) + ij.val.2 ≤ l then
        (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            monom ij.val.1 ij.val.2 y else 0 := by
    rw [he, LA8_aux1 l Finset.univ
      (fun (ij : Idx l') y ↦ (H ij / ((Nat.factorial ij.val.1 : ℝ) *
        (Nat.factorial ij.val.2 : ℝ))) *
        monom ij.val.1 ij.val.2 y)
      (fun _ _ ↦ const_mul_monom_contDiff _ _ _)]
    funext y
    simp only [LA8_aux2]
  have hcomp : (fun x ↦ Poly.eval H (linMap Am x)) = fun x ↦ ∑ ij : Idx l',
      (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        monom ij.val.1 ij.val.2
        (linMap Am x) := by
    grind
  rw [hcomp, LA8_aux1 l Finset.univ
    (fun (ij : Idx l') x ↦ (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
      monom ij.val.1 ij.val.2 (linMap Am x))
    (fun ij _ ↦ hsm _ _ _)]
  funext x
  rw [hR]
  simp only [hL]

/-- The time derivative of `s ↦ (G s).eval (Φ(s) x)` along a solution `G` of the truncated
equation and the linearised flow `Φ`, for a velocity vanishing at the origin. A step of
`conjJet_solvesTrunc`. -/
theorem hasDerivWithinAt_eval_linMap (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (t T : ℝ)
    (h0 : ∀ s ∈ uIcc t T, u s 0 = 0)
    (G : ℝ → Poly l)
    (hG : SolvesTrunc k l u (uIcc t T) G) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : IsFundamental (fun s ↦ jacobianAtZero (u s)) T Φ (uIcc t T)) :
    ∀ s ∈ uIcc t T, ∀ x : ℝ^2, HasDerivWithinAt (fun r ↦ (G r).eval (linMap (Φ r) x))
      (-(Poly.eval (jet l (advect (taylorTruncVec k (u s)) (G s).eval)) (linMap (Φ s) x)) +
        advect (taylorTruncVec 1 (u s)) (G s).eval (linMap (Φ s) x)) (uIcc t T) s := by
  intro s hs x
  have hd := hΦ.2 s hs
  have hlin : ∀ (r : ℝ) (m : Fin 2), linMap (Φ r) x m = Φ r m 0 * x 0 + Φ r m 1 * x 1 := by
    intro r m; fin_cases m <;> simp [linMap]
  have hy : ∀ m : Fin 2, HasDerivWithinAt (fun r ↦ Φ r m 0 * x 0 + Φ r m 1 * x 1)
      ((jacobianAtZero (u s) * Φ s) m 0 * x 0 + (jacobianAtZero (u s) * Φ s) m 1 * x 1)
        (uIcc t T) s :=
    fun m ↦ ((hd m 0).mul_const (x 0)).add ((hd m 1).mul_const (x 1))
  have hGd : ∀ ij : Idx l, HasDerivWithinAt (fun r ↦ G r ij) (truncField k l u s (G s) ij)
      (uIcc t T) s :=
    fun ij ↦ hasDerivWithinAt_pi.mp (hG s hs) ij
  have hf : (fun r ↦ (G r).eval (linMap (Φ r) x)) = fun r ↦ ∑ ij : Idx l,
      G r ij * (Φ r 0 0 * x 0 + Φ r 0 1 * x 1) ^ (ij.val.1 : ℕ) *
        (Φ r 1 0 * x 0 + Φ r 1 1 * x 1) ^ (ij.val.2 : ℕ) /
        ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ)) := by rfl
  rw [hf]
  refine (HasDerivWithinAt.fun_sum fun ij _ ↦
    ((((hGd ij).fun_mul ((hy 0).fun_pow _)).fun_mul ((hy 1).fun_pow _)).div_const _)).congr_deriv ?_
  have hJ : jet l (advect (taylorTruncVec k (u s)) (G s).eval) = -truncField k l u s (G s) := by
    rw [D3_2_equiv, neg_neg]
  have hevneg : ∀ (P : Poly l) (y : ℝ^2), Poly.eval (-P) y = -Poly.eval P y := by
    intro P y; simp only [Poly.eval, Pi.neg_apply, neg_mul, neg_div, Finset.sum_neg_distrib]
  have he : ∀ P : Poly l, Poly.eval P = fun y ↦ ∑ ij : Idx l,
      (P ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        monom ij.val.1 ij.val.2 y := by
    intro P; funext y; unfold Poly.eval monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd0 : ∂[0] (G s).eval = fun y ↦ ∑ ij : Idx l,
      (G s ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (((ij.val.1 : ℕ) : ℝ) * monom (ij.val.1 - 1) ij.val.2 y) := by
    rw [he, partialDeriv_finset_sum _ _ (fun _ _ ↦ (monom_differentiable _ _).const_mul _)]
    funext y; simp only [partialDeriv_const_mul, partialDeriv_zero_monom]
  have hd1 : ∂[1] (G s).eval = fun y ↦ ∑ ij : Idx l,
      (G s ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (((ij.val.2 : ℕ) : ℝ) * monom ij.val.1 (ij.val.2 - 1) y) := by
    rw [he, partialDeriv_finset_sum _ _ (fun _ _ ↦ (monom_differentiable _ _).const_mul _)]
    funext y; simp only [partialDeriv_const_mul, partialDeriv_one_monom]
  have hP1 : ∀ m : Fin 2, taylorTruncVec 1 (u s) (linMap (Φ s) x) m =
      jacobianAtZero (u s) m 0 * (Φ s 0 0 * x 0 + Φ s 0 1 * x 1) +
        jacobianAtZero (u s) m 1 * (Φ s 1 0 * x 0 + Φ s 1 1 * x 1) := by
    intro m; rw [E25_linear (u s) (h0 s hs)]; fin_cases m <;> simp [linMap]
  rw [hJ, hevneg, neg_neg]
  simp only [advect, hP1, hd0, hd1, Poly.eval, hlin, monom, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  ring

/-- Truncating a sum of monomials at degree `l` changes nothing when every monomial of degree
above `l` has coefficient zero. -/
theorem taylorTrunc_sum_monom (l : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p q : ι → ℕ)
    (h : ∀ k ∈ s, p k + q k ≤ l ∨ c k = 0) :
    taylorTrunc l (fun x ↦ ∑ k ∈ s, c k * monom (p k) (q k) x) =
      fun x ↦ ∑ k ∈ s, c k * monom (p k) (q k) x := by
  rw [LA8_aux1 l s (fun k x ↦ c k * monom (p k) (q k) x) (fun _ _ ↦ const_mul_monom_contDiff _ _ _)]
  funext x
  simp only [LA8_aux2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases h k hk with h1 | h1
  · rw [ite_eq_left h1]
  · simp [h1]

/-- Taylor truncation at degree `k` is linear on `C^k` functions. -/
theorem taylorTrunc_linear (k : ℕ) (f g : ℝ^2 → ℝ) (hf : ContDiff ℝ k f)
    (hg : ContDiff ℝ k g) (a b : ℝ) :
    taylorTrunc k (fun x ↦ a * f x + b * g x) = fun x ↦
      a * taylorTrunc k f x + b * taylorTrunc k g x := by
  rw [← D3_1_eval_jet k (fun x ↦ a * f x + b * g x), D3_1_linear k f g hf hg a b,
    ← D3_1_eval_jet k f, ← D3_1_eval_jet k g]
  funext y
  unfold Poly.eval
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Taylor truncation is additive on smooth functions. -/
private theorem L3_7_b3_aux2 (l : ℕ) (f g : ℝ^2 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    taylorTrunc l (fun x ↦ f x + g x) = fun x ↦ taylorTrunc l f x + taylorTrunc l g x := by
  simpa using taylorTrunc_linear l f g (hf.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top)) 1 1

/-- Advection under an invertible linear change of variables: `(Q · ∇h)(Φ x)` equals the advection
of `h ∘ Φ` by the pulled back field `y ↦ Φ⁻¹ Q (Φ y)` at `x`. -/
theorem advect_linMap_eq (h : ℝ^2 → ℝ) (hh : ContDiff ℝ 1 h) (Q : ℝ^2 → ℝ^2)
    (Φm : Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : Matrix.det Φm ≠ 0) (x : ℝ^2) :
    advect Q h (linMap Φm x) =
      advect (fun y ↦ linMap Φm⁻¹ (Q (linMap Φm y))) (fun y ↦ h (linMap Φm y)) x := by
  have hlinear : IsLinearMap ℝ (linMap Φm) := by
    constructor
    · intro a b; ext i; fin_cases i <;> simp [linMap] <;> ring
    · intro c a; ext i; fin_cases i <;> simp [linMap] <;> ring
  set L : ℝ^2 →L[ℝ] (ℝ^2) := LinearMap.toContinuousLinearMap (IsLinearMap.mk' (linMap Φm) hlinear)
  have hLapp : ∀ y : ℝ^2, L y = linMap Φm y := fun _ ↦ rfl
  have hfd : ∀ (y v : ℝ^2), fderiv ℝ h y v = v 0 * ∂[0] h y + v 1 * ∂[1] h y :=
    fun y v ↦ (fderiv_apply_eq_sum_smul_partialDeriv h y v).trans (Fin.sum_univ_two _)
  have hpd : ∀ m : Fin 2, ∂[m] (fun y ↦ h (linMap Φm y)) x =
      Φm 0 m * ∂[0] h (linMap Φm x) + Φm 1 m * ∂[1] h (linMap Φm x) := by
    intro m
    have hc : (fun y ↦ h (linMap Φm y)) = h ∘ ⇑L := rfl
    rw [PDE.partialDeriv, hc, fderiv_comp x ((hh.differentiable one_ne_zero) _) L.differentiableAt,
        L.fderiv,
      ContinuousLinearMap.comp_apply, hfd]
    simp only [hLapp]
    fin_cases m <;> simp [linMap]
  have hw : ∀ m : Fin 2, linMap Φm⁻¹ (Q (linMap Φm x)) m =
      Φm⁻¹ m 0 * Q (linMap Φm x) 0 + Φm⁻¹ m 1 * Q (linMap Φm x) 1 := by
    intro m; fin_cases m <;> simp [linMap]
  have hmul : Φm * Φm⁻¹ = 1 := Matrix.mul_nonsing_inv Φm (isUnit_iff_ne_zero.mpr hΦ)
  have h00 := congrFun (congrFun hmul 0) 0
  have h01 := congrFun (congrFun hmul 0) 1
  have h10 := congrFun (congrFun hmul 1) 0
  have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false] at h00 h01 h10 h11
  simp only [advect, hpd, hw]
  linear_combination (-(Q (linMap Φm x) 0 * ∂[0] h (linMap Φm x))) * h00 +
    (-(Q (linMap Φm x) 1 * ∂[0] h (linMap Φm x))) * h01 +
    (-(Q (linMap Φm x) 0 * ∂[1] h (linMap Φm x))) * h10 +
    (-(Q (linMap Φm x) 1 * ∂[1] h (linMap Φm x))) * h11

/-- A polynomial function composed with a linear map is smooth. -/
theorem contDiff_eval_linMap {l' : ℕ} (H : Poly l') (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Poly.eval H (linMap A x)) := by
  have hlin : ∀ (x : ℝ^2) (m : Fin 2), linMap A x m = A m 0 * x 0 + A m 1 * x 1 := by
    intro x m; fin_cases m <;> simp [linMap]
  have hy : ∀ m : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ A m 0 * x 0 + A m 1 * x 1) := fun m ↦
    (contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1))
  unfold Poly.eval
  simp only [hlin]
  exact ContDiff.sum fun ij _ ↦ ((contDiff_const.mul ((hy 0).pow _)).mul ((hy 1).pow _)).div_const _

/-- Taylor truncation at degree `l` does not change the jet of order `l`. -/
private theorem L3_7_b_aux4 (l : ℕ) (F : ℝ^2 → ℝ) : jet l (taylorTrunc l F) = jet l F := by
  funext ij
  simp only [jet]
  rw [D3_1_jet, ite_eq_left ij.property]

/-- The jet of order `l` of `(T_l H) ∘ A` is that of `H ∘ A`, for a polynomial function `H`. -/
theorem jet_taylorTrunc_comp_linMap (l l' : ℕ) (H : Poly l') (A : Matrix (Fin 2) (Fin 2) ℝ) :
    jet l (fun x ↦ taylorTrunc l (Poly.eval H) (linMap A x)) =
      jet l (fun x ↦ Poly.eval H (linMap A x)) := by
  rw [← LA8, L3_7_b_aux4]

/-- The jet of order `l` of `c f` is `c` times the jet of `f`. -/
theorem jet_const_mul (l : ℕ) (c : ℝ) (f : ℝ^2 → ℝ) : jet l (fun x ↦ c * f x) = c • jet l f := by
  funext ij
  simp only [jet, mixedPartial, Pi.smul_apply, smul_eq_mul, iterPartial_const_mul]

/-- The jet of a triple sum of multiples of monomials is the same sum of multiples of their jets. -/
theorem jet_sum_monom (l : ℕ) {ι : Type*} (s1 : Finset ι) (s2 s3 : ι → Finset ℕ) (c : ι → ℕ → ℕ → ℝ)
    (p q : ι → ℕ → ℕ → ℕ) :
    jet l (fun x ↦ ∑ i ∈ s1, ∑ a ∈ s2 i, ∑ b ∈ s3 i, c i a b * monom (p i a b) (q i a b) x) =
      ∑ i ∈ s1, ∑ a ∈ s2 i, ∑ b ∈ s3 i, c i a b • jet l (monom (p i a b) (q i a b)) := by
  funext ij
  simp only [jet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [mixedPartial_finset_sum _ _ (fun i _ ↦ ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mixedPartial_finset_sum _ _ (fun a _ ↦ ContDiff.sum fun b _ ↦ const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mixedPartial_finset_sum _ _ (fun b _ ↦ const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  unfold mixedPartial
  rw [iterPartial_const_mul]

/-- Truncating a triple sum of monomials of degree at most `L` at degree `L` changes nothing. -/
private theorem L3_7_b_aux7 (L n : ℕ) {ι : Type*} (s3 : Finset ι) (c : ℕ → ℕ → ι → ℝ)
    (p q : ℕ → ℕ → ι → ℕ)
    (h : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (a + 1), ∀ i ∈ s3, p a b i + q a b i ≤ L) :
    taylorTrunc L (fun y ↦ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (a + 1), ∑ i ∈ s3,
        c a b i * monom (p a b i) (q a b i) y) =
      fun y ↦ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (a + 1), ∑ i ∈ s3,
        c a b i * monom (p a b i) (q a b i) y := by
  rw [LA8_aux1 L (Finset.range (n + 1))
    (fun a y ↦ ∑ b ∈ Finset.range (a + 1), ∑ i ∈ s3, c a b i * monom (p a b i) (q a b i) y)
    (fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun i _ ↦ const_mul_monom_contDiff _ _ _)]
  funext y
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [LA8_aux1 L (Finset.range (a + 1)) (fun b y ↦ ∑ i ∈ s3, c a b i * monom (p a b i) (q a b i) y)
    (fun b _ ↦ ContDiff.sum fun i _ ↦ const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [taylorTrunc_sum_monom L s3 (c a b) (p a b) (q a b) (fun i hi ↦ Or.inl (h a ha b hb i hi))]

/-- The advection of a polynomial of degree `l` by the Taylor polynomial of degree `k'` of a field
is a polynomial of degree at most `k' + l`, so truncation at that degree leaves it unchanged. -/
theorem taylorTrunc_advect_poly (k' l : ℕ) (v : ℝ^2 → ℝ^2) (G : Poly l) :
    taylorTrunc (k' + l) (advect (taylorTruncVec k' v) (Poly.eval G)) =
      advect (taylorTruncVec k' v) (Poly.eval G) := by
  have hTV : ∀ (y : ℝ^2) (m : Fin 2), taylorTruncVec k' v y m =
      taylorTrunc k' (fun y ↦ v y m) y := by
    intro y m; fin_cases m <;> simp [taylorTruncVec]
  have he : Poly.eval G = fun y ↦
      ∑ ij : Idx l, (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
      monom ij.val.1 ij.val.2 y := by
    funext y; unfold Poly.eval monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd0 : ∂[0] (Poly.eval G) = fun y ↦ ∑ ij : Idx l,
      (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (((ij.val.1 : ℕ) : ℝ) * monom ((ij.val.1 : ℕ) - 1) ij.val.2 y) := by
    rw [he, partialDeriv_finset_sum _ _ (fun _ _ ↦ (monom_differentiable _ _).const_mul _)]
    funext y; simp only [partialDeriv_const_mul, partialDeriv_zero_monom]
  have hd1 : ∂[1] (Poly.eval G) = fun y ↦ ∑ ij : Idx l,
      (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (((ij.val.2 : ℕ) : ℝ) * monom ij.val.1 ((ij.val.2 : ℕ) - 1) y) := by
    rw [he, partialDeriv_finset_sum _ _ (fun _ _ ↦ (monom_differentiable _ _).const_mul _)]
    funext y; simp only [partialDeriv_const_mul, partialDeriv_one_monom]
  have hA : advect (taylorTruncVec k' v) (Poly.eval G) = fun y ↦
      (∑ a ∈ Finset.range (k' + 1), ∑ b ∈ Finset.range (a + 1), ∑ ij : Idx l,
        (mixedPartial b (a - b) (fun y ↦ v y 0) 0 /
          ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
          (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            ((ij.val.1 : ℕ) : ℝ)) *
            monom (b + ((ij.val.1 : ℕ) - 1)) (a - b + (ij.val.2 : ℕ)) y) +
      (∑ a ∈ Finset.range (k' + 1), ∑ b ∈ Finset.range (a + 1), ∑ ij : Idx l,
        (mixedPartial b (a - b) (fun y ↦ v y 1) 0 /
          ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
          (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            ((ij.val.2 : ℕ) : ℝ)) *
            monom (b + (ij.val.1 : ℕ)) (a - b + ((ij.val.2 : ℕ) - 1)) y) := by
    funext y
    simp only [advect, hTV, taylorTrunc_eq_sum_monom, hd0, hd1]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun ij _ ↦ by
        simp only [monom]; ring)
      (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun ij _ ↦ by
        simp only [monom]; ring)
  have h7a : taylorTrunc (k' + l) (fun y ↦ ∑ a ∈ Finset.range (k' + 1),
      ∑ b ∈ Finset.range (a + 1), ∑ ij : Idx l,
        (mixedPartial b (a - b) (fun y ↦ v y 0) 0 /
          ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
          (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            ((ij.val.1 : ℕ) : ℝ)) *
            monom (b + ((ij.val.1 : ℕ) - 1)) (a - b + (ij.val.2 : ℕ)) y) = fun y ↦
            ∑ a ∈ Finset.range (k' + 1), ∑ b ∈ Finset.range (a + 1), ∑ ij : Idx l,
        (mixedPartial b (a - b) (fun y ↦ v y 0) 0 /
          ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
          (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            ((ij.val.1 : ℕ) : ℝ)) *
            monom (b + ((ij.val.1 : ℕ) - 1)) (a - b + (ij.val.2 : ℕ)) y :=
    L3_7_b_aux7 (k' + l) k' Finset.univ
      (fun a b (ij : Idx l) ↦ mixedPartial b (a - b) (fun y ↦ v y 0) 0 /
        ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
        (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          ((ij.val.1 : ℕ) : ℝ))
      (fun a b (ij : Idx l) ↦ b + ((ij.val.1 : ℕ) - 1)) (fun a b (ij : Idx l) ↦ a - b +
        (ij.val.2 : ℕ))
      (by intro a ha b hb ij _; simp only [Finset.mem_range] at ha hb; have := ij.property; omega)
  have h7b : taylorTrunc (k' + l) (fun y ↦ ∑ a ∈ Finset.range (k' + 1),
      ∑ b ∈ Finset.range (a + 1), ∑ ij : Idx l,
        (mixedPartial b (a - b) (fun y ↦ v y 1) 0 /
          ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
          (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            ((ij.val.2 : ℕ) : ℝ)) *
            monom (b + (ij.val.1 : ℕ)) (a - b + ((ij.val.2 : ℕ) - 1)) y) = fun y ↦
            ∑ a ∈ Finset.range (k' + 1), ∑ b ∈ Finset.range (a + 1), ∑ ij : Idx l,
        (mixedPartial b (a - b) (fun y ↦ v y 1) 0 /
          ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
          (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            ((ij.val.2 : ℕ) : ℝ)) *
            monom (b + (ij.val.1 : ℕ)) (a - b + ((ij.val.2 : ℕ) - 1)) y :=
    L3_7_b_aux7 (k' + l) k' Finset.univ
      (fun a b (ij : Idx l) ↦ mixedPartial b (a - b) (fun y ↦ v y 1) 0 /
        ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) *
        (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          ((ij.val.2 : ℕ) : ℝ))
      (fun _ b (ij : Idx l) ↦ b + (ij.val.1 : ℕ)) (fun a b (ij : Idx l) ↦ a - b +
        ((ij.val.2 : ℕ) - 1))
      (by intro a ha b hb ij _; simp only [Finset.mem_range] at ha hb; have := ij.property; omega)
  rw [hA, L3_7_b3_aux2 _ _ _
    (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun ij _ ↦
      const_mul_monom_contDiff _ _ _)
    (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun ij _ ↦
      const_mul_monom_contDiff _ _ _),
    h7a, h7b]

/-- `T_k ((T_k' g) ∘ A) = (T_(min k k') g) ∘ A` for a linear map `A`. -/
theorem taylorTrunc_taylorTrunc_comp_linMap (k k' : ℕ) (g : ℝ^2 → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    taylorTrunc k (fun x ↦ taylorTrunc k' g (linMap A x)) = fun x ↦
      taylorTrunc (min k k') g (linMap A x) := by
  rw [show taylorTrunc k' g = Poly.eval (jet k' g) from (D3_1_eval_jet k' g).symm,
      LA8, D3_1_eval_jet,
    D3_1_min]

/-- The polynomial `G r` composed with the linear map `Φ r`, expanded by the binomial theorem
into monomials, a step of `conjJet_solvesTrunc`. -/
private theorem conjJet_solvesTrunc_auxE (l : ℕ) (G : ℝ → Poly l)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (x : ℝ^2) :
    (G r).eval (linMap (Φ r) x) =
      ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) *
        monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x := by
  have he' : ∀ (P : Poly l) (y : ℝ^2), Poly.eval P y = ∑ ij : Idx l,
      (P ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
      monom ij.val.1 ij.val.2 y := by
    intro P y; unfold Poly.eval monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmon : ∀ (Am : Matrix (Fin 2) (Fin 2) ℝ) (i j : ℕ) (x : ℝ^2), monom i j (linMap Am x) =
      (Am 0 0 * x 0 + Am 0 1 * x 1) ^ i * (Am 1 0 * x 0 + Am 1 1 * x 1) ^ j := by
    intro Am i j x; simp [monom, linMap]
  rw [he' (G r)]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [hmon, add_pow, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [monom]; ring

/-- The conjugated jet as a sum of coefficients times jets of monomials, a step of
`conjJet_solvesTrunc`. -/
private theorem conjJet_solvesTrunc_auxF (l : ℕ) (G : ℝ → Poly l)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    conjJet l G Φ r =
      ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) •
        jet l (monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))) := by
  unfold conjJet
  rw [show (fun x ↦ (G r).eval (linMap (Φ r) x)) = fun x ↦
      ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
      ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) *
      monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x
    from funext (conjJet_solvesTrunc_auxE l G Φ r)]
  exact jet_sum_monom l Finset.univ (fun ij : Idx l ↦ Finset.range ((ij.val.1 : ℕ) + 1))
    (fun ij : Idx l ↦ Finset.range ((ij.val.2 : ℕ) + 1)) (fun (ij : Idx l) a b ↦
      (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
      (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
      (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)))
    (fun (_ : Idx l) a b ↦ a + b) (fun (ij : Idx l) a b ↦ (ij.val.1 : ℕ) - a +
      ((ij.val.2 : ℕ) - b))

/-- The jet of the transported advection terms is minus the jet of the advection by `wField`, a
step of `conjJet_solvesTrunc`. -/
private theorem conjJet_solvesTrunc_auxJ (k l : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (G : ℝ → Poly l)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (hdetne : (Φ s).det ≠ 0) :
    jet l (fun x : ℝ^2 ↦
      -(Poly.eval (jet l (advect (taylorTruncVec k (u s)) (G s).eval)) (linMap (Φ s) x)) +
        advect (taylorTruncVec 1 (u s)) (G s).eval (linMap (Φ s) x)) =
      -(jet l (advect (wField k u Φ s) (fun y ↦ (G s).eval (linMap (Φ s) y)))) := by
  have htop : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by norm_num
  obtain ⟨Hk, hAk⟩ : ∃ H : Poly (k + l), Poly.eval H = advect (taylorTruncVec k (u s)) (G s).eval :=
    ⟨_, by rw [D3_1_eval_jet, taylorTrunc_advect_poly]⟩
  obtain ⟨H1, hA1⟩ : ∃ H : Poly (1 + l), Poly.eval H = advect (taylorTruncVec 1 (u s)) (G s).eval :=
    ⟨_, by rw [D3_1_eval_jet, taylorTrunc_advect_poly]⟩
  have hC1 : ContDiff ℝ 1 (G s).eval := by
    rw [show (G s).eval = fun y ↦
        ∑ ij : Idx l, (G s ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        monom ij.val.1 ij.val.2 y from D3_2_equiv_aux1 (G s)]
    exact (ContDiff.sum fun _ _ ↦ const_mul_monom_contDiff _ _ _).of_le (htop 1)
  have hsmk : ContDiff ℝ l (fun x ↦ taylorTrunc l (Poly.eval Hk) (linMap (Φ s) x)) := by
    rw [← D3_1_eval_jet]; exact (contDiff_eval_linMap _ _).of_le (htop l)
  have hsmk' : ContDiff ℝ l (fun x ↦ Poly.eval Hk (linMap (Φ s) x)) :=
    (contDiff_eval_linMap _ _).of_le (htop l)
  have hsm1 : ContDiff ℝ l (fun x ↦ Poly.eval H1 (linMap (Φ s) x)) :=
    (contDiff_eval_linMap _ _).of_le (htop l)
  have hptw : ∀ x : ℝ^2, -1 * Poly.eval Hk (linMap (Φ s) x) + 1 * Poly.eval H1 (linMap (Φ s) x) =
      -1 * advect (wField k u Φ s) (fun y ↦ (G s).eval (linMap (Φ s) y)) x := by
    intro x
    rw [hAk, hA1]
    have hb := advect_linMap_eq (G s).eval hC1 (fun z ↦
        taylorTruncVec k (u s) z - taylorTruncVec 1 (u s) z) (Φ s) hdetne x
    have hw : advect (wField k u Φ s) (fun y ↦ (G s).eval (linMap (Φ s) y)) x =
        advect (fun y ↦
          linMap (Φ s)⁻¹ ((fun z ↦ taylorTruncVec k (u s) z -
            taylorTruncVec 1 (u s) z) (linMap (Φ s) y)))
          (fun y ↦ (G s).eval (linMap (Φ s) y)) x := rfl
    rw [hw, ← hb]
    simp only [advect, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  rw [← hAk, ← hA1, D3_1_eval_jet]
  have e1 : (fun x : ℝ^2 ↦ -(taylorTrunc l (Poly.eval Hk) (linMap (Φ s) x)) +
      Poly.eval H1 (linMap (Φ s) x)) =
      fun x ↦ -1 * taylorTrunc l (Poly.eval Hk) (linMap (Φ s) x) +
        1 * Poly.eval H1 (linMap (Φ s) x) := by
    norm_num
  rw [e1, D3_1_linear l _ _ hsmk hsm1, jet_taylorTrunc_comp_linMap,
      ← D3_1_linear l _ _ hsmk' hsm1,
    show (fun x ↦ -1 * Poly.eval Hk (linMap (Φ s) x) + 1 * Poly.eval H1 (linMap (Φ s) x)) =
      fun x ↦ -1 * advect (wField k u Φ s) (fun y ↦ (G s).eval (linMap (Φ s) y))
        x from funext hptw,
    jet_const_mul, neg_one_smul]

/-- The velocity `wField k u Φ s` is its own Taylor truncation of order `k`, a step of
`conjJet_solvesTrunc`. -/
private theorem conjJet_solvesTrunc_auxW (k : ℕ) (hk : 1 ≤ k) (u : ℝ → ℝ^2 → ℝ^2)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    taylorTruncVec k (wField k u Φ s) = wField k u Φ s := by
  have htop : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by norm_num
  have hTsm' : ∀ (k' : ℕ) (n : Fin 2), ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ taylorTrunc k' (fun y ↦ u s y n) (linMap (Φ s) x)) := by
    intro k' n; rw [← D3_1_eval_jet]; exact contDiff_eval_linMap _ _
  have hTsm : ∀ (k' : ℕ) (n : Fin 2),
      ContDiff ℝ k (fun x ↦ taylorTrunc k' (fun y ↦ u s y n) (linMap (Φ s) x)) :=
    fun k' n ↦ (hTsm' k' n).of_le (htop k)
  have hWm : ∀ m : Fin 2, (fun x ↦ wField k u Φ s x m) = fun x ↦ ∑ n : Fin 2,
      ((Φ s)⁻¹ m n * taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x)) := by
    intro m; funext x
    fin_cases m <;> simp [wField, linMap, taylorTruncVec, Fin.sum_univ_two] <;> ring
  have hPkW : ∀ m : Fin 2, taylorTrunc k (fun x ↦ wField k u Φ s x m) = fun x ↦
      wField k u Φ s x m := by
    intro m
    rw [hWm m, LA8_aux1 k Finset.univ
      (fun n x ↦ (Φ s)⁻¹ m n * taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x))
      (fun n _ ↦ (contDiff_const.mul (hTsm' k n)).add (contDiff_const.mul (hTsm' 1 n)))]
    funext x
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [taylorTrunc_linear k _ _ (hTsm k n) (hTsm 1 n), taylorTrunc_taylorTrunc_comp_linMap,
        taylorTrunc_taylorTrunc_comp_linMap,
        min_self, min_eq_right hk]
  funext x; ext m
  fin_cases m
  · change taylorTrunc k (fun y ↦ wField k u Φ s y 0) x = wField k u Φ s x 0
    rw [hPkW 0]
  · change taylorTrunc k (fun y ↦ wField k u Φ s y 1) x = wField k u Φ s x 1
    rw [hPkW 1]

/-- Conjugation by the linearised flow: for an odd `C^k` velocity with continuous jets and a
solution `G` of the truncated equation with data the jet of `θ · x` at `T`, the conjugated jet
`conjJet l G Φ` solves the truncated equation for the velocity `wField k u Φ` and has the same
data at `T`. -/
theorem conjJet_solvesTrunc (k l : ℕ) (hk : 1 ≤ k) (u : ℝ → ℝ^2 → ℝ^2) (t T : ℝ)
    (hodd : OddVelocity u (uIcc t T))
    (hCk : ∀ s ∈ uIcc t T, ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u s x m))
    (hcont : JetsContinuousOn k u (uIcc t T))
    (G : ℝ → Poly l) (hG : SolvesTrunc k l u (uIcc t T) G) (θ : ℝ^2)
    (hdat : G T = jet l (linForm θ))
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hΦ : IsFundamental (fun s ↦ jacobianAtZero (u s)) T Φ (uIcc t T)) :
    SolvesTrunc k l (wField k u Φ) (uIcc t T) (conjJet l G Φ) ∧
    conjJet l G Φ T = jet l (linForm θ) := by
  have h0 : ∀ s ∈ uIcc t T, u s 0 = 0 := fun s hs ↦ by ext m; exact (hodd s hs m).apply_zero
  have hT : T ∈ uIcc t T := right_mem_uIcc
  refine ⟨fun s hs ↦ ?_, ?_⟩
  swap
  · have h1 : ∀ x : ℝ^2, linMap (Φ T) x = x := by
      intro x; rw [hΦ.1]; ext i; fin_cases i <;> simp [linMap]
    unfold conjJet
    simp only [h1, hdat, D3_1_eval_jet]
    exact L3_7_b_aux4 l (linForm θ)
  by_cases htT : t = T
  · subst htT
    exact HasFDerivWithinAt.of_subsingleton (by rw [uIcc_self]; exact Set.subsingleton_singleton)
  have hud : UniqueDiffWithinAt ℝ (uIcc t T) s := uniqueDiffOn_Icc (min_lt_max.mpr htT) s hs
  have hBex : ∀ i j : Fin 2, ∃ B : ℝ, ∀ r ∈ uIcc t T, |Φ r i j| ≤ B := by
    intro i j
    have hc : ContinuousOn (fun r ↦ Φ r i j) (uIcc t T) :=
      fun r hr ↦ (hΦ.2 r hr i j).continuousWithinAt
    obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
    exact ⟨B, fun r hr ↦ by simpa [Real.norm_eq_abs] using hB r hr⟩
  choose B hB using hBex
  obtain ⟨-, hdet, -⟩ := fundamental_hasDeriv_det_pos k hk u t T hodd hcont Φ hΦ (∑ i : Fin 2,
      ∑ j : Fin 2, |B i j|)
    (fun r hr i j ↦ (hB i j r hr).trans ((le_abs_self (B i j)).trans
      ((Finset.single_le_sum (f := fun j ↦ |B i j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin 2, |B i j|)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)))))
  have hdetne : (Φ s).det ≠ 0 := (hdet s hs).ne'
  have hGd : ∀ ij : Idx l, HasDerivWithinAt (fun r ↦ G r ij) (truncField k l u s (G s) ij)
      (uIcc t T) s :=
    fun ij ↦ hasDerivWithinAt_pi.mp (hG s hs) ij
  have hΦd := hΦ.2 s hs
  have hE : ∀ (ij : Idx l) (a b : ℕ), ∃ E' : ℝ,
      HasDerivWithinAt (fun r ↦
        (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) E'
      (uIcc t T) s :=
    fun ij a b ↦ ⟨_, (((hGd ij).div_const _).fun_mul ((((hΦd 0 0).fun_pow _).fun_mul
      ((hΦd 0 1).fun_pow _)).mul_const _)).fun_mul ((((hΦd 1 0).fun_pow _).fun_mul
      ((hΦd 1 1).fun_pow _)).mul_const _)⟩
  have hEd : ∀ (ij : Idx l) (a b : ℕ),
      HasDerivWithinAt (fun r ↦
        (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)))
      (derivWithin (fun r ↦ (G r ij / ((Nat.factorial ij.val.1 : ℝ) *
        (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) *
          ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T) s)
        (uIcc t T) s :=
    fun ij a b ↦ (hE ij a b).choose_spec.differentiableWithinAt.hasDerivWithinAt
  have hsum : HasDerivWithinAt (fun r ↦ ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
      ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
      ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) •
      jet l (monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))))
      (∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦ (G r ij / ((Nat.factorial ij.val.1 : ℝ) *
          (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) • jet l (monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)))) (uIcc t T) s :=
    HasDerivWithinAt.fun_sum fun ij _ ↦ HasDerivWithinAt.fun_sum fun a _ ↦
      HasDerivWithinAt.fun_sum fun b _ ↦ (hEd ij a b).smul_const _
  have hderF := hsum.congr_of_mem (fun r _ ↦ conjJet_solvesTrunc_auxF l G Φ r) hs
  have hpt : ∀ x : ℝ^2, HasDerivWithinAt (fun r ↦ (G r).eval (linMap (Φ r) x))
      (∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦ (G r ij / ((Nat.factorial ij.val.1 : ℝ) *
          (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) * monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x) (uIcc t T) s := by
    intro x
    have hsx : HasDerivWithinAt (fun r ↦ ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        ((G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) *
        monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x)
        (∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
          ((ij.val.2 : ℕ) + 1),
          (derivWithin (fun r ↦
            (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
            (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) *
              ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
          s) * monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x) (uIcc t T) s :=
      HasDerivWithinAt.fun_sum fun ij _ ↦ HasDerivWithinAt.fun_sum fun a _ ↦
        HasDerivWithinAt.fun_sum fun b _ ↦ (hEd ij a b).mul_const _
    exact hsx.congr_of_mem (fun r _ ↦ conjJet_solvesTrunc_auxE l G Φ r x) hs
  have hD : (fun x : ℝ^2 ↦ ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
      ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
      (derivWithin (fun r ↦ (G r ij / ((Nat.factorial ij.val.1 : ℝ) *
        (Nat.factorial ij.val.2 : ℝ))) *
        (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
        (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)))
          (uIcc t T) s) *
      monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x) = fun x ↦
      -(Poly.eval (jet l (advect (taylorTruncVec k (u s)) (G s).eval)) (linMap (Φ s) x)) +
        advect (taylorTruncVec 1 (u s)) (G s).eval (linMap (Φ s) x) :=
    funext fun x ↦ UniqueDiffWithinAt.eq_deriv _ hud (hpt x)
      (hasDerivWithinAt_eval_linMap k l u t T h0 G hG Φ hΦ s hs x)
  have hJD := conjJet_solvesTrunc_auxJ k l u G Φ s hdetne
  have hPkWvec := conjJet_solvesTrunc_auxW k hk u Φ s
  have hevalF : Poly.eval (conjJet l G Φ s) = (fun y ↦ (G s).eval (linMap (Φ s) y)) := by
    unfold conjJet
    rw [D3_1_eval_jet, LA8]
    funext y
    rw [← D3_1_eval_jet l (Poly.eval (G s)), D3_1_jet_eval]
  refine hderF.congr_deriv ?_
  calc ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦ (G r ij / ((Nat.factorial ij.val.1 : ℝ) *
          (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) • jet l (monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)))
      = jet l (fun x : ℝ^2 ↦ ∑ ij : Idx l, ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
        ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
        (derivWithin (fun r ↦ (G r ij / ((Nat.factorial ij.val.1 : ℝ) *
          (Nat.factorial ij.val.2 : ℝ))) *
          (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T)
        s) * monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x) :=
        (jet_sum_monom l Finset.univ (fun ij : Idx l ↦ Finset.range ((ij.val.1 : ℕ) + 1))
          (fun ij : Idx l ↦ Finset.range ((ij.val.2 : ℕ) + 1)) (fun (ij : Idx l) a b ↦
            derivWithin (fun r ↦
              (G r ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (Φ r 0 0 ^ a * Φ r 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (Φ r 1 0 ^ b * Φ r 1 1 ^ ((ij.val.2 : ℕ) - b) *
                ((ij.val.2 : ℕ).choose b : ℝ))) (uIcc t T) s)
          (fun (_ : Idx l) a b ↦ a + b) (fun (ij : Idx l) a b ↦
            (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b))).symm
    _ = jet l (fun x : ℝ^2 ↦
        -(Poly.eval (jet l (advect (taylorTruncVec k (u s)) (G s).eval)) (linMap (Φ s) x)) +
        advect (taylorTruncVec 1 (u s)) (G s).eval (linMap (Φ s) x)) := by rw [hD]
    _ = -(jet l (advect (wField k u Φ s) (fun y ↦ (G s).eval (linMap (Φ s) y)))) := hJD
    _ = truncField k l (wField k u Φ) s (conjJet l G Φ s) := by rw [D3_2_equiv, hPkWvec, hevalF]

/-- The components of `wField` written as sums over the components of `u`, with the entries of
`Φ(s)⁻¹` as coefficients. -/
theorem LA9_i_auxW (k : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (s : ℝ) (m : Fin 2) :
    (fun x ↦ wField k u Φ s x m) = fun x ↦ ∑ n : Fin 2,
      ((Φ s)⁻¹ m n * taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x)) := by
  funext x
  fin_cases m <;> simp [wField, linMap, taylorTruncVec, Fin.sum_univ_two] <;> ring

/-- `x ↦ T_k' g (A x)` is smooth for every linear map `A`. -/
theorem LA9_i_auxT (k' : ℕ) (g : ℝ^2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ taylorTrunc k' g (linMap A x)) := by
  rw [← D3_1_eval_jet]; exact contDiff_eval_linMap _ _

/-- Each component of `wField k u Φ s` equals its own Taylor polynomial of degree `k`. -/
private theorem LA9_i_auxP (k : ℕ) (hk : 1 ≤ k) (u : ℝ → ℝ^2 → ℝ^2)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (m : Fin 2) : taylorTrunc k (fun x ↦ wField k u Φ s x m) = fun x ↦ wField k u Φ s x m := by
  have htop : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [LA9_i_auxW, LA8_aux1 k Finset.univ
    (fun n x ↦ (Φ s)⁻¹ m n * taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x) +
      (-(Φ s)⁻¹ m n) * taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x))
    (fun n _ ↦ (contDiff_const.mul (LA9_i_auxT k _ _)).add (contDiff_const.mul (LA9_i_auxT 1 _ _)))]
  funext x
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [taylorTrunc_linear k _ _ ((LA9_i_auxT k _ _).of_le htop) ((LA9_i_auxT 1 _ _).of_le htop),
    taylorTrunc_taylorTrunc_comp_linMap, taylorTrunc_taylorTrunc_comp_linMap, min_self,
      min_eq_right hk]

/-- A mixed partial of order `p + q` at the origin of `(T_k' g) ∘ A` only sees the Taylor
polynomial of `g` of degree `min (p + q) k'`. -/
theorem LA9_i_auxM (k' : ℕ) (g : ℝ^2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℕ) :
    mixedPartial p q (fun x ↦ taylorTrunc k' g (linMap A x)) 0 =
      mixedPartial p q (fun x ↦ taylorTrunc (min (p + q) k') g (linMap A x)) 0 := by
  rw [← taylorTrunc_taylorTrunc_comp_linMap (p + q) k' g A, D3_1_jet, ite_eq_left le_rfl]

/-- Mixed partials at the origin are linear on smooth functions. -/
theorem LA9_i_auxL (a b : ℕ) (c d : ℝ) (f g : ℝ^2 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    mixedPartial a b (fun x ↦ c * f x + d * g x) 0 = c * mixedPartial a b f 0 +
      d * mixedPartial a b g 0 :=
  iterPartial_comb f g hf hg c d _ 0

/-- An odd `C^k` function with `k ≥ 2` has no quadratic Taylor terms: `T_2 g = T_1 g`. -/
private theorem LA9_i_auxO (g : ℝ^2 → ℝ) (k : ℕ) (hk : 2 ≤ k) (hg : ContDiff ℝ k g) (ho : IsOdd g) :
    taylorTrunc 2 g = taylorTrunc 1 g := by
  funext x
  unfold taylorTrunc
  conv_lhs => rw [Finset.sum_range_succ]
  rw [show (1 : ℕ) + 1 = 2 from rfl, add_eq_left]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  rw [mixedPartial_zero_of_isOdd hg ho j (2 - j) (by omega) ⟨1, by omega⟩, mul_zero]

/-- For an odd `C^k` velocity, the field `wField k u Φ s` is smooth, equals its own Taylor
polynomial of degree `k`, and has vanishing jets of order at most two. -/
theorem LA9_i (k : ℕ) (hk : 1 ≤ k) (u : ℝ → ℝ^2 → ℝ^2) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (hodd : ∀ m : Fin 2, IsOdd (fun x ↦ u s x m))
    (hCk : ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u s x m)) :
    (∀ m : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ wField k u Φ s x m)) ∧
      (∀ x : ℝ^2, taylorTruncVec k (wField k u Φ s) x = wField k u Φ s x) ∧
      ∀ (m : Fin 2) (p q : ℕ), p + q ≤ 2 → vjet (wField k u Φ s) m p q = 0 := by
  have hT : ∀ (k' : ℕ) (n : Fin 2), ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ taylorTrunc k' (fun y ↦ u s y n) (linMap (Φ s) x)) :=
    fun k' n ↦ LA9_i_auxT k' _ _
  have hsm : ∀ m n : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      (Φ s)⁻¹ m n * taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x)) :=
    fun m n ↦ (contDiff_const.mul (hT k n)).add (contDiff_const.mul (hT 1 n))
  refine ⟨?_, ?_, ?_⟩
  · intro m; rw [LA9_i_auxW]; exact ContDiff.sum fun n _ ↦ hsm m n
  · intro x; ext m
    fin_cases m
    · change taylorTrunc k (fun y ↦ wField k u Φ s y 0) x = wField k u Φ s x 0
      rw [LA9_i_auxP k hk]
    · change taylorTrunc k (fun y ↦ wField k u Φ s y 1) x = wField k u Φ s x 1
      rw [LA9_i_auxP k hk]
  · intro m p q hpq
    unfold vjet
    rw [LA9_i_auxW, mixedPartial_finset_sum _ _ (fun n _ ↦ hsm m n)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [LA9_i_auxL _ _ _ _ _ _ (hT k n) (hT 1 n), LA9_i_auxM k, LA9_i_auxM 1]
    rcases Nat.lt_or_ge (p + q) 2 with h | h
    · rw [min_eq_left (by omega : p + q ≤ k), min_eq_left (by omega : p + q ≤ 1)]; ring
    · have h2 : p + q = 2 := by omega
      rw [h2]
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        rw [show min 2 1 = 1 from rfl]; ring
      · rw [min_eq_left hk2, show min 2 1 = 1 from rfl,
            LA9_i_auxO (fun y ↦ u s y n) k hk2 (hCk n) (hodd n)]
        ring

/-- The Taylor polynomial of degree one of an odd function is odd. -/
theorem LA9_ii_aux1 (g : ℝ^2 → ℝ) (ho : IsOdd g) : IsOdd (taylorTrunc 1 g) := by
  intro x
  have h0 : mixedPartial 0 0 g 0 = 0 := by
    simpa [mixedPartial, iteratedPartialDeriv_word] using ho.apply_zero
  simp [taylorTrunc, Finset.sum_range_succ, h0]
  ring

/-- For an odd `C^k` velocity, the field `wField k u Φ s` is odd and its jets of even order up to
`k` vanish. -/
theorem LA9_ii (k : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (hodd : ∀ m : Fin 2, IsOdd (fun x ↦ u s x m))
    (hCk : ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u s x m)) :
    (∀ m : Fin 2, IsOdd (fun x ↦ wField k u Φ s x m)) ∧
      ∀ (m : Fin 2) (p q : ℕ), Even (p + q) → p + q ≤ k → vjet (wField k u Φ s) m p q = 0 := by
  have hw : ∀ (m : Fin 2) (x : ℝ^2), wField k u Φ s x m = ∑ n : Fin 2,
      ((Φ s)⁻¹ m n * taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x) +
        (-(Φ s)⁻¹ m n) * taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x)) :=
    fun m x ↦ congrFun (LA9_i_auxW k u Φ s m) x
  have hneg : ∀ x : ℝ^2, linMap (Φ s) (-x) = -linMap (Φ s) x := by
    intro x; ext i; fin_cases i <;> simp [linMap] <;> ring
  have hsmooth : ∀ m : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ wField k u Φ s x m) := by
    intro m; rw [LA9_i_auxW]
    exact ContDiff.sum fun n _ ↦
      (contDiff_const.mul (LA9_i_auxT k _ _)).add (contDiff_const.mul (LA9_i_auxT 1 _ _))
  have hoddw : ∀ m : Fin 2, IsOdd (fun x ↦ wField k u Φ s x m) := by
    intro m x
    change wField k u Φ s (-x) m = -wField k u Φ s x m
    rw [hw, hw, hneg, Fin.sum_univ_two, Fin.sum_univ_two,
      D3_1_odd k _ (hCk 0) (hodd 0) _, D3_1_odd k _ (hCk 1) (hodd 1) _,
      LA9_ii_aux1 _ (hodd 0) _, LA9_ii_aux1 _ (hodd 1) _]
    ring
  refine ⟨hoddw, ?_⟩
  intro m p q he hpq
  unfold vjet
  exact mixedPartial_zero_of_isOdd ((hsmooth m).of_le (by exact_mod_cast le_top))
      (hoddw m) p q hpq he

/-- For an odd `C^k` velocity, the moved field `wField k u Φ` and its gradient vanish at the origin
on `J`. -/
theorem LA9_iii (k : ℕ) (hk : 1 ≤ k) (u : ℝ → ℝ^2 → ℝ^2)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (J : Set ℝ)
    (hodd : OddVelocity u J) (hCk : ∀ s ∈ J, ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u s x m)) :
      P1Vanishes (wField k u Φ) J := by
  intro s hs m p q hpq
  exact (LA9_i k hk u Φ s (hodd s hs) (hCk s hs)).2.2 m p q (by omega)

/-- The mixed partial `∂₀^p ∂₁^q` at the origin of `x ↦ H (A x)`, for a polynomial `H`, expanded
by the binomial theorem in the entries of `A`. A step of `LA9_iv_auxB`. -/
private theorem LA9_iv_auxE {l' : ℕ} (H : Poly l') (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℕ) :
    mixedPartial p q (fun x ↦ Poly.eval H (linMap A x)) 0 =
      ∑ ij : Idx l', ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        (if p = a + b ∧ q = (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b) then
          (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)) *
            (Nat.factorial (a + b) : ℝ) *
              (Nat.factorial ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) : ℝ) else 0) := by
  have he' : ∀ y : ℝ^2, Poly.eval H y = ∑ ij : Idx l',
      (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        monom ij.val.1 ij.val.2 y := by
    intro y; unfold Poly.eval monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmon : ∀ (i j : ℕ) (x : ℝ^2), monom i j (linMap A x) =
      (A 0 0 * x 0 + A 0 1 * x 1) ^ i * (A 1 0 * x 0 + A 1 1 * x 1) ^ j := by
    intro i j x; simp [monom, linMap]
  have hexp : (fun x ↦ Poly.eval H (linMap A x)) = fun x ↦
      ∑ ij : Idx l', ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        ((H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
          (A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
          (A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ))) *
          monom (a + b) ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) x := by
    funext x
    rw [he']
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hmon, add_pow, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [monom]; ring
  rw [hexp, mixedPartial_finset_sum _ _ (fun ij _ ↦ ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [mixedPartial_finset_sum _ _ (fun a _ ↦ ContDiff.sum fun b _ ↦ const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mixedPartial_finset_sum _ _ (fun b _ ↦ const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mixedPartial_const_mul_monom_zero]

/-- The bound on one term of the expansion of `LA9_iv_auxE`, by `S M^d 2^d d!` when the term has
degree `d` and zero otherwise. -/
private theorem LA9_iv_auxT {l' : ℕ} (H : Poly l') (A : Matrix (Fin 2) (Fin 2) ℝ)
    (M S : ℝ) (hM : 0 ≤ M)
    (hS : 0 ≤ S) (hA : ∀ i j : Fin 2, |A i j| ≤ M) (p q d : ℕ) (hd : p + q = d)
    (hH : ∀ i j : ℕ, i + j = d → |H.coeff i j| ≤ S) (ij : Idx l') (a b : ℕ)
    (ha : a ∈ Finset.range ((ij.val.1 : ℕ) + 1)) (hb : b ∈ Finset.range ((ij.val.2 : ℕ) + 1)) :
    |(if p = a + b ∧ q = (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b) then
          (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)) *
            (Nat.factorial (a + b) : ℝ) *
              (Nat.factorial ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) : ℝ) else 0)| ≤
      (if (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = d then (1 : ℝ) else 0) *
              (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ)) := by
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  split_ifs with hc hijd
  · obtain ⟨hp, hq⟩ := hc
    have hHij : |H ij| ≤ S := by
      have h := hH ij.val.1 ij.val.2 hijd
      rw [Poly.coeff, dite_eq_left ij.property] at h
      exact h
    have hfac : (Nat.factorial (a + b) : ℝ) *
        (Nat.factorial ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) : ℝ) ≤ Nat.factorial d := by
      rw [← hp, ← hq, ← hd]
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add p q)
    have h1 : |H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))| ≤ S := by
      rw [abs_div,
          abs_of_pos
          (by positivity : (0 : ℝ) < (Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))]
      refine (div_le_self (abs_nonneg _) ?_).trans hHij
      have h1' : (1 : ℝ) ≤ Nat.factorial (ij.val.1 : ℕ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2' : (1 : ℝ) ≤ Nat.factorial (ij.val.2 : ℕ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      nlinarith
    have h2 : |A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)| ≤
        M ^ (ij.val.1 : ℕ) * 2 ^ (ij.val.1 : ℕ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
      have hc2 : (((ij.val.1 : ℕ).choose a : ℕ) : ℝ) ≤ 2 ^ (ij.val.1 : ℕ) := by
        exact_mod_cast Nat.choose_le_two_pow _ _
      calc |A 0 0| ^ a * |A 0 1| ^ ((ij.val.1 : ℕ) - a) * (((ij.val.1 : ℕ).choose a : ℕ) : ℝ)
          ≤ M ^ a * M ^ ((ij.val.1 : ℕ) - a) * 2 ^ (ij.val.1 : ℕ) :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hA 0 0) _)
              (pow_le_pow_left₀ (abs_nonneg _) (hA 0 1) _) (by positivity) (by positivity)) hc2
              (by positivity) (by positivity)
        _ = M ^ (ij.val.1 : ℕ) * 2 ^ (ij.val.1 : ℕ) := by
          rw [← pow_add, show a + ((ij.val.1 : ℕ) - a) = (ij.val.1 : ℕ) by omega]
    have h3 : |A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)| ≤
        M ^ (ij.val.2 : ℕ) * 2 ^ (ij.val.2 : ℕ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
      have hc2 : (((ij.val.2 : ℕ).choose b : ℕ) : ℝ) ≤ 2 ^ (ij.val.2 : ℕ) := by
        exact_mod_cast Nat.choose_le_two_pow _ _
      calc |A 1 0| ^ b * |A 1 1| ^ ((ij.val.2 : ℕ) - b) * (((ij.val.2 : ℕ).choose b : ℕ) : ℝ)
          ≤ M ^ b * M ^ ((ij.val.2 : ℕ) - b) * 2 ^ (ij.val.2 : ℕ) :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hA 1 0) _)
              (pow_le_pow_left₀ (abs_nonneg _) (hA 1 1) _) (by positivity) (by positivity)) hc2
              (by positivity) (by positivity)
        _ = M ^ (ij.val.2 : ℕ) * 2 ^ (ij.val.2 : ℕ) := by
          rw [← pow_add, show b + ((ij.val.2 : ℕ) - b) = (ij.val.2 : ℕ) by omega]
    rw [one_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_mul, abs_mul]
    calc _ ≤ S * (M ^ (ij.val.1 : ℕ) * 2 ^ (ij.val.1 : ℕ)) * (M ^ (ij.val.2 : ℕ) * 2 ^
      (ij.val.2 : ℕ)) *
          (Nat.factorial d : ℝ) := by
          rw [mul_assoc (|_| * |_| * |_|)]
          exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hS) h3 (abs_nonneg _)
            (by positivity)) hfac (by positivity) (by positivity)
      _ = (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ)) := by grind
  · exfalso; omega
  · simp only [abs_zero, one_mul]; positivity
  · simp

/-- A mixed partial of order `d` at the origin of `H ∘ A` is at most
`(d + 1)^3 2^d d! M^d S`, when the entries of `A` are bounded by `M` and the coefficients of
degree `d` of `H` by `S`. -/
theorem LA9_iv_auxB {l' : ℕ} (H : Poly l') (A : Matrix (Fin 2) (Fin 2) ℝ) (M S : ℝ) (hM : 0 ≤ M)
    (hS : 0 ≤ S) (hA : ∀ i j : Fin 2, |A i j| ≤ M) (p q d : ℕ) (hd : p + q = d)
    (hH : ∀ i j : ℕ, i + j = d → |H.coeff i j| ≤ S) :
    |mixedPartial p q (fun x ↦ Poly.eval H (linMap A x)) 0| ≤
      ((d : ℝ) + 1) ^ 3 * 2 ^ d * (Nat.factorial d : ℝ) * M ^ d * S := by
  rw [LA9_iv_auxE]
  have hK : (0 : ℝ) ≤ (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ)) := by positivity
  calc |∑ ij : Idx l', ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
        ((ij.val.2 : ℕ) + 1),
        (if p = a + b ∧ q = (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b) then
          (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)) *
            (Nat.factorial (a + b) : ℝ) *
              (Nat.factorial ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) : ℝ) else 0)|
      ≤ ∑ ij : Idx l', |∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1),
              ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
              (if p = a + b ∧ q = (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b) then
          (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)) *
            (Nat.factorial (a + b) : ℝ) *
              (Nat.factorial ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij : Idx l', ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), |∑ b ∈
        Finset.range ((ij.val.2 : ℕ) + 1),
        (if p = a + b ∧ q = (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b) then
          (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)) *
            (Nat.factorial (a + b) : ℝ) *
              (Nat.factorial ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) : ℝ) else 0)| :=
        Finset.sum_le_sum fun ij _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij : Idx l', ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
      ((ij.val.2 : ℕ) + 1),
        |(if p = a + b ∧ q = (ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b) then
          (H ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
              (A 0 0 ^ a * A 0 1 ^ ((ij.val.1 : ℕ) - a) * ((ij.val.1 : ℕ).choose a : ℝ)) *
              (A 1 0 ^ b * A 1 1 ^ ((ij.val.2 : ℕ) - b) * ((ij.val.2 : ℕ).choose b : ℝ)) *
            (Nat.factorial (a + b) : ℝ) *
              (Nat.factorial ((ij.val.1 : ℕ) - a + ((ij.val.2 : ℕ) - b)) : ℝ) else 0)| :=
        Finset.sum_le_sum fun ij _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij : Idx l', ∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range
      ((ij.val.2 : ℕ) + 1),
          (if (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = d then (1 : ℝ) else 0) *
            (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ)) :=
        Finset.sum_le_sum fun ij _ ↦ Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
          LA9_iv_auxT H A M S hM hS hA p q d hd hH ij a b ha hb
    _ = ∑ ij : Idx l', (if (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = d then (1 : ℝ) else 0) *
          ((((ij.val.1 : ℕ) : ℝ) + 1) * (((ij.val.2 : ℕ) : ℝ) + 1) *
            (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ))) := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        simp only [Finset.sum_const, Finset.card_range]
        ring
    _ ≤ ∑ ij : Idx l', (if (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = d then (1 : ℝ) else 0) *
        (((d : ℝ) + 1) ^ 2 * (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ))) := by
        refine Finset.sum_le_sum fun ij _ ↦ ?_
        split_ifs with h
        · rw [one_mul, one_mul]
          have hi : ((ij.val.1 : ℕ) : ℝ) + 1 ≤ (d : ℝ) + 1 := by cas
          have hj : ((ij.val.2 : ℕ) : ℝ) + 1 ≤ (d : ℝ) + 1 := by cas
          have := mul_le_mul hi hj (by positivity) (by positivity)
          nlinarith
        · simp
    _ = ∑ n ∈ Finset.range (l' + 1), ∑ i ∈ Finset.range (n + 1),
          (if i + (n - i) = d then (1 : ℝ) else 0) *
            (((d : ℝ) + 1) ^ 2 * (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ))) :=
        sum_Idx_eq_sum_range l' (fun i j ↦
          (if i + j = d then (1 : ℝ) else 0) *
          (((d : ℝ) + 1) ^ 2 * (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ))))
    _ = ∑ n ∈ Finset.range (l' + 1),
        (if n =
          d then
          ((n : ℝ) + 1) * (((d : ℝ) + 1) ^ 2 *
            (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ))) else 0) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_congr rfl (g := fun _ ↦
            if n = d then ((d : ℝ) + 1) ^ 2 * (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ)) else 0)
          (fun i hi ↦ by grind)]
        rw [Finset.sum_const, Finset.card_range]
        split_ifs <;> simp [nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) ^ 2 * (S * M ^ d * 2 ^ d * (Nat.factorial d : ℝ))) := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · positivity
    _ = ((d : ℝ) + 1) ^ 3 * 2 ^ d * (Nat.factorial d : ℝ) * M ^ d * S := by ring

/-- The mixed partials of order above the degree `l'` of `H` vanish for `H ∘ A`. -/
theorem LA9_iv_auxV {l' : ℕ} (H : Poly l') (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℕ)
    (h : l' < p + q) :
    mixedPartial p q (fun x ↦ Poly.eval H (linMap A x)) 0 = 0 := by
  rw [LA9_iv_auxE]
  refine Finset.sum_eq_zero fun ij _ ↦ Finset.sum_eq_zero fun a ha ↦
      Finset.sum_eq_zero fun b hb ↦ ?_
  have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; have := ij.property
  rw [ite_eq_right (by omega)]

/-- The jets of the moved field are bounded by powers of the bound `M` on `Φ` and `Φ⁻¹`: there are
constants `C n` such that, when `jetNorm k (u s) ≤ U`, each derivative of odd order
`3 ≤ n ≤ k` of `wField k u Φ s` at the origin is at most `C n M^(n+1) U`, and its whole jet norm
is at most `C k M^(k+1) U`. -/
theorem LA9_iv : ∃ C : ℕ → ℝ,
    ∀ (k : ℕ) (u : ℝ → ℝ^2 → ℝ^2) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ),
    (∀ m : Fin 2, IsOdd (fun x ↦ u s x m)) → (∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u s x m)) →
    ∀ (M U : ℝ), 1 ≤ M → (∀ i j : Fin 2, |Φ s i j| ≤ M ∧ |(Φ s)⁻¹ i j| ≤ M) → Matrix.det (Φ s) ≠ 0 →
    jetNorm k (u s) ≤ U →
      (∀ (m : Fin 2) (p q : ℕ), Odd (p + q) → 3 ≤ p + q → p + q ≤ k →
        |vjet (wField k u Φ s) m p q| ≤ C (p + q) * M ^ (p + q + 1) * U) ∧
      jetNorm k (wField k u Φ s) ≤ C k * M ^ (k + 1) * U ∧
      max 1 (jetNorm k (wField k u Φ s)) ≤ C k * M ^ (k + 1) * max 1 U := by
  refine ⟨fun d ↦ 2 * ((((d : ℕ) : ℝ) + 1) ^ 3 * 2 ^ d * (Nat.factorial d : ℝ)), ?_⟩
  intro k u Φ s hodd hCk M U hM hΦM _ hU
  dsimp only
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hU0 : 0 ≤ U :=
    le_trans (le_trans (abs_nonneg _) (abs_vjet_le_jetNorm k (u s) 0 0 0 (by omega))) hU
  have hC1 : ∀ d : ℕ, (1 : ℝ) ≤ 2 * ((((d : ℕ) : ℝ) + 1) ^ 3 * 2 ^ d * (Nat.factorial d : ℝ)) := by
    intro d
    have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 3 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity),
      mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
        (by positivity)]
  have hCmono : ∀ d d' : ℕ, d ≤ d' → 2 * ((((d : ℕ) : ℝ) + 1) ^ 3 * 2 ^ d * (Nat.factorial d : ℝ)) ≤
      2 * ((((d' : ℕ) : ℝ) + 1) ^ 3 * 2 ^ d' * (Nat.factorial d' : ℝ)) := by
    intro d d' hdd
    have h1 : ((d : ℝ) + 1) ^ 3 ≤ ((d' : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hdd) 3
    have h2 : (2 : ℝ) ^ d ≤ 2 ^ d' := pow_le_pow_right₀ (by norm_num) hdd
    have h3 : (Nat.factorial d : ℝ) ≤ Nat.factorial d' := by exact_mod_cast Nat.factorial_le hdd
    have := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
        (by positivity)
    linarith
  have hT : ∀ (k' : ℕ) (n : Fin 2), ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ taylorTrunc k' (fun y ↦ u s y n) (linMap (Φ s) x)) := fun k' n ↦ LA9_i_auxT k' _ _
  have hvj : ∀ (m : Fin 2) (p q : ℕ), vjet (wField k u Φ s) m p q = ∑ n : Fin 2,
      ((Φ s)⁻¹ m n * mixedPartial p q (fun x ↦ taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x)) 0 +
        (-(Φ s)⁻¹ m n) * mixedPartial p q (fun x ↦
          taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x)) 0) := by
    intro m p q
    unfold vjet
    rw [LA9_i_auxW, mixedPartial_finset_sum _ _ (fun n _ ↦
      (contDiff_const.mul (hT k n)).add (contDiff_const.mul (hT 1 n)))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [LA9_i_auxL _ _ _ _ _ _ (hT k n) (hT 1 n)]
  have hcoef : ∀ (n : Fin 2) (d : ℕ), d ≤ k → ∀ i j : ℕ, i + j = d →
      |(jet k (fun y ↦ u s y n)).coeff i j| ≤ U := by
    intro n d hdk i j hij
    rw [Poly.coeff, dite_eq_left (by omega)]
    exact (abs_vjet_le_jetNorm k (u s) n i j (by omega)).trans hU
  have hpart1 : ∀ (m : Fin 2) (p q : ℕ), 3 ≤ p + q → p + q ≤ k →
      |vjet (wField k u Φ s) m p q| ≤
          2 * (((((p + q) : ℕ) : ℝ) + 1) ^ 3 * 2 ^ (p + q) * (Nat.factorial (p + q) : ℝ)) * M ^
          (p + q + 1) * U := by
    intro m p q h3 hk
    rw [hvj]
    have hv1 : ∀ n : Fin 2,
        mixedPartial p q (fun x ↦ taylorTrunc 1 (fun y ↦ u s y n) (linMap (Φ s) x)) 0 = 0 := by
      intro n; rw [← D3_1_eval_jet]; exact LA9_iv_auxV _ _ p q (by omega)
    have hbk : ∀ n : Fin 2,
        |mixedPartial p q (fun x ↦ taylorTrunc k (fun y ↦ u s y n) (linMap (Φ s) x)) 0| ≤
          (((p + q : ℕ) : ℝ) + 1) ^ 3 * 2 ^ (p + q) * (Nat.factorial (p + q) : ℝ) * M ^
            (p + q) * U := by
      intro n
      rw [← D3_1_eval_jet]
      exact LA9_iv_auxB (jet k (fun y ↦ u s y n)) (Φ s) M U hM0 hU0 (fun i j ↦ (hΦM i j).1) p q
        (p + q) rfl (hcoef n (p + q) hk)
    simp only [hv1, mul_zero, add_zero, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hΦM m 0).2 (hbk 0) (abs_nonneg _) hM0)
      (mul_le_mul (hΦM m 1).2 (hbk 1) (abs_nonneg _) hM0)).trans (le_of_eq ?_)
    push_cast
    ring
  have hjet : ∀ (m : Fin 2) (i j : ℕ), i + j ≤ k →
      |vjet (wField k u Φ s) m i j| ≤
          2 * ((((k : ℕ) : ℝ) + 1) ^ 3 * 2 ^ k * (Nat.factorial k : ℝ)) * M ^ (k + 1) * U := by
    intro m i j hij
    rcases Nat.even_or_odd (i + j) with he | ho
    · rw [(LA9_ii k u Φ s hodd hCk).2 m i j he hij, abs_zero]; positivity
    · rcases Nat.lt_or_ge (i + j) 3 with h3 | h3
      · have h1 : i + j ≤ 2 := by omega
        have hk1 : 1 ≤ k := by obtain ⟨r, hr⟩ := ho; omega
        rw [(LA9_i k hk1 u Φ s hodd hCk).2.2 m i j h1, abs_zero]; positivity
      · calc |vjet (wField k u Φ s) m i j| ≤
              2 * (((((i + j) : ℕ) : ℝ) + 1) ^ 3 * 2 ^ (i + j) * (Nat.factorial (i + j) : ℝ)) * M ^
              (i + j + 1) * U :=
              hpart1 m i j h3 hij
          _ ≤ 2 * ((((k : ℕ) : ℝ) + 1) ^ 3 * 2 ^ k * (Nat.factorial k : ℝ)) * M ^ (k + 1) * U :=
              mul_le_mul (mul_le_mul (hCmono _ _ hij) (pow_le_pow_right₀ hM (by omega))
                (by positivity)
                (by positivity)) le_rfl hU0 (by positivity)
  have h2 : jetNorm k (wField k u Φ s) ≤
      2 * ((((k : ℕ) : ℝ) + 1) ^ 3 * 2 ^ k * (Nat.factorial k : ℝ)) * M ^ (k + 1) * U := by
    have : Nonempty (Fin 2 × Idx k) := ⟨(0, ⟨(0, 0), by simp⟩)⟩
    unfold jetNorm
    exact ciSup_le fun mij ↦ hjet mij.1 mij.2.val.1 mij.2.val.2 mij.2.property
  refine ⟨fun m p q _ h3 hk ↦ hpart1 m p q h3 hk, h2, ?_⟩
  have hB0 : (0 : ℝ) ≤ 2 * ((((k : ℕ) : ℝ) + 1) ^ 3 * 2 ^ k * (Nat.factorial k : ℝ)) * M ^
      (k + 1) := by positivity
  refine max_le ?_ (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hB0))
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hC1 k) (one_le_pow₀ hM))
    (le_max_left _ _)

end BoussinesqBlowup.Analysis
