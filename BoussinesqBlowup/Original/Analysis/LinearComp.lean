/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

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

/-!
# Composition with linear maps in `C^n`

Bounds for `g ∘ A` with `A` a linear map of the plane. `cnorm_compLinear_le` bounds the `C^n` norm
of `g ∘ A` by `C (1 + ‖A‖)^n` times that of `g`, and `cnorm_compLinear_sub_le` bounds
`g ∘ A₁ - g ∘ A₂` by `‖A₁ - A₂‖` when `g` vanishes far out along both maps. `smoothFam_compLinear`
keeps continuous families of smooth functions under a continuously moving `A`.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- A matrix entry of a linear map of the plane is bounded by its operator norm. -/
theorem cnorm_compLinear_le_aux_entry (A : R2 →L[ℝ] R2)
    (i j : Fin 2) : |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ ‖A‖ := by
  have h1 : |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ ‖A (EuclideanSpace.single i (1 : ℝ))‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (A (EuclideanSpace.single i (1 : ℝ))) j
  have h2 : ‖A (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖A‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
    A.le_opNorm _
  have h3 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  rw [h3, mul_one] at h2
  exact h1.trans h2

/-- The chain rule for `F ∘ A`: `∂ᵢ (F ∘ A) = A_{0i} (∂₀F) ∘ A + A_{1i} (∂₁F) ∘ A`. -/
theorem cnorm_compLinear_le_aux_chain {F : R2 → ℝ} (hF : Differentiable ℝ F) (A : R2 →L[ℝ] R2)
    (i : Fin 2) : ∂[i] (fun x ↦ F (A x))
      = fun x ↦ A (EuclideanSpace.single i (1 : ℝ)) 0 * ∂[0] F (A x) +
        A (EuclideanSpace.single i (1 : ℝ)) 1 * ∂[1] F (A x) := by
  funext x
  unfold PDE.partialDeriv
  rw [show (fun x ↦ F (A x)) = F ∘ ⇑A from rfl, fderiv_comp x (hF (A x)) A.differentiableAt,
    A.fderiv, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [Analysis.R11_dw_aux_basis (A (EuclideanSpace.single i (1 : ℝ)))]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- If the entries of `A` are bounded by `K` and the derivatives of `F` up to order `|w|` by `M`,
then the iterated partial `∂_w (F ∘ A)` is bounded by `(2K)^|w| M`. -/
private theorem cnorm_compLinear_le_aux_B1 (A : R2 →L[ℝ] R2) (K : ℝ)
    (hK : ∀ i j : Fin 2, |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ K)
    (hK0 : 0 ≤ K) :
    ∀ (w : List (Fin 2)) (F : R2 → ℝ) (M : ℝ), 0 ≤ M → ContDiff ℝ w.length F →
      (∀ v : List (Fin 2), v.length ≤ w.length → ∀ y, |iteratedPartialDeriv v F y| ≤ M) →
      ∀ x, |iteratedPartialDeriv w (fun x ↦ F (A x)) x| ≤ (2 * K) ^ w.length * M := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro F M _ _ hb x
      simpa [iteratedPartialDeriv_word] using hb [] le_rfl (A x)
  | append_singleton u i ih =>
      intro F M hM hF hb x
      simp only [List.length_append, List.length_singleton] at hF hb ⊢
      have hne : ((u.length + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero u.length
      have hFd : Differentiable ℝ F := hF.differentiable hne
      have hdj : ∀ j : Fin 2, ContDiff ℝ u.length (∂[j] F) :=
        fun j ↦ Analysis.cnorm_lt_top_aux2 hF [j] u.length
          (by simp only [List.length_cons, List.length_nil]; omega)
      have hcj : ∀ j : Fin 2, ContDiff ℝ u.length (fun x ↦ ∂[j] F (A x)) :=
        fun j ↦ (hdj j).comp A.contDiff
      have hbj : ∀ j : Fin 2, ∀ v : List (Fin 2), v.length ≤ u.length →
          ∀ y, |iteratedPartialDeriv v (∂[j] F) y| ≤ M := by
        intro j v hv y
        have := hb (v ++ [j]) (by simp; omega) y
        rwa [Analysis.iterPartial_append] at this
      rw [Analysis.iterPartial_append]
      change |iteratedPartialDeriv u (∂[i] (fun x ↦ F (A x))) x| ≤ _
      rw [cnorm_compLinear_le_aux_chain hFd A i,
        Analysis.iterPartial_add ((contDiff_const).mul (hcj 0))
          ((contDiff_const).mul (hcj 1)) u le_rfl]
      simp only [Analysis.iterPartial_const_mul]
      have h0 := ih (∂[0] F) M hM (hdj 0) (hbj 0) x
      have h1 := ih (∂[1] F) M hM (hdj 1) (hbj 1) x
      calc |A (EuclideanSpace.single i (1 : ℝ)) 0 * iteratedPartialDeriv u (fun x ↦ ∂[0] F (A x)) x
            + A (EuclideanSpace.single i (1 : ℝ)) 1 * iteratedPartialDeriv u
              (fun x ↦ ∂[1] F (A x)) x|
          ≤ |A (EuclideanSpace.single i (1 : ℝ)) 0| * |iteratedPartialDeriv u
            (fun x ↦ ∂[0] F (A x)) x|
            + |A (EuclideanSpace.single i (1 : ℝ)) 1| * |iteratedPartialDeriv u
              (fun x ↦ ∂[1] F (A x)) x| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ K * ((2 * K) ^ u.length * M) + K * ((2 * K) ^ u.length * M) := by
            gcongr <;> exact hK _ _
        _ = (2 * K) ^ (u.length + 1) * M := by ring

/-- `‖g ∘ A‖_{C^n} ≤ C (1 + ‖A‖)^n ‖g‖_{C^n}` for smooth `g`, with `C` depending only on `n`. -/
theorem cnorm_compLinear_le : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : R2 → ℝ), ContDiff ℝ ∞ g →
    ∀ (A : R2 →L[ℝ] R2) (b : ℝ), 0 ≤ b → Analysis.cnorm n g ≤ ENNReal.ofReal b →
      Analysis.cnorm n (fun x ↦ g (A x)) ≤ ENNReal.ofReal (C * (1 + ‖A‖) ^ n * b) := by
  intro n
  refine ⟨2 ^ n, by positivity, fun g hg A b hb hgb ↦ ?_⟩
  have hK : ∀ i j : Fin 2, |A (EuclideanSpace.single i (1 : ℝ)) j| ≤ 1 + ‖A‖ := fun i j ↦
    (cnorm_compLinear_le_aux_entry A i j).trans (by linarith)
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hb' : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ y, |iteratedPartialDeriv v g y| ≤ b :=
    fun v hv y ↦ Analysis.abs_iterPartial_le_of_cnorm_le hb hgb v (hv.trans hw) y
  have h := cnorm_compLinear_le_aux_B1 A (1 + ‖A‖) hK (by positivity) w g b hb
    (hg.of_le (by exact_mod_cast le_top)) hb' x
  refine h.trans ?_
  rw [mul_pow]
  have hA1 : 1 ≤ 1 + ‖A‖ := by linarith [norm_nonneg A]
  have h1 : (1 + ‖A‖) ^ w.length ≤ (1 + ‖A‖) ^ n := pow_le_pow_right₀ hA1 hw
  have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hw
  gcongr

/-- The mean value bound `|F y - F z| ≤ 2M ‖y - z‖` when both partials of `F` are bounded by `M`. -/
private theorem cnorm_compLinear_sub_le_aux_mv {F : R2 → ℝ} (hF : Differentiable ℝ F)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (j : Fin 2) (y : R2), |∂[j] F y| ≤ M) (y z : R2) :
    |F y - F z| ≤ 2 * M * ‖y - z‖ := by
  have hgrad : ∀ x : R2, ‖fderiv ℝ F x‖ ≤ 2 * M := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) :=
      Analysis.R11_dw_aux_basis v
    have h0 : |v 0| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v 0
    have h1 : |v 1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v 1
    calc ‖fderiv ℝ F x v‖ = |v 0 * ∂[0] F x + v 1 * ∂[1] F x| := by
          conv_lhs => rw [hv]
          rw [map_add, map_smul, map_smul, Real.norm_eq_abs]
          rfl
      _ ≤ |v 0| * |∂[0] F x| + |v 1| * |∂[1] F x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ ‖v‖ * M + ‖v‖ * M := by gcongr <;> exact hb _ _
      _ = 2 * M * ‖v‖ := by ring
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hF x)
      (fun x _ ↦ hgrad x) convex_univ
    (mem_univ z) (mem_univ y)
  rwa [Real.norm_eq_abs] at h

/-- The arithmetic step of `cnorm_compLinear_sub_le_aux`, a bound on
`a₀ P₀ + a₁ P₁ - (b₀ Q₀ + b₁ Q₁)`. -/
private theorem cnorm_compLinear_sub_le_aux_arith {K T M D X a0 a1 b0 b1 P0 P1 Q0 Q1 : ℝ}
    (hK : 1 ≤ K) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ha0 : |a0 - b0| ≤ D) (ha1 : |a1 - b1| ≤ D) (hb0 : |b0| ≤ K)
    (hb1 : |b1| ≤ K) (hP0 : |P0| ≤ T * M) (hP1 : |P1| ≤ T * M) (hQ0 : |P0 - Q0| ≤ T * M * D * X)
    (hQ1 : |P1 - Q1| ≤ T * M * D * X) :
    |a0 * P0 + a1 * P1 - (b0 * Q0 + b1 * Q1)| ≤ 2 * K * T * M * D * (X + 1) := by
  have hj : ∀ a b P Q : ℝ, |a - b| ≤ D → |b| ≤ K → |P| ≤ T * M → |P - Q| ≤ T * M * D * X →
      |a * P - b * Q| ≤ D * (T * M) + K * (T * M * D * X) := by
    intro a b P Q ha hb' hP hQ
    have e : a * P - b * Q = (a - b) * P + b * (P - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ha hP (abs_nonneg _) hD)
        (mul_le_mul hb' hQ (abs_nonneg _) (by linarith))
  have e : a0 * P0 + a1 * P1 - (b0 * Q0 + b1 * Q1) = (a0 * P0 - b0 * Q0) +
      (a1 * P1 - b1 * Q1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans
      ((add_le_add (hj _ _ _ _ ha0 hb0 hP0 hQ0) (hj _ _ _ _ ha1 hb1 hP1 hQ1)).trans ?_)
  have hTMD : 0 ≤ T * M * D := by positivity
  nlinarith [mul_nonneg hTMD (by linarith : 0 ≤ K - 1)]

/-- A function that vanishes on an open set has vanishing iterated partials there. -/
private theorem cnorm_compLinear_sub_le_aux_vanish {S : Set R2} (hS : IsOpen S) {f : R2 → ℝ}
    (hf : ∀ y ∈ S, f y = 0) :
    ∀ (w : List (Fin 2)), ∀ x ∈ S, iteratedPartialDeriv w f x = 0 := by
  intro w
  induction w with
  | nil => exact hf
  | cons i w ih =>
      intro x hx
      have h : iteratedPartialDeriv w f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hS.mem_nhds hx) ih
      change fderiv ℝ (iteratedPartialDeriv w f) x (EuclideanSpace.single i (1 : ℝ)) = 0
      rw [h.fderiv_eq]
      simp

/-- The pointwise bound for `∂_w (F ∘ A₁) - ∂_w (F ∘ A₂)`: at most
`(2K)^|w| M ‖A₁ - A₂‖ (2 ‖x‖ + |w|)`. -/
private theorem cnorm_compLinear_sub_le_aux (A₁ A₂ : R2 →L[ℝ] R2) (K : ℝ) (hK1 : 1 ≤ K)
    (hA₁ : ∀ i j : Fin 2, |A₁ (EuclideanSpace.single i (1 : ℝ)) j| ≤ K)
    (hA₂ : ∀ i j : Fin 2, |A₂ (EuclideanSpace.single i (1 : ℝ)) j| ≤ K) :
    ∀ (w : List (Fin 2)) (F : R2 → ℝ) (M : ℝ), 0 ≤ M → ContDiff ℝ ∞ F →
      (∀ v : List (Fin 2), v.length ≤ w.length + 1 → ∀ y, |iteratedPartialDeriv v F y| ≤ M) →
      ∀ x, |iteratedPartialDeriv w (fun x ↦ F (A₁ x)) x -
        iteratedPartialDeriv w (fun x ↦ F (A₂ x)) x| ≤
        (2 * K) ^ w.length * M * ‖A₁ - A₂‖ * (2 * ‖x‖ + w.length) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro F M hM hF hb x
      simp only [iteratedPartialDeriv_word, List.length_nil, pow_zero, one_mul,
          Nat.cast_zero, add_zero]
      have hd : Differentiable ℝ F := hF.differentiable (by simp)
      have hpd : ∀ (j : Fin 2) (y : R2), |∂[j] F y| ≤ M := fun j y ↦ hb [j] (by simp) y
      have hmv := cnorm_compLinear_sub_le_aux_mv hd hM hpd (A₁ x) (A₂ x)
      have hop : ‖A₁ x - A₂ x‖ ≤ ‖A₁ - A₂‖ * ‖x‖ := by
        have h := (A₁ - A₂).le_opNorm x
        simpa using h
      calc |F (A₁ x) - F (A₂ x)| ≤ 2 * M * (‖A₁ - A₂‖ * ‖x‖) := hmv.trans (by gcongr)
        _ = M * ‖A₁ - A₂‖ * (2 * ‖x‖) := by ring
  | append_singleton u i ih =>
      intro F M hM hF hb x
      simp only [List.length_append, List.length_singleton] at hb ⊢
      have hFd : Differentiable ℝ F := hF.differentiable (by simp)
      have hdj : ∀ j : Fin 2, ContDiff ℝ ∞ (∂[j] F) :=
        fun j ↦ contDiff_top_iteratedPartialDeriv hF [j]
      have hcj : ∀ (A : R2 →L[ℝ] R2) (j : Fin 2), ContDiff ℝ u.length (fun x ↦ ∂[j] F (A x)) :=
        fun A j ↦ ((hdj j).comp A.contDiff).of_le (by exact_mod_cast le_top)
      have hbj : ∀ j : Fin 2, ∀ v : List (Fin 2), v.length ≤ u.length + 1 → ∀ y,
          |iteratedPartialDeriv v (∂[j] F) y| ≤ M := by
        intro j v hv y
        have := hb (v ++ [j]) (by simp; omega) y
        rwa [Analysis.iterPartial_append] at this
      have hexp : ∀ A : R2 →L[ℝ] R2, iteratedPartialDeriv (u ++ [i]) (fun x ↦ F (A x)) x =
          A (EuclideanSpace.single i (1 : ℝ)) 0 * iteratedPartialDeriv u (fun x ↦ ∂[0] F (A x)) x +
          A (EuclideanSpace.single i (1 : ℝ)) 1 * iteratedPartialDeriv u
            (fun x ↦ ∂[1] F (A x)) x := by
        intro A
        rw [Analysis.iterPartial_append]
        change iteratedPartialDeriv u (∂[i] (fun x ↦ F (A x))) x = _
        rw [cnorm_compLinear_le_aux_chain hFd A i,
          Analysis.iterPartial_add ((contDiff_const).mul (hcj A 0))
            ((contDiff_const).mul (hcj A 1)) u le_rfl]
        simp only [Analysis.iterPartial_const_mul]
      have hP : ∀ j : Fin 2, |iteratedPartialDeriv u (fun x ↦ ∂[j] F (A₁ x)) x| ≤
          (2 * K) ^ u.length * M :=
        fun j ↦ cnorm_compLinear_le_aux_B1 A₁ K hA₁ (by linarith) u (∂[j] F) M hM
          ((hdj j).of_le (by exact_mod_cast le_top)) (fun v hv y ↦ hbj j v (by omega) y) x
      have hQ : ∀ j : Fin 2, |iteratedPartialDeriv u (fun x ↦ ∂[j] F (A₁ x)) x -
          iteratedPartialDeriv u (fun x ↦ ∂[j] F (A₂ x)) x| ≤
          (2 * K) ^ u.length * M * ‖A₁ - A₂‖ * (2 * ‖x‖ + u.length) :=
        fun j ↦ ih (∂[j] F) M hM (hdj j) (hbj j) x
      have ha : ∀ j : Fin 2, |A₁ (EuclideanSpace.single i (1 : ℝ)) j -
          A₂ (EuclideanSpace.single i (1 : ℝ)) j| ≤ ‖A₁ - A₂‖ := fun j ↦ by
        have := cnorm_compLinear_le_aux_entry (A₁ - A₂) i j
        simpa using this
      rw [hexp A₁, hexp A₂]
      calc _ ≤ 2 * K * (2 * K) ^ u.length * M * ‖A₁ - A₂‖ * ((2 * ‖x‖ + u.length) + 1) :=
            cnorm_compLinear_sub_le_aux_arith hK1 (by positivity) hM (norm_nonneg _)
              (ha 0) (ha 1) (hA₂ i 0) (hA₂ i 1) (hP 0) (hP 1) (hQ 0) (hQ 1)
        _ = _ := by rw [pow_succ]; push_cast; ring

/-- If `g ∘ A₁` and `g ∘ A₂` vanish outside the ball of radius `ρ`, then
`‖g ∘ A₁ - g ∘ A₂‖_{C^n} ≤ C (1 + ‖A₁‖ + ‖A₂‖)^n (1 + ρ) ‖g‖_{C^{n+1}} ‖A₁ - A₂‖`. -/
theorem cnorm_compLinear_sub_le : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : R2 → ℝ), ContDiff ℝ ∞ g →
    ∀ (A₁ A₂ : R2 →L[ℝ] R2) (ρ b : ℝ), 0 ≤ ρ → 0 ≤ b → Analysis.cnorm (n + 1) g ≤ ENNReal.ofReal b →
      (∀ x : R2, ρ < ‖x‖ → g (A₁ x) = 0 ∧ g (A₂ x) = 0) →
      Analysis.cnorm n (fun x ↦ g (A₁ x) - g (A₂ x)) ≤
        ENNReal.ofReal (C * (1 + ‖A₁‖ + ‖A₂‖) ^ n * (1 + ρ) * b * ‖A₁ - A₂‖) := by
  intro n
  refine ⟨2 ^ n * (n + 2), by positivity, ?_⟩
  intro g hg A₁ A₂ ρ b hρ hb hgb hvan
  have hK1 : 1 ≤ 1 + ‖A₁‖ + ‖A₂‖ := by linarith [norm_nonneg A₁, norm_nonneg A₂]
  have hA₁ : ∀ i j : Fin 2, |A₁ (EuclideanSpace.single i (1 : ℝ)) j| ≤ 1 + ‖A₁‖ + ‖A₂‖ := fun i j ↦
    (cnorm_compLinear_le_aux_entry A₁ i j).trans (by linarith [norm_nonneg A₂])
  have hA₂ : ∀ i j : Fin 2, |A₂ (EuclideanSpace.single i (1 : ℝ)) j| ≤ 1 + ‖A₁‖ + ‖A₂‖ := fun i j ↦
    (cnorm_compLinear_le_aux_entry A₂ i j).trans (by linarith [norm_nonneg A₁])
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hpos : 0 ≤ 2 ^ n * (n + 2) * (1 + ‖A₁‖ + ‖A₂‖) ^ n * (1 + ρ) * b * ‖A₁ - A₂‖ := by positivity
  by_cases hx : ‖x‖ ≤ ρ
  · have hsub : iteratedPartialDeriv w (fun x ↦ g (A₁ x) - g (A₂ x)) =
        fun x ↦ iteratedPartialDeriv w (fun x ↦ g (A₁ x)) x -
          iteratedPartialDeriv w (fun x ↦ g (A₂ x)) x := by
      have h1 : (fun x ↦ g (A₁ x) - g (A₂ x)) = fun x ↦ g (A₁ x) + (-1) * g (A₂ x) := by
        funext y; ring
      have hc1 : ContDiff ℝ w.length (fun x ↦ g (A₁ x)) :=
        (hg.comp A₁.contDiff).of_le (by exact_mod_cast le_top)
      have hc2 : ContDiff ℝ w.length (fun x ↦ (-1) * g (A₂ x)) :=
        (contDiff_const.mul (hg.comp A₂.contDiff)).of_le (by exact_mod_cast le_top)
      rw [h1, Analysis.iterPartial_add hc1 hc2 w le_rfl]
      funext y
      rw [Analysis.iterPartial_const_mul]
      ring
    rw [hsub]
    have hbnd : ∀ v : List (Fin 2), v.length ≤ w.length + 1 →
        ∀ y, |iteratedPartialDeriv v g y| ≤ b :=
      fun v hv y ↦ Analysis.abs_iterPartial_le_of_cnorm_le hb hgb v (by omega) y
    have h := cnorm_compLinear_sub_le_aux A₁ A₂ _ hK1 hA₁ hA₂ w g b hb hg hbnd x
    refine h.trans ?_
    have h2K : (2 * (1 + ‖A₁‖ + ‖A₂‖)) ^ w.length ≤ 2 ^ n * (1 + ‖A₁‖ + ‖A₂‖) ^ n := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hw) (pow_le_pow_right₀ hK1 hw)
          (by positivity)
        (by positivity)
    have hwn : (w.length : ℝ) ≤ n := by exact_mod_cast hw
    have hX : 2 * ‖x‖ + w.length ≤ (n + 2) * (1 + ρ) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg n) hρ]
    calc (2 * (1 + ‖A₁‖ + ‖A₂‖)) ^ w.length * b * ‖A₁ - A₂‖ * (2 * ‖x‖ + w.length)
        ≤ (2 ^ n * (1 + ‖A₁‖ + ‖A₂‖) ^ n) * b * ‖A₁ - A₂‖ * ((n + 2) * (1 + ρ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2K hb) (norm_nonneg _)) hX
            (by positivity) (by positivity)
      _ = 2 ^ n * (n + 2) * (1 + ‖A₁‖ + ‖A₂‖) ^ n * (1 + ρ) * b * ‖A₁ - A₂‖ := by ring
  · push Not at hx
    have hopen : IsOpen {y : R2 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hz : ∀ y ∈ {y : R2 | ρ < ‖y‖}, (fun x ↦ g (A₁ x) - g (A₂ x)) y = 0 := fun y hy ↦ by
      have h := hvan y hy
      simp [h.1, h.2]
    rw [cnorm_compLinear_sub_le_aux_vanish hopen hz w x hx, abs_zero]
    exact hpos

/-- If `g` is supported in the ball of radius `ρ₀` and `‖x‖ ≤ γ ‖A x‖`, then `g(A x) = 0` for
`‖x‖ > γ ρ₀`. -/
theorem comp_eq_zero_of_support {g : R2 → ℝ} {A : R2 →L[ℝ] R2} {ρ₀ γ : ℝ} (hγ : 0 ≤ γ)
    (hg : tsupport g ⊆ Metric.closedBall (0 : R2) ρ₀) (hA : ∀ x : R2, ‖x‖ ≤ γ * ‖A x‖) :
    ∀ x : R2, γ * ρ₀ < ‖x‖ → g (A x) = 0 := by
  intro x hx
  by_contra h
  have h1 : A x ∈ tsupport g := subset_tsupport _ (Function.mem_support.2 h)
  have h2 : ‖A x‖ ≤ ρ₀ := mem_closedBall_zero_iff.1 (hg h1)
  have h3 : ‖x‖ ≤ γ * ρ₀ := (hA x).trans (mul_le_mul_of_nonneg_left h2 hγ)
  linarith

/-- The joint continuity clause of `smoothFam_compLinear`, for any word of partial derivatives. -/
private theorem smoothFam_compLinear_aux {α : Type*} [TopologicalSpace α] {P : Set α}
    {A : α → (R2 →L[ℝ] R2)}
    (hA : ContinuousOn A P) :
    ∀ (w : List (Fin 2)) (g : α → R2 → ℝ), (∀ p ∈ P, ContDiff ℝ ∞ (g p)) →
      (∀ v : List (Fin 2), ContinuousOn (fun q : α × R2 ↦
        iteratedPartialDeriv v (g q.1) q.2) (P ×ˢ univ)) →
      ContinuousOn (fun q : α × R2 ↦ iteratedPartialDeriv w (fun x ↦ g q.1 (A q.1 x)) q.2)
        (P ×ˢ univ) := by
  have hA' : ContinuousOn (fun q : α × R2 ↦ A q.1) (P ×ˢ (univ : Set R2)) :=
    hA.comp continuousOn_fst fun q hq ↦ hq.1
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro g _ hj
      have h0 := hj []
      simp only [iteratedPartialDeriv_word] at h0 ⊢
      have hT : ContinuousOn (fun q : α × R2 ↦ (q.1, A q.1 q.2)) (P ×ˢ (univ : Set R2)) :=
        continuousOn_fst.prodMk (hA'.clm_apply continuousOn_snd)
      exact h0.comp hT fun q hq ↦ ⟨hq.1, mem_univ _⟩
  | append_singleton u i ih =>
      intro g hs hj
      have hdj : ∀ p ∈ P, ∀ j : Fin 2, ContDiff ℝ ∞ (∂[j] (g p)) :=
        fun p hp j ↦ contDiff_top_iteratedPartialDeriv (hs p hp) [j]
      have hih : ∀ j : Fin 2, ContinuousOn
          (fun q : α × R2 ↦ iteratedPartialDeriv u (fun x ↦ ∂[j] (g q.1) (A q.1 x)) q.2)
          (P ×ˢ univ) := by
        intro j
        refine ih (fun p ↦ ∂[j] (g p)) (fun p hp ↦ hdj p hp j) fun v ↦ ?_
        have h := hj (v ++ [j])
        simpa [Analysis.iterPartial_append, iteratedPartialDeriv_word] using h
      have hcoef : ∀ j : Fin 2,
          ContinuousOn (fun q : α × R2 ↦ A q.1 (EuclideanSpace.single i (1 : ℝ)) j)
          (P ×ˢ (univ : Set R2)) :=
        fun j ↦ (Analysis.differentiable_coord j).continuous.comp_continuousOn
          (hA'.clm_apply continuousOn_const)
      have hsum : ContinuousOn (fun q : α × R2 ↦
          A q.1 (EuclideanSpace.single i (1 : ℝ)) 0 * iteratedPartialDeriv u (fun x ↦
            ∂[0] (g q.1) (A q.1 x)) q.2 +
          A q.1 (EuclideanSpace.single i (1 : ℝ)) 1 * iteratedPartialDeriv u (fun x ↦
            ∂[1] (g q.1) (A q.1 x)) q.2)
          (P ×ˢ univ) := ((hcoef 0).mul (hih 0)).add ((hcoef 1).mul (hih 1))
      refine hsum.congr fun q hq ↦ ?_
      have hp : q.1 ∈ P := hq.1
      have hFd : Differentiable ℝ (g q.1) := (hs q.1 hp).differentiable (by simp)
      have hcj : ∀ j : Fin 2, ContDiff ℝ u.length (fun x ↦ ∂[j] (g q.1) (A q.1 x)) :=
        fun j ↦ ((hdj q.1 hp j).comp (A q.1).contDiff).of_le (by exact_mod_cast le_top)
      change iteratedPartialDeriv (u ++ [i]) (fun x ↦ g q.1 (A q.1 x)) q.2 = _
      rw [Analysis.iterPartial_append]
      change iteratedPartialDeriv u (∂[i] (fun x ↦ g q.1 (A q.1 x))) q.2 = _
      rw [cnorm_compLinear_le_aux_chain hFd (A q.1) i,
        Analysis.iterPartial_add ((contDiff_const).mul (hcj 0))
          ((contDiff_const).mul (hcj 1)) u le_rfl]
      simp only [Analysis.iterPartial_const_mul]

/-- Precomposing a continuous family of smooth functions with a continuous family of linear maps
gives such a family. -/
theorem smoothFam_compLinear {α : Type*} [TopologicalSpace α] {P : Set α} {g : α → R2 → ℝ}
    (hg : SmoothFam P univ g) {A : α → (R2 →L[ℝ] R2)} (hA : ContinuousOn A P) :
    SmoothFam P univ (fun p x ↦ g p (A p x)) := by
  have hs : ∀ p ∈ P, ContDiff ℝ ∞ (g p) := fun p hp ↦ contDiffOn_univ.1 (hg.smooth p hp)
  refine ⟨fun p hp ↦ contDiffOn_univ.2 ((hs p hp).comp (A p).contDiff), fun w ↦ ?_⟩
  exact smoothFam_compLinear_aux hA w g hs hg.joint

end Evolution
end BoussinesqBlowup
