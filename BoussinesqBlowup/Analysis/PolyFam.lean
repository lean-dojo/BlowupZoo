/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.WithinExtension

import BoussinesqBlowup.Analysis.Kit
public import BoussinesqBlowup.Analysis.PolynomialTransport.Truncation
import BoussinesqBlowup.Analysis.CNorm.Leibniz
public import BoussinesqBlowup.Analysis.Family
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Topology.Sheaves.Init

/-!
# Bounds and continuity for polynomials and Taylor truncations

Bounds in the `C^n` norm on a ball for polynomials and Taylor truncations at the origin, linear in
the coefficients or in the mixed partials (`cnormOn_polyEval_le`, `cnormOn_taylorTrunc_le`,
`cnormOn_taylorTrunc_sub_le`). Also the matching `SmoothFam` facts, which say these functions form
continuous families when their coefficients move continuously (`smoothFam_polyEval`,
`smoothFam_taylorTrunc`).
-/

public section

noncomputable section
open Real Set Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- On the ball of radius `r`, a finite sum of monomials of degree at most `M` with coefficients
bounded by `J` has `C^n` norm at most `C J`, with `C` depending only on the monomials. -/
theorem cnormOn_sum_monom_le {ι : Type*} (M n : ℕ) (r : ℝ) (s : Finset ι) (p q : ι → ℕ)
    (hpq : ∀ i ∈ s, p i + q i ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ι → ℝ) (J : ℝ), 0 ≤ J → (∀ i ∈ s, |c i| ≤ J) →
      Analysis.cnormOn (Metric.ball (0 : R2) r) n (fun x ↦
        ∑ i ∈ s, c i * Analysis.monom (p i) (q i) x) ≤
        ENNReal.ofReal (C * J) := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max 1 r := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hRdef ▸ le_max_left _ _
  have hrR : r ≤ R := hRdef ▸ le_max_right _ _
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) ^ n * R ^ M := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨s.card * K, by positivity, fun c J hJ hc ↦ ?_⟩
  have hpt : ∀ w : List (Fin 2), w.length ≤ n → ∀ x ∈ Metric.ball (0 : R2) r,
      |iteratedPartialDeriv w (fun x ↦ ∑ i ∈ s, c i * Analysis.monom (p i) (q i) x) x| ≤
          s.card * K * J := by
    intro w hw x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 : |x 0| ≤ R := by
      have := PiLp.norm_apply_le x 0; rw [Real.norm_eq_abs] at this; linarith
    have hx1 : |x 1| ≤ R := by
      have := PiLp.norm_apply_le x 1; rw [Real.norm_eq_abs] at this; linarith
    have hmon : ∀ a b : ℕ, a + b ≤ M → |Analysis.monom a b x| ≤ R ^ M := by
      intro a b hab
      rw [Analysis.monom, abs_mul, abs_pow, abs_pow]
      calc |x 0| ^ a * |x 1| ^ b ≤ R ^ a * R ^ b :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx0 a)
              (pow_le_pow_left₀ (abs_nonneg _) hx1 b)
              (by positivity) (by positivity)
        _ = R ^ (a + b) := (pow_add R a b).symm
        _ ≤ R ^ M := pow_le_pow_right₀ hR1 hab
    have hcnt := PDE.count_zero_add_count_one w
    have hdesc : ∀ a k : ℕ, a ≤ M → k ≤ n → (a.descFactorial k : ℝ) ≤ ((M : ℝ) + 1) ^ n := by
      intro a k ha hk
      calc (a.descFactorial k : ℝ) ≤
            ((a ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.descFactorial_le_pow a k
        _ = (a : ℝ) ^ k := by push_cast; ring
        _ ≤ ((M : ℝ) + 1) ^ k :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ_of_le ha) k
        _ ≤ ((M : ℝ) + 1) ^ n :=
          pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) hk
    rw [Analysis.iterPartial_finset_sum s _ (fun i _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.iteratedPartialDeriv_const_mul_monom]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ s, |c i * ((q i).descFactorial (w.count 1) : ℝ) *
        ((p i).descFactorial (w.count 0) : ℝ) *
        Analysis.monom (p i - w.count 0) (q i - w.count 1) x| ≤ J * K := by
      intro i hi
      have hpi : p i ≤ M := by have := hpq i hi; omega
      have hqi : q i ≤ M := by have := hpq i hi; omega
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, hKdef]
      have h1 := hdesc (q i) (w.count 1) hqi (by omega)
      have h2 := hdesc (p i) (w.count 0) hpi (by omega)
      have h3 := hmon (p i - w.count 0) (q i - w.count 1) (by have := hpq i hi; omega)
      have h4 := hc i hi
      calc |c i| * ((q i).descFactorial (w.count 1) : ℝ) * ((p i).descFactorial (w.count 0) : ℝ) *
            |Analysis.monom (p i - w.count 0) (q i - w.count 1) x|
          ≤ J * ((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) ^ n * R ^ M := by
            apply mul_le_mul (mul_le_mul (mul_le_mul h4 h1 (by positivity) hJ) h2 (by positivity)
              (by positivity)) h3 (abs_nonneg _) (by positivity)
        _ = J * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) ^ n * R ^ M) := by ring
    calc ∑ i ∈ s, |c i * ((q i).descFactorial (w.count 1) : ℝ) *
          ((p i).descFactorial (w.count 0) : ℝ) *
          Analysis.monom (p i - w.count 0) (q i - w.count 1) x|
        ≤ ∑ _ ∈ s, J * K := Finset.sum_le_sum hterm
      _ = s.card * K * J := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  calc (‖iteratedPartialDeriv w _ x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖iteratedPartialDeriv w _ x‖ :=
        (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (s.card * K * J) :=
        ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).le.trans (hpt w hw x hx))

/-- A finite sum of monomials with coefficients that are continuous in the parameter is a continuous
family of smooth functions on `ℝ²`. -/
private theorem smoothFam_sum_monom {α ι : Type*} [TopologicalSpace α] (P : Set α)
    (s : Finset ι) (p q : ι → ℕ)
    (c : α → ι → ℝ) (hc : ∀ i ∈ s, ContinuousOn (fun a ↦ c a i) P) :
    SmoothFam P univ (fun a x ↦ ∑ i ∈ s, c a i * Analysis.monom (p i) (q i) x) := by
  refine ⟨fun a _ ↦ (ContDiff.sum fun i _ ↦
      Analysis.const_mul_monom_contDiff (p i) (q i) (c a i)).contDiffOn,
    fun w ↦ ?_⟩
  have key : ∀ (a : α) (x : R2),
      iteratedPartialDeriv w (fun x ↦ ∑ i ∈ s, c a i * Analysis.monom (p i) (q i) x) x =
        ∑ i ∈ s, c a i * ((q i).descFactorial (w.count 1) : ℝ) *
          ((p i).descFactorial (w.count 0) : ℝ) *
          Analysis.monom (p i - w.count 0) (q i - w.count 1) x := by
    intro a x
    rw [Analysis.iterPartial_finset_sum s _ (fun i _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.iteratedPartialDeriv_const_mul_monom]
  have hfun : (fun z : α × R2 ↦
      iteratedPartialDeriv w (fun x ↦ ∑ i ∈ s, c z.1 i * Analysis.monom (p i) (q i) x) z.2) =
      fun z ↦ ∑ i ∈ s, c z.1 i * ((q i).descFactorial (w.count 1) : ℝ) *
        ((p i).descFactorial (w.count 0) : ℝ) *
          Analysis.monom (p i - w.count 0) (q i - w.count 1) z.2 := funext fun z ↦ key z.1 z.2
  rw [hfun]
  refine continuousOn_finsetSum s fun i hi ↦ ?_
  have h1 : ContinuousOn (fun z : α × R2 ↦ c z.1 i) (P ×ˢ univ) :=
    (hc i hi).comp continuousOn_fst (fun z hz ↦ hz.1)
  have h2 : Continuous (fun z : α × R2 ↦ Analysis.monom (p i - w.count 0) (q i - w.count 1) z.2) :=
    (Analysis.monom_differentiable _ _).continuous.comp continuous_snd
  exact ((h1.mul continuousOn_const).mul continuousOn_const).mul h2.continuousOn

/-- Evaluation of polynomials is additive: `eval G₁ - eval G₂ = eval (G₁ - G₂)`. -/
theorem polyEval_sub {M : ℕ} (G₁ G₂ : Analysis.Poly M) (x : R2) :
    Analysis.Poly.eval G₁ x - Analysis.Poly.eval G₂ x = Analysis.Poly.eval (G₁ - G₂) x := by
  unfold Analysis.Poly.eval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Pi.sub_apply]; ring

/-- On a ball, the `C^n` norm of a polynomial of degree `M` is at most `C ‖G‖` with `C` depending on
`M`, `n` and the radius. -/
theorem cnormOn_polyEval_le (M n : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Analysis.Poly M,
      Analysis.cnormOn (Metric.ball (0 : R2) r) n (Analysis.Poly.eval G) ≤
        ENNReal.ofReal (C * ‖G‖) := by
  obtain ⟨C, hC0, hC⟩ := cnormOn_sum_monom_le M n r (Finset.univ : Finset (Analysis.Idx M))
    (fun ij ↦ (ij.val.1 : ℕ)) (fun ij ↦ (ij.val.2 : ℕ)) (fun ij _ ↦ ij.property)
  refine ⟨C, hC0, fun G ↦ ?_⟩
  rw [Analysis.D3_2_equiv_aux1 G]
  refine hC (fun ij ↦ G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) ‖G‖
      (norm_nonneg _)
    (fun ij _ ↦ ?_)
  have hD : (1 : ℝ) ≤ (Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial ij.val.1 : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℝ) ≤ (Nat.factorial ij.val.2 : ℝ) := by exact_mod_cast Nat.factorial_pos _
    nlinarith
  rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hD)]
  exact (div_le_self (abs_nonneg _) hD).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm G ij)

/-- Evaluating polynomials `G a` that depend continuously on `a` gives a continuous family of smooth
functions. -/
theorem smoothFam_polyEval {α : Type*} [TopologicalSpace α] {M : ℕ} (P : Set α)
    (G : α → Analysis.Poly M)
    (hG : ContinuousOn G P) :
    SmoothFam P univ (fun a x ↦ Analysis.Poly.eval (G a) x) := by
  have hfun : (fun a x ↦ Analysis.Poly.eval (G a) x) = fun a x ↦ ∑ ij : Analysis.Idx M,
      (G a ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    funext a x; rw [Analysis.D3_2_equiv_aux1 (G a)]
  rw [hfun]
  exact smoothFam_sum_monom P Finset.univ (fun ij : Analysis.Idx M ↦ (ij.val.1 : ℕ))
      (fun ij ↦ (ij.val.2 : ℕ))
    (fun a ij ↦ G a ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ)))
    (fun ij _ ↦ ((continuous_apply ij).comp_continuousOn hG).div_const _)

/-- The index pairs `(z₂, z₁ - z₂)` of the Taylor sum of order `M` have total degree at most `M`. -/
theorem cnormOn_taylorTrunc_le_idx_aux (M : ℕ) :
    ∀ z ∈ (Finset.range (M + 1)).sigma (fun i ↦ Finset.range (i + 1)), z.2 + (z.1 - z.2) ≤ M := by
  grind

/-- The Taylor truncation of order `M` at the origin as the sum of
`∂^a_x ∂^b_y g(0) / (a! b!) x^a y^b` over `a + b ≤ M`. -/
theorem cnormOn_taylorTrunc_le_repr_aux (M : ℕ) (g : R2 → ℝ) :
    Analysis.taylorTrunc M g = fun x ↦
      ∑ z ∈ (Finset.range (M + 1)).sigma (fun i ↦ Finset.range (i + 1)),
      (Analysis.mixedPartial z.2 (z.1 - z.2) g 0 /
        ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ))) *
        Analysis.monom z.2 (z.1 - z.2) x := by
  rw [Analysis.taylorTrunc_eq_sum_monom]
  funext x
  rw [Finset.sum_sigma]

/-- Dividing by factorials does not increase a bound: `|m / (a! b!)| ≤ J` when `|m| ≤ J`. -/
private theorem cnormOn_taylorTrunc_le_coef_aux {m J : ℝ} (a b : ℕ) (h : |m| ≤ J) :
    |m / ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ))| ≤ J := by
  have hD : (1 : ℝ) ≤ (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial a : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℝ) ≤ (Nat.factorial b : ℝ) := by exact_mod_cast Nat.factorial_pos _
    nlinarith
  rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hD)]
  exact (div_le_self (abs_nonneg _) hD).trans h

/-- On a ball, the `C^n` norm of the Taylor truncation of order `M` of `g` is at most `C J` when all
mixed partials of `g` at the origin up to order `M` are bounded by `J`. -/
theorem cnormOn_taylorTrunc_le (M n : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : R2 → ℝ) (J : ℝ), 0 ≤ J →
      (∀ p q : ℕ, p + q ≤ M → |Analysis.mixedPartial p q g 0| ≤ J) →
      Analysis.cnormOn (Metric.ball (0 : R2) r) n (Analysis.taylorTrunc M g) ≤
        ENNReal.ofReal (C * J) := by
  obtain ⟨C, hC0, hC⟩ :=
    cnormOn_sum_monom_le M n r ((Finset.range (M + 1)).sigma (fun i ↦ Finset.range (i + 1)))
    (fun z ↦ z.2) (fun z ↦ z.1 - z.2) (cnormOn_taylorTrunc_le_idx_aux M)
  refine ⟨C, hC0, fun g J hJ hg ↦ ?_⟩
  rw [cnormOn_taylorTrunc_le_repr_aux M g]
  exact hC (fun z ↦ Analysis.mixedPartial z.2 (z.1 - z.2) g 0 /
      ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ))) J hJ
    (fun z hz ↦ cnormOn_taylorTrunc_le_coef_aux _ _
      (hg _ _ (cnormOn_taylorTrunc_le_idx_aux M z hz)))

/-- The difference form of `cnormOn_taylorTrunc_le`: the `C^n` norm of the difference of two Taylor
truncations is at most `C J` when their mixed partials at the origin differ by at most `J`. -/
theorem cnormOn_taylorTrunc_sub_le (M n : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ g₂ : R2 → ℝ) (J : ℝ), 0 ≤ J →
      (∀ p q : ℕ, p + q ≤ M → |Analysis.mixedPartial p q g₁ 0 -
        Analysis.mixedPartial p q g₂ 0| ≤ J) →
      Analysis.cnormOn (Metric.ball (0 : R2) r) n
          (fun x ↦ Analysis.taylorTrunc M g₁ x - Analysis.taylorTrunc M g₂ x) ≤
            ENNReal.ofReal (C * J) := by
  obtain ⟨C, hC0, hC⟩ :=
    cnormOn_sum_monom_le M n r ((Finset.range (M + 1)).sigma (fun i ↦ Finset.range (i + 1)))
    (fun z ↦ z.2) (fun z ↦ z.1 - z.2) (cnormOn_taylorTrunc_le_idx_aux M)
  refine ⟨C, hC0, fun g₁ g₂ J hJ hg ↦ ?_⟩
  have hfun : (fun x ↦ Analysis.taylorTrunc M g₁ x - Analysis.taylorTrunc M g₂ x) =
      fun x ↦ ∑ z ∈ (Finset.range (M + 1)).sigma (fun i ↦ Finset.range (i + 1)),
        ((Analysis.mixedPartial z.2 (z.1 - z.2) g₁ 0 - Analysis.mixedPartial z.2 (z.1 - z.2) g₂ 0) /
          ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ))) *
            Analysis.monom z.2 (z.1 - z.2) x := by
    funext x
    rw [cnormOn_taylorTrunc_le_repr_aux M g₁, cnormOn_taylorTrunc_le_repr_aux M g₂]
    simp only [← Finset.sum_sub_distrib, ← sub_mul, ← sub_div]
  rw [hfun]
  exact hC (fun z ↦ (Analysis.mixedPartial z.2 (z.1 - z.2) g₁ 0 -
      Analysis.mixedPartial z.2 (z.1 - z.2) g₂ 0) /
      ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ))) J hJ
    (fun z hz ↦ cnormOn_taylorTrunc_le_coef_aux _ _
      (hg _ _ (cnormOn_taylorTrunc_le_idx_aux M z hz)))

/-- Taylor truncations of `g a` form a continuous family of smooth functions when the mixed partials
of `g a` at the origin up to order `M` are continuous in `a`. -/
theorem smoothFam_taylorTrunc {α : Type*} [TopologicalSpace α] (P : Set α) (M : ℕ) (g : α → R2 → ℝ)
    (hg : ∀ p q : ℕ, p + q ≤ M → ContinuousOn (fun a ↦ Analysis.mixedPartial p q (g a) 0) P) :
    SmoothFam P univ (fun a x ↦ Analysis.taylorTrunc M (g a) x) := by
  have hfun : (fun a x ↦ Analysis.taylorTrunc M (g a) x) =
      fun a x ↦ ∑ z ∈ (Finset.range (M + 1)).sigma (fun i ↦ Finset.range (i + 1)),
        (Analysis.mixedPartial z.2 (z.1 - z.2) (g a) 0 /
          ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ))) *
          Analysis.monom z.2 (z.1 - z.2) x := by
    funext a x; rw [cnormOn_taylorTrunc_le_repr_aux M (g a)]
  rw [hfun]
  exact smoothFam_sum_monom P _ (fun z ↦ z.2) (fun z ↦ z.1 - z.2)
    (fun a z ↦ Analysis.mixedPartial z.2 (z.1 - z.2) (g a) 0 /
      ((Nat.factorial z.2 : ℝ) * (Nat.factorial (z.1 - z.2) : ℝ)))
    (fun z hz ↦ (hg _ _ (cnormOn_taylorTrunc_le_idx_aux M z hz)).div_const _)

end Evolution
end BoussinesqBlowup
