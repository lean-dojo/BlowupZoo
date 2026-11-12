/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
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
# Arithmetic of relative windows

Elementary lemmas on quantities known to lie in a relative window `[1 - a, 1 + b]`: products, square
roots, inverses, and the sine ratio `sin ϑ / sin s` for `ϑ` close to `s`. They assemble the windows
of the growth-rate expansion (`calG_window`, `calG_window_of_theta`, `gamma_window`).
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionArith

/-- If `|εA| ≤ K ε`, `r ∈ [1 - K' ε, 1]` and `|q| ≤ 2 K'' ε`, then `(1 + εA) r + q` lies in
`[1 - (K + K' + 2 K'') ε, 1 + (K + 2 K'') ε]`. -/
private theorem window_of_split {εA r q K K' K'' ε : ℝ}
    (hA : |εA| ≤ K * ε) (hr : 1 - K' * ε ≤ r ∧ r ≤ 1) (hK'ε : K' * ε ≤ 1)
    (hq : |q| ≤ 2 * K'' * ε) :
    1 - (K + K' + 2 * K'') * ε ≤ (1 + εA) * r + q ∧
      (1 + εA) * r + q ≤ 1 + (K + 2 * K'') * ε := by
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  have hr0 : 0 ≤ r := by linarith
  constructor
  · have h1 : (1 - K * ε) * r ≤ (1 + εA) * r := mul_le_mul_of_nonneg_right (by linarith) hr0
    have h2 : 1 - (K + K') * ε ≤ (1 - K * ε) * r := by nlinarith
    linarith
  · have h1 : (1 + εA) * r ≤ (1 + K * ε) * r := mul_le_mul_of_nonneg_right (by linarith) hr0
    have h2 : (1 + K * ε) * r ≤ (1 + K * ε) * 1 := mul_le_mul_of_nonneg_left hr.2 (by linarith)
    linarith

/-- A number in `[1 - a, 1 + b]` has its square root in the same window. -/
theorem sqrt_window {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : 1 - a ≤ x) (hhi : x ≤ 1 + b) :
    1 - a ≤ Real.sqrt x ∧ Real.sqrt x ≤ 1 + b := by
  constructor
  · rcases le_or_gt (1 - a) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg x)
    · have : (1 - a) ^ 2 ≤ x := by nlinarith
      calc 1 - a = Real.sqrt ((1 - a) ^ 2) := by rw [Real.sqrt_sq h.le]
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt this
  · have hx1 : x ≤ (1 + b) ^ 2 := by nlinarith
    calc Real.sqrt x ≤ Real.sqrt ((1 + b) ^ 2) := Real.sqrt_le_sqrt hx1
      _ = 1 + b := Real.sqrt_sq (by linarith)

/-- For `c ≤ 1/2`, the inverse of a number in `[1 - c, 1 + c]` lies in `[1 - c, 1 + 2c]`. -/
theorem inv_window {x c : ℝ} (hc2 : c ≤ 1 / 2) (hlo : 1 - c ≤ x) (hhi : x ≤ 1 + c) :
    1 - c ≤ x⁻¹ ∧ x⁻¹ ≤ 1 + 2 * c := by
  have hc : 0 ≤ c := by linarith
  have hx : 0 < x := by linarith
  have hinv : x⁻¹ = 1 / x := (one_div x).symm
  constructor
  · rw [hinv, le_div_iff₀ hx]; nlinarith
  · rw [hinv, div_le_iff₀ hx]; nlinarith

/-- The product of numbers in `[1 - a, 1 + a']` and `[1 - b, 1 + b']` lies in
`[1 - (a + b), 1 + (a' + b' + a' b')]`. -/
theorem mul_window {x y a a' b b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hx : 1 - a ≤ x ∧ x ≤ 1 + a') (hy : 1 - b ≤ y ∧ y ≤ 1 + b') :
    1 - (a + b) ≤ x * y ∧ x * y ≤ 1 + (a' + b' + a' * b') := by
  have hy0 : 0 ≤ y := by linarith
  constructor
  · have h1 : (1 - a) * y ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
    have : (1 - a) * (1 - b) ≤ (1 - a) * y := mul_le_mul_of_nonneg_left hy.1 (by linarith)
    nlinarith
  · have h1 : x * y ≤ (1 + a') * y := mul_le_mul_of_nonneg_right hx.2 hy0
    have h2 : (1 + a') * y ≤ (1 + a') * (1 + b') := mul_le_mul_of_nonneg_left hy.2 (by linarith)
    nlinarith

/-- The square root of such a product lies in the same window. -/
private theorem sqrt_mul_window {x y a a' b b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b)
    (hb' : 0 ≤ b')
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hx : 1 - a ≤ x ∧ x ≤ 1 + a') (hy : 1 - b ≤ y ∧ y ≤ 1 + b') :
    1 - (a + b) ≤ Real.sqrt (x * y) ∧ Real.sqrt (x * y) ≤ 1 + (a' + b' + a' * b') := by
  obtain ⟨hlo, hhi⟩ := mul_window ha ha' hb ha1 hb1 hx hy
  exact sqrt_window (by linarith) (by nlinarith) hlo hhi

/-- For `0 ≤ ϑ ≤ s ≤ π`, `ϑ sin s ≤ s sin ϑ` (concavity of the sine). -/
theorem sin_chord {ϑ s : ℝ} (h0 : 0 ≤ ϑ) (hϑ : ϑ ≤ s) (hs : 0 < s) (hπ : s ≤ Real.pi) :
    ϑ * Real.sin s ≤ s * Real.sin ϑ := by
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hmems : s ∈ Set.Icc 0 Real.pi := ⟨hs.le, hπ⟩
  have hb : 0 ≤ ϑ / s := div_nonneg h0 hs.le
  have ha : 0 ≤ 1 - ϑ / s := by rw [sub_nonneg, div_le_one hs]; exact hϑ
  have h := hconc.2 hmem0 hmems ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  rw [div_mul_cancel₀ ϑ hs.ne'] at h
  have := mul_le_mul_of_nonneg_left h hs.le
  calc ϑ * Real.sin s = s * (ϑ / s * Real.sin s) := by field_simp
    _ ≤ s * Real.sin ϑ := this

/-- For `0 ≤ s ≤ π/2`, `s ≤ 2 sin s`. -/
theorem le_two_sin {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ Real.pi / 2) : s ≤ 2 * Real.sin s := by
  have h := Real.mul_le_sin h0 h1
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h
  nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])]

/-- For `0 < s ≤ 1` and `ϑ ∈ [(1 - K3 ε) s, s]`, the ratio `sin ϑ / sin s` lies in
`[1 - K3 ε, 1]`. -/
theorem sin_ratio_window {ϑ s K3 ε : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hϑs : ϑ ≤ s)
    (hϑlo : (1 - K3 * ε) * s ≤ ϑ) (hK31 : K3 * ε ≤ 1) :
    1 - K3 * ε ≤ Real.sin ϑ / Real.sin s ∧ Real.sin ϑ / Real.sin s ≤ 1 := by
  have hπ : s ≤ Real.pi := hs1.trans (by linarith [Real.pi_gt_three])
  have hϑ0 : 0 ≤ ϑ := le_trans (mul_nonneg (by linarith) hs.le) hϑlo
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_gt_three])
  constructor
  · rw [le_div_iff₀ hsin]
    have hch := sin_chord hϑ0 hϑs hs hπ
    have h1 : (1 - K3 * ε) * Real.sin s * s ≤ ϑ * Real.sin s := by nlinarith [hsin.le]
    nlinarith
  · rw [div_le_one hsin]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
      (hs1.trans (by linarith [Real.pi_gt_three])) hϑs

/-- Window for `(A ϑs + old) / (σ² κ₀)` from the three inputs: `A / σ²` near one, `old` small,
`ϑs / κ₀` in `[1 - K3 ε, 1]`. -/
private theorem calG_window {σ s A ϑs old κ₀ ε KA K3 Kog : ℝ} (hσ : 0 < σ) (hκ₀ : 0 < κ₀)
    (hsκ : s ≤ 2 * κ₀) (hKog : 0 ≤ Kog * ε)
    (hI1 : |A / σ ^ 2 - 1| ≤ KA * ε) (hI2 : |old| ≤ Kog * ε * σ ^ 2 * s)
    (hI3 : 1 - K3 * ε ≤ ϑs / κ₀ ∧ ϑs / κ₀ ≤ 1) (hK3 : K3 * ε ≤ 1) :
    1 - (KA + K3 + 2 * Kog) * ε ≤ (A * ϑs + old) / (σ ^ 2 * κ₀) ∧
      (A * ϑs + old) / (σ ^ 2 * κ₀) ≤ 1 + (KA + 2 * Kog) * ε := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hsplit : (A * ϑs + old) / (σ ^ 2 * κ₀) =
      (1 + (A / σ ^ 2 - 1)) * (ϑs / κ₀) + old / (σ ^ 2 * κ₀) := by ring
  have hq : |old / (σ ^ 2 * κ₀)| ≤ 2 * Kog * ε := by
    rw [abs_div, abs_of_pos (mul_pos hσ2 hκ₀), div_le_iff₀ (mul_pos hσ2 hκ₀)]
    have h1 : Kog * ε * σ ^ 2 * s ≤ Kog * ε * σ ^ 2 * (2 * κ₀) :=
      mul_le_mul_of_nonneg_left hsκ (mul_nonneg hKog hσ2.le)
    nlinarith
  rw [hsplit]
  exact window_of_split hI1 hI3 hK3 hq

/-- `calG_window` with `ϑs = sin ϑ` and `κ₀ = sin s`. -/
theorem calG_window_of_theta {σ s A ϑ old ε KA K3 Kog : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (hs1 : s ≤ 1)
    (hI1 : |A / σ ^ 2 - 1| ≤ KA * ε) (hI2 : |old| ≤ Kog * ε * σ ^ 2 * s)
    (hϑs : ϑ ≤ s) (hϑlo : (1 - K3 * ε) * s ≤ ϑ) (hK31 : K3 * ε ≤ 1) :
    1 - (KA + K3 + 2 * Kog) * ε ≤ (A * Real.sin ϑ + old) / (σ ^ 2 * Real.sin s) ∧
      (A * Real.sin ϑ + old) / (σ ^ 2 * Real.sin s) ≤ 1 + (KA + 2 * Kog) * ε := by
  have hπ2 : s ≤ Real.pi / 2 := hs1.trans (by linarith [Real.pi_gt_three])
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_gt_three])
  have hKog : 0 ≤ Kog * ε := by
    have h0 : 0 ≤ Kog * ε * σ ^ 2 * s := (abs_nonneg old).trans hI2
    have hσs : 0 < σ ^ 2 * s := by positivity
    by_contra hneg
    push Not at hneg
    have : Kog * ε * σ ^ 2 * s < 0 := by nlinarith
    linarith
  exact calG_window hσ hsin (le_two_sin hs.le hπ2) hKog hI1 hI2
    (sin_ratio_window hs hs1 hϑs hϑlo hK31) hK31

/-- If `g ∈ 1 ± Kg ε` and `r ∈ [1 - K3 ε, 1]`, then `sqrt (g r) ∈ [1 - (Kg + K3) ε, 1 + Kg ε]`. -/
theorem gamma_window {g r Kg K3 ε : ℝ} (hε : 0 ≤ ε) (hKg : 0 ≤ Kg) (hK3 : 0 ≤ K3)
    (hKg1 : Kg * ε ≤ 1) (hK31 : K3 * ε ≤ 1)
    (hg : 1 - Kg * ε ≤ g ∧ g ≤ 1 + Kg * ε) (hr : 1 - K3 * ε ≤ r ∧ r ≤ 1) :
    1 - (Kg + K3) * ε ≤ Real.sqrt (g * r) ∧ Real.sqrt (g * r) ≤ 1 + Kg * ε := by
  have hr' : 1 - K3 * ε ≤ r ∧ r ≤ 1 + 0 := ⟨hr.1, by linarith [hr.2]⟩
  have h := sqrt_mul_window (mul_nonneg hKg hε) (mul_nonneg hKg hε) (mul_nonneg hK3 hε) le_rfl
    hKg1 hK31 hg hr'
  refine ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `sqrt (G sϑ) / (σ κ₀) = sqrt ((G / (σ² κ₀)) (sϑ / κ₀))`. -/
theorem sqrt_ratio_eq {G sϑ σ κ₀ : ℝ} (hσ : 0 < σ) (hκ₀ : 0 < κ₀) :
    Real.sqrt (G * sϑ) / (σ * κ₀) = Real.sqrt ((G / (σ ^ 2 * κ₀)) * (sϑ / κ₀)) := by
  have hσκ : 0 < σ * κ₀ := mul_pos hσ hκ₀
  rw [show (G / (σ ^ 2 * κ₀)) * (sϑ / κ₀) = (G * sϑ) / (σ * κ₀) ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hσκ.le]

end GExpansionArith
end StageAux
end Skeleton
end AffineCore
