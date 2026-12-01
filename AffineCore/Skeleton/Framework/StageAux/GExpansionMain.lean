/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GExpansionArith
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The main estimate of the normal gradient expansion

`gWindowAroundAkappa`: with the four inputs of the expansion (gradient ratio, old term, relative
tilt, covector length), the normal gradient `G` is within a relative error
`(2 (KA + KE1CS + 2 Kog + Krho) + 2) εs` of `A χ sin ϑ`, the previous gradient times the covector
length times the sine of the relative tilt. `gWindowAlong_of` is the window of `G / (σ² sin s)`
along a set of times.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionMain

open GExpansionArith

/-- For `y ∈ [0, 1]` and `χ ∈ [e^{-y}, e^y]`, `|1/χ - 1| ≤ 2 y`. -/
private theorem abs_inv_sub_one_le {χ y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hlo : Real.exp (-y) ≤ χ)
    (hhi : χ ≤ Real.exp y) : |χ⁻¹ - 1| ≤ 2 * y := by
  have hχ0 : 0 < χ := lt_of_lt_of_le (Real.exp_pos _) hlo
  rw [abs_le]
  constructor
  · have hm : χ * Real.exp (-y) ≤ Real.exp y * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right hhi (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have h1 : Real.exp (-y) ≤ χ⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hχ0]; linarith
    have := Real.add_one_le_exp (-y)
    linarith
  · have hm : Real.exp (-y) * Real.exp y ≤ χ * Real.exp y :=
      mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have h1 : χ⁻¹ ≤ Real.exp y := by rw [inv_eq_one_div, div_le_iff₀ hχ0]; linarith
    have h2 := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg hy]; exact hy1)
    rw [abs_of_nonneg hy] at h2
    have := (abs_le.1 h2).2
    linarith

set_option maxHeartbeats 800000 in
-- 10 `nlinarith` calls, each with up to 37 hypotheses on 12 real variables in context
/-- Relative error bound `|G - A χ sin ϑ| ≤ ((2 (KA + KE1CS + 2 Kog + Krho) + 2) εs) A χ sin ϑ` from
the four inputs of the growth-rate expansion. -/
theorem gWindowAroundAkappa (KA KE1CS Kog Krho εs σ s G A old ϑ χ : ℝ) :
    0 < σ → 0 < s → s ≤ 1 → 0 ≤ εs →
    (KA + KE1CS + 2 * Kog + Krho) * εs ≤ 1 / 4 →
    G = A * Real.sin ϑ + old →
    |A / σ ^ 2 - 1| ≤ KA * εs → |old| ≤ Kog * εs * (σ ^ 2 * s) → (1 - KE1CS * εs) * s ≤ ϑ → ϑ ≤ s →
    Real.exp (-(Krho * εs)) ≤ χ → χ ≤ Real.exp (Krho * εs) →
      |G - A * (χ * Real.sin ϑ)| ≤ ((2 * (KA + KE1CS + 2 * Kog + Krho) + 2) * εs) * (A *
        (χ * Real.sin ϑ)) := by
  intro hσ hs hs1 _ hsm hG hI1 hI2 hϑlo hϑs hχlo hχhi
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hKA : 0 ≤ KA * εs := (abs_nonneg _).trans hI1
  have hK3 : 0 ≤ KE1CS * εs := by nlinarith
  have hKog : 0 ≤ Kog * εs := by
    have h0 : 0 ≤ Kog * εs * (σ ^ 2 * s) := (abs_nonneg old).trans hI2
    have hσs : 0 < σ ^ 2 * s := by positivity
    by_contra hneg
    have : Kog * εs * (σ ^ 2 * s) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hσs
    linarith
  have hKρ : 0 ≤ Krho * εs := by
    have := hχlo.trans hχhi
    rw [Real.exp_le_exp] at this
    linarith
  have hKρ1 : Krho * εs ≤ 1 := by linarith
  have hK31 : KE1CS * εs ≤ 1 := by linarith
  have hπ : s ≤ Real.pi := hs1.trans (by linarith [Real.pi_gt_three])
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_gt_three])
  have hϑ0 : 0 ≤ ϑ := le_trans (mul_nonneg (by linarith) hs.le) hϑlo
  have hsinϑ : (1 - KE1CS * εs) * Real.sin s ≤ Real.sin ϑ := by
    have hch := sin_chord hϑ0 hϑs hs hπ
    have h1 : (1 - KE1CS * εs) * s * Real.sin s ≤ ϑ * Real.sin s :=
      mul_le_mul_of_nonneg_right hϑlo hsin.le
    nlinarith
  have hsinϑ0 : 0 ≤ Real.sin ϑ := Real.sin_nonneg_of_nonneg_of_le_pi hϑ0 (hϑs.trans hπ)
  have hsin34 : 3 / 4 * s ≤ Real.sin s := by
    have h := Real.sin_gt_sub_cube hs
    have h2 : s ^ 2 ≤ 1 := by nlinarith
    have h3 : s ^ 3 ≤ s := by nlinarith
    nlinarith
  have hA : (1 - KA * εs) * σ ^ 2 ≤ A := by
    have h1 := (abs_le.1 hI1).1
    have : (1 - KA * εs) ≤ A / σ ^ 2 := by linarith
    rw [le_div_iff₀ hσ2] at this; linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by nlinarith) hA
  have hχ1 : 1 - Krho * εs ≤ χ := by have := Real.add_one_le_exp (-(Krho * εs)); linarith
  have hχ0 : 0 < χ := lt_of_lt_of_le (by linarith) hχ1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, A * (χ * Real.sin ϑ) = T := ⟨_, rfl⟩
  rw [hT]
  have hT1 : (1 - KA * εs) * (1 - Krho * εs) * (1 - KE1CS * εs) * (σ ^ 2 * Real.sin s) ≤ T := by
    have h1 : (1 - KA * εs) * σ ^ 2 * ((1 - Krho * εs) * ((1 - KE1CS * εs) * Real.sin s)) ≤
        T := by
      rw [← hT]
      apply mul_le_mul hA _ (by positivity) hA0.le
      exact mul_le_mul hχ1 hsinϑ (mul_nonneg (by linarith) hsin.le) hχ0.le
    have e : (1 - KA * εs) * (1 - Krho * εs) * (1 - KE1CS * εs) * (σ ^ 2 * Real.sin s) =
        (1 - KA * εs) * σ ^ 2 * ((1 - Krho * εs) * ((1 - KE1CS * εs) * Real.sin s)) := by ring
    rw [e]; exact h1
  have hprod : 3 / 4 ≤ (1 - KA * εs) * (1 - Krho * εs) * (1 - KE1CS * εs) := by
    have h12 : 1 - (KA * εs + Krho * εs) ≤ (1 - KA * εs) * (1 - Krho * εs) := by nlinarith
    have h0 : 0 ≤ (1 - KA * εs) * (1 - Krho * εs) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hT2 : 9 / 16 * (σ ^ 2 * s) ≤ T := by
    have hσsin : 0 ≤ σ ^ 2 * Real.sin s := by positivity
    have h34 : 3 / 4 * (σ ^ 2 * Real.sin s) ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right hprod hσsin) hT1
    have h916 : 9 / 16 * (σ ^ 2 * s) ≤ 3 / 4 * (σ ^ 2 * Real.sin s) := by
      have := mul_le_mul_of_nonneg_left hsin34 hσ2.le
      nlinarith
    exact h916.trans h34
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT2
  have hid : G - T = T * (χ⁻¹ - 1) + old := by grind
  have hinv : |χ⁻¹ - 1| ≤ 2 * (Krho * εs) := abs_inv_sub_one_le hKρ hKρ1 hχlo hχhi
  have hterm1 : |T * (χ⁻¹ - 1)| ≤ 2 * (Krho * εs) * T := by
    rw [abs_mul, abs_of_pos hT0]
    calc T * |χ⁻¹ - 1| ≤ T * (2 * (Krho * εs)) := mul_le_mul_of_nonneg_left hinv hT0.le
      _ = 2 * (Krho * εs) * T := by ring
  have hterm2 : |old| ≤ 16 / 9 * (Kog * εs) * T := by
    calc |old| ≤ Kog * εs * (σ ^ 2 * s) := hI2
      _ ≤ Kog * εs * (16 / 9 * T) := mul_le_mul_of_nonneg_left (by linarith) hKog
      _ = 16 / 9 * (Kog * εs) * T := by ring
  rw [hid]
  calc |T * (χ⁻¹ - 1) + old| ≤ |T * (χ⁻¹ - 1)| + |old| := abs_add_le _ _
    _ ≤ 2 * (Krho * εs) * T + 16 / 9 * (Kog * εs) * T := add_le_add hterm1 hterm2
    _ ≤ ((2 * (KA + KE1CS + 2 * Kog + Krho) + 2) * εs) * T := by
      nlinarith [hT0, hKA, hK3, hKog, hKρ]

/-- If at every time of `T` the three inputs hold and `(KA + KE1CS + 2 Kog) εs ≤ 1/2`, then
`G / (σ² sin s)` lies in `1 ± (KA + KE1CS + 2 Kog) εs` on `T`. -/
theorem gWindowAlong_of {ι : Type*} (T : Set ι) {σ s εs KA KE1CS Kog : ℝ} {G A ϑ : ι → ℝ}
    (hσ : 0 < σ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hI1 : ∀ t ∈ T, |A t / σ ^ 2 - 1| ≤ KA * εs)
    (hI2 : ∀ t ∈ T, |G t - A t * Real.sin (ϑ t)| ≤ Kog * εs * (σ ^ 2 * s))
    (hI3 : ∀ t ∈ T, (1 - KE1CS * εs) * s ≤ ϑ t ∧ ϑ t ≤ s)
    (hsm : (KA + KE1CS + 2 * Kog) * εs ≤ 1 / 2) :
    ∀ t ∈ T, 1 - (KA + KE1CS + 2 * Kog) * εs ≤ G t / (σ ^ 2 * Real.sin s) ∧
      G t / (σ ^ 2 * Real.sin s) ≤ 1 + (KA + KE1CS + 2 * Kog) * εs := by
  intro t ht
  have h1 := hI1 t ht
  have h2 := hI2 t ht
  obtain ⟨h3lo, h3hi⟩ := hI3 t ht
  have hKA : 0 ≤ KA * εs := (abs_nonneg _).trans h1
  have hK3 : 0 ≤ KE1CS * εs := by nlinarith
  have hKog : 0 ≤ Kog * εs := by
    have h0 : 0 ≤ Kog * εs * (σ ^ 2 * s) := (abs_nonneg _).trans h2
    have hσs : 0 < σ ^ 2 * s := by positivity
    by_contra hneg
    have : Kog * εs * (σ ^ 2 * s) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hσs
    linarith
  have hK31 : KE1CS * εs ≤ 1 := by linarith
  have hG : G t = A t * Real.sin (ϑ t) + (G t - A t * Real.sin (ϑ t)) := by ring
  have h2' : |G t - A t * Real.sin (ϑ t)| ≤ Kog * εs * σ ^ 2 * s := by rw [mul_assoc]; exact h2
  rw [hG]
  obtain ⟨hlo, hhi⟩ := calG_window_of_theta hσ hs hs1 h1 h2' h3hi h3lo hK31
  exact ⟨hlo, hhi.trans (by nlinarith)⟩

end GExpansionMain
end StageAux
end Skeleton
end AffineCore
