/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.NodeGram
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassBound

/-!
# The row weights of the gradient rule from level 8's words

## Motivation

The bound of the gradient energy from node approximations
(`sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes`) asks for numbers `ω a` above the trapezoid
weight times `(sin βₐ / cos² βₐ)²`. Level 8 has, for the mass, integers above `2⁶⁴ tan² βₐ`
computed from the stored words of the rule 606. Do they give the weights of the gradient rule
too?

## The idea

Yes, with no new computation: `sin² β / cos⁴ β = tan² β · (1 + tan² β)`. So if
`tan² β ≤ m / 2⁶⁴` then `sin² β / cos⁴ β ≤ m (2⁶⁴ + m) / 2¹²⁸`, and `m = massTanWeight lit (2a)` is
level 8's integer. At the two end nodes the factor of the weighted gradient is zero.

## Main results

* `sin_sq_div_cos_pow_four` (scope: all `β` with `cos β ≠ 0`).
* `sq_sin_div_cos_sq_le` (all `β` with `cos β ≠ 0`, all bounds `m / 2⁶⁴` of `tan² β`).
* `gradOmega`, `quarterTrapezoidWeight_mul_gradNodeT_sq_le` (all literals of sound words of the
  rule 606, all rows `a ≤ 303`): the hypothesis `hω` of
  `sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes` for `N = 303`.

## Relations

`massTanWeight` and `tan_sq_le_massTanWeight` are level 8's
(`Profile/FiniteRank/MassGramCheck.lean`); the statement is the twin of
`quarterTrapezoidWeight_mul_massNodeT_sq_le` (`Profile/FiniteRank/MassBound.lean`).
`gradNodeT` is in `Exact/Trial/NodeGram.lean`.

## What stays open

The sum `∑ₐ gradOmega lit a` is not evaluated here: it is a kernel reduction of
`∑ m (2⁶⁴ + m)` over the 302 interior rows, as `massRowWeight_sum` is for the mass. For the words
of the rule 606 the kernel evaluates it in `ExactCert/TrialGram/GradWeightSums.lean`
(`sum_gradRowWeight`, `trialGradRowWeightSum_le`), and `sum_gradOmega_mul_eq`
(`Exact/Trial/GradRowSums.lean`) writes the sum of `gradOmega` with these integers.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis CAS.Numerics Finset
open CAS.Analysis

/-- `sin² β / cos⁴ β = tan² β (1 + tan² β)` where `cos β ≠ 0`. -/
theorem sin_sq_div_cos_pow_four {β : ℝ} (hc : Real.cos β ≠ 0) :
    Real.sin β ^ 2 / Real.cos β ^ 4 = Real.tan β ^ 2 * (1 + Real.tan β ^ 2) := by
  have h1 : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have hs : Real.tan β * Real.cos β = Real.sin β := Real.tan_mul_cos hc
  rw [div_eq_iff (pow_ne_zero 4 hc)]
  linear_combination (-(Real.sin β + Real.tan β * Real.cos β) *
    (1 + Real.tan β ^ 2 * Real.cos β ^ 2)) * hs - (Real.tan β ^ 2 * Real.cos β ^ 2) * h1

/-- If `tan² β ≤ m / 2⁶⁴` then `(sin β / cos² β)² ≤ m (2⁶⁴ + m) / 2¹²⁸`. -/
theorem sq_sin_div_cos_sq_le {β m : ℝ} (hc : Real.cos β ≠ 0)
    (ht : Real.tan β ^ 2 ≤ m / 2 ^ 64) :
    (Real.sin β / Real.cos β ^ 2) ^ 2 ≤ m * (2 ^ 64 + m) / 2 ^ 128 := by
  have h0 : 0 ≤ Real.tan β ^ 2 := sq_nonneg _
  have e : (Real.sin β / Real.cos β ^ 2) ^ 2 = Real.sin β ^ 2 / Real.cos β ^ 4 := by
    ring
  rw [e, sin_sq_div_cos_pow_four hc]
  calc Real.tan β ^ 2 * (1 + Real.tan β ^ 2) ≤ m / 2 ^ 64 * (1 + m / 2 ^ 64) :=
        mul_le_mul ht (by linarith) (by linarith) (h0.trans ht)
    _ = m * (2 ^ 64 + m) / 2 ^ 128 := by ring

/-- The weight of the `β` row `a` of the gradient rule: `π / 606 · m (2⁶⁴ + m) / 2¹²⁸` with
`m = massTanWeight lit (2a)`, and zero at the two end rows. -/
def gradOmega (lit : ℕ) (a : Fin 304) : ℝ :=
  if (a : ℕ) = 0 ∨ (a : ℕ) = 303 then 0
  else Real.pi / 606 * ((massTanWeight lit (2 * a) : ℝ) *
    (2 ^ 64 + (massTanWeight lit (2 * a) : ℝ))) / 2 ^ 128

/-- **The row weights of the gradient rule bound the trapezoid weights times `gradNodeT²`.** At
the two end rows both sides are zero. At an interior row the trapezoid weight is `π / 606`, and
`gradNodeT² = sin² β / cos⁴ β ≤ m (2⁶⁴ + m) / 2¹²⁸` by `sq_sin_div_cos_sq_le` for level 8's bound
`tan² β ≤ m / 2⁶⁴`. -/
theorem quarterTrapezoidWeight_mul_gradNodeT_sq_le {lit : ℕ} (hlit : WordsSound 606 lit)
    (a : Fin (303 + 1)) :
    quarterTrapezoidWeight 303 a * gradNodeT 303 a ^ 2 ≤ gradOmega lit a := by
  -- The cases and the algebra of `quarterTrapezoidWeight_mul_massNodeT_sq_le`.
  have hπ := Real.pi_pos
  by_cases h0 : (a : ℕ) = 0
  · have hT : gradNodeT 303 a = 0 := by simp [gradNodeT, h0]
    have hΩ : gradOmega lit a = 0 := by simp [gradOmega, h0]
    rw [hT, hΩ]
    exact le_of_eq (by ring)
  by_cases h3 : (a : ℕ) = 303
  · have hT : gradNodeT 303 a = 0 := by simp [gradNodeT, h3]
    have hΩ : gradOmega lit a = 0 := by simp [gradOmega, h3]
    rw [hT, hΩ]
    exact le_of_eq (by ring)
  · have ha := a.isLt
    have hf : trapezoidFactor 303 a = 1 := by simp [trapezoidFactor, h0, h3]
    have hlt : ((a : ℕ) : ℝ) < 303 := by exact_mod_cast (show (a : ℕ) < 303 by omega)
    have hpos : (0 : ℝ) < ((a : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hβ0 : 0 < ((a : ℕ) : ℝ) * Real.pi / (2 * 303) := by positivity
    have hβ1 : ((a : ℕ) : ℝ) * Real.pi / (2 * 303) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have hc : Real.cos (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩).ne'
    have ht := tan_sq_le_massTanWeight hlit (a' := 2 * a) (by omega) (by omega)
    rw [show ((2 * (a : ℕ) : ℕ) : ℝ) * Real.pi / (2 * 606) = ((a : ℕ) : ℝ) * Real.pi / (2 * 303)
      by push_cast; ring] at ht
    have hkey := sq_sin_div_cos_sq_le hc ht
    have hT : gradNodeT 303 a = Real.sin (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) /
        Real.cos (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) ^ 2 := by
      simp [gradNodeT, h3]
    have hΩ : gradOmega lit a = Real.pi / 606 * ((massTanWeight lit (2 * a) : ℝ) *
        (2 ^ 64 + (massTanWeight lit (2 * a) : ℝ))) / 2 ^ 128 := by
      simp [gradOmega, h0, h3]
    have hw : quarterTrapezoidWeight 303 a = Real.pi / (2 * 303) := by
      simp [quarterTrapezoidWeight, hf]
    rw [hT, hΩ, hw]
    calc Real.pi / (2 * 303) * (Real.sin (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) /
          Real.cos (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) ^ 2) ^ 2
        ≤ Real.pi / (2 * 303) * ((massTanWeight lit (2 * a) : ℝ) *
          (2 ^ 64 + (massTanWeight lit (2 * a) : ℝ)) / 2 ^ 128) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = Real.pi / 606 * ((massTanWeight lit (2 * a) : ℝ) *
          (2 ^ 64 + (massTanWeight lit (2 * a) : ℝ))) / 2 ^ 128 := by ring

end NavierStokes.Nonuniqueness.FiniteRank
