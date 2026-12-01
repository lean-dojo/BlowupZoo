/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.MeanInequalities

/-!
# Young's inequality with an absorbed factor

## Motivation

An energy estimate often ends with a product `K A^{1-α} B^{1+α}`, where `B` is the norm that the
left side controls, and one wants to absorb `B²`. In the uniqueness theorem of Prodi and Serrin
(the condition (1.3) of Hou, Wang and Yang, arXiv:2509.25116v3) the product is
`‖u‖_q ‖w‖₂^{1-3/q} ‖∇w‖₂^{1+3/q}`, with `α = 3/q`.

## The idea

Young's inequality `x y ≤ x^p/p + y^{p'}/p'` with `p = 2/(1+α)`, `p' = 2/(1-α)`, applied to
`x = c B^{1+α}` and `y = K A^{1-α}/c`. The constant `c` is chosen with `c^p/p = ε`.

## Main results

* `Real.exists_mul_rpow_mul_rpow_le` (**all** `0 < α < 1`, all `ε > 0`): there is `C ≥ 0` with
  `K A^{1-α} B^{1+α} ≤ ε B² + C K^{2/(1-α)} A²` for all `K, A, B ≥ 0`.
* `Real.sq_mul_rpow_le`, `Real.mul_rpow_half_le`, `Real.mul_sqrt_rpow_le` (**all** `0 < α < 1`,
  all `N, X ≥ 0`): the forms with constant `1`, `N² X^α ≤ N^{2/(1-α)} + X` and
  `N X^{(1+α)/2} ≤ N^{2/(1-α)} + X`, the second also with `(√X)^{1+α}` on the left. They show
  that the two weights of the cross identity of Prodi and Serrin are integrable.

## Relations

Uses Mathlib's `Real.young_inequality_of_nonneg` and
`Real.geom_mean_le_arith_mean2_weighted`. The forms with constant `1` are used by
`PDE.Analysis.Evolution.WeakStrong.integrable_strongWeight_sq`,
`integrable_weakWeight_rpow` and `ae_norm_sub_sq_add_le`.

## What stays open

The constant is `C = (1-α)/2 · (2ε/(1+α))^{-(1+α)/(1-α)}`; it is not stated.
-/

@[expose] public section

namespace Real

/-- **Young's inequality with an absorbed factor.** For `0 < α < 1` and `ε > 0` there is `C ≥ 0`
such that for all `K, A, B ≥ 0`

`K A^{1-α} B^{1+α} ≤ ε B² + C K^{2/(1-α)} A²`. -/
theorem exists_mul_rpow_mul_rpow_le {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K A B : ℝ, 0 ≤ K → 0 ≤ A → 0 ≤ B →
      K * A ^ (1 - α) * B ^ (1 + α) ≤ ε * B ^ 2 + C * K ^ (2 / (1 - α)) * A ^ 2 := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  set p : ℝ := 2 / (1 + α) with hp
  set p' : ℝ := 2 / (1 - α) with hp'
  have hp0 : 0 < p := by positivity
  have hp'0 : 0 < p' := by positivity
  have hconj : p.HolderConjugate p' := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [hp, lt_div_iff₀ h2]
      linarith
    · rw [hp, hp', inv_div, inv_div]
      ring
  set c : ℝ := (ε * p) ^ p⁻¹ with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcp : c ^ p = ε * p := by
    rw [hc, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  refine ⟨(c ^ p')⁻¹ / p', by positivity, fun K A B hK hA hB ↦ ?_⟩
  have hx : 0 ≤ c * B ^ (1 + α) := by positivity
  have hy : 0 ≤ K * A ^ (1 - α) / c := by positivity
  have hY := Real.young_inequality_of_nonneg hx hy hconj
  have hxy : c * B ^ (1 + α) * (K * A ^ (1 - α) / c) = K * A ^ (1 - α) * B ^ (1 + α) := by
    field_simp
  have hxp : (c * B ^ (1 + α)) ^ p / p = ε * B ^ 2 := by
    rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hB _), hcp, ← Real.rpow_mul hB,
      show (1 + α) * p = 2 by rw [hp]; field_simp, Real.rpow_two]
    field_simp
  have hyp : (K * A ^ (1 - α) / c) ^ p' / p' = (c ^ p')⁻¹ / p' * K ^ (2 / (1 - α)) * A ^ 2 := by
    rw [Real.div_rpow (by positivity) hc0.le, Real.mul_rpow hK (Real.rpow_nonneg hA _),
      ← Real.rpow_mul hA, show (1 - α) * p' = 2 by rw [hp']; field_simp, Real.rpow_two]
    field_simp
    rw [hp']
    ring
  rw [hxy, hxp, hyp] at hY
  exact hY

/-- `N² X^α ≤ N^{2/(1-α)} + X` for `N, X ≥ 0` and `0 < α < 1`: the weighted inequality between
the geometric and the arithmetic mean, with the weights `1 - α` and `α`. -/
theorem sq_mul_rpow_le {α N X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hX : 0 ≤ X) :
    N ^ 2 * X ^ α ≤ N ^ (2 / (1 - α)) + X := by
  have h1 : 0 ≤ N ^ (2 / (1 - α)) := Real.rpow_nonneg hN _
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - α) (w₂ := α)
    (p₁ := N ^ (2 / (1 - α))) (p₂ := X) (by linarith) hα0.le h1 hX (by ring)
  rw [← Real.rpow_mul hN, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - α ≠ 0),
    Real.rpow_two] at h
  nlinarith [mul_nonneg hα0.le h1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - α) hX]

/-- `N X^{(1+α)/2} ≤ N^{2/(1-α)} + X` for `N, X ≥ 0` and `0 < α < 1`: the weighted inequality
between the geometric and the arithmetic mean, with the weights `(1 - α)/2` and `(1 + α)/2`. -/
theorem mul_rpow_half_le {α N X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hX : 0 ≤ X) :
    N * X ^ ((1 + α) / 2) ≤ N ^ (2 / (1 - α)) + X := by
  have h1 : 0 ≤ N ^ (2 / (1 - α)) := Real.rpow_nonneg hN _
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1 - α) / 2) (w₂ := (1 + α) / 2)
    (p₁ := N ^ (2 / (1 - α))) (p₂ := X) (by linarith) (by linarith) h1 hX (by ring)
  have e1 : (N ^ (2 / (1 - α))) ^ ((1 - α) / 2) = N := by
    rw [← Real.rpow_mul hN, show 2 / (1 - α) * ((1 - α) / 2) = 1 by
      field_simp [(by linarith : (1 : ℝ) - α ≠ 0)], Real.rpow_one]
  rw [e1] at h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 + α) / 2) h1,
    mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - α) / 2) hX]

/-- `N (√X)^{1+α} ≤ N^{2/(1-α)} + X` for `N, X ≥ 0` and `0 < α < 1`: `mul_rpow_half_le` with
Mathlib's `Real.rpow_div_two_eq_sqrt`. -/
theorem mul_sqrt_rpow_le {α N X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hX : 0 ≤ X) :
    N * √X ^ (1 + α) ≤ N ^ (2 / (1 - α)) + X := by
  rw [← Real.rpow_div_two_eq_sqrt (1 + α) hX]
  exact mul_rpow_half_le hα0 hα1 hN hX

end Real
