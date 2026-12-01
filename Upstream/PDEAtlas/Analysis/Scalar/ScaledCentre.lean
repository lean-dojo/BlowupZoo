/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# A number close to a multiple of its centre

## Motivation

The last step of a certificate may be `|I - c y| ≤ c E`: a number `I`, an integral for
example, is within `c E` of `c` times a centre `y` that a program computes. The factor `c > 0`,
such as `4π q`, is known between two decimals `c₀ ≤ c ≤ c'`. Which bounds of `I` follow from
bounds of the centre, with the decimals in the place of `c`?

## The idea

The hypothesis says `c y - c E ≤ I ≤ c y + c E`, and it gives `E ≥ 0` because `c > 0`. If
`|y| ≤ Y`, then `|I| ≤ c (Y + E)`, and the factor may grow from `c` to `c'` because
`Y + E ≥ 0`. If `0 ≤ Y ≤ y`, then `I ≥ c Y - c E`, where `c Y ≥ c₀ Y` and `c E ≤ c' E`.

## Main results

* `abs_le_mul_add_of_abs_sub_mul_le` (scope: all real numbers with `0 < c ≤ c'`): from
  `|I - c y| ≤ c E` and `|y| ≤ Y`, `|I| ≤ c' (Y + E)`.
* `mul_sub_mul_le_of_abs_sub_mul_le` (all real numbers with `c₀ ≤ c ≤ c'` and `0 < c`): from
  `|I - c y| ≤ c E` and `0 ≤ Y ≤ y`, `c₀ Y - c' E ≤ I`.
* `abs_sub_mul_le_mul_of_le` (all real numbers with `0 < c ≤ c'`): from `|I - c y| ≤ c E`, the
  same distance is at most `c' E`.

## Relations

BlowupZoo's `abs_le_of_abs_sub_four_pi_mul_le` and `le_of_abs_sub_four_pi_mul_le`
(`NavierStokes/Nonuniqueness/Exact/OddFields/MassCross.lean`) are the cases `c = 4π q`,
`c₀ = 4 · 3.141592 · q` and `c' = 4 · 3.141593 · q`, with Mathlib's `Real.pi_gt_d6` and
`Real.pi_lt_d6`; `gramPhiRawOdd_enclosure`
(`NavierStokes/Nonuniqueness/ExactCert/OddMatrix/MassEnclosure.lean`) uses the third statement
with the same `c`. `CAS.Numerics.mul_sub_le_and_le_mul_add_of_abs_sub_mul_le`
(`Upstream/SymLean/Numerics/StoredMultiple.lean`) is the statement for integers with the same
factor on both sides: from `|ρ - u τ| ≤ N u` and `L ≤ τ ≤ U`, `u (L - N) ≤ ρ ≤ u (U + N)`.
`CAS.Numerics.abs_le_mul_add_of_abs_sub_le` of that module is the first statement here at
`c = c' = 2^r`, `y = τ`, `E = N`, `Y = C`, for integers and after the casts; the link is not
proved in Lean.
Three lemmas of BlowupZoo enlarge the factors of a bound from above that has no centre, and
are used to put a decimal in the place of `π`: `le_mul_of_le_pi_mul`
(`NavierStokes/Nonuniqueness/Exact/Transport/ForcingUpper.lean`), `node_bound_arith`
(`NavierStokes/Nonuniqueness/Exact/Trial/MassFinal.lean`) and the private `grad_bound_mono`
(`NavierStokes/Nonuniqueness/ExactCert/OddFields/GradientFinal.lean`). They are not rewritten
through the statements here. `abs_le_mul_add_of_abs_le`
(`PDE/Analysis/Scalar/Inequalities/Basic.lean`) enlarges the factor of a bound of `|r|` and has
no centre either. Mathlib has the steps (`abs_le`, `abs_mul`, `mul_le_mul_of_nonneg_left`) and
no statement of these shapes.

## What stays open

The statements are for real numbers. The same proofs work in a linearly ordered field; that
form is not stated. The two bounds of `c` are hypotheses: no enclosure of a constant is
computed here.
-/

@[expose] public section

namespace PDE.Analysis

/-- **A number close to a multiple of a small centre is small.** For real numbers with
`0 < c ≤ c'`: if `|I - c y| ≤ c E` and `|y| ≤ Y`, then `|I| ≤ c' (Y + E)`. By the triangle
inequality `|I| ≤ c (Y + E)`, and `Y + E ≥ 0`, so the factor may grow from `c` to `c'`. -/
theorem abs_le_mul_add_of_abs_sub_mul_le {I y Y E c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c')
    (h : |I - c * y| ≤ c * E) (hy : |y| ≤ Y) : |I| ≤ c' * (Y + E) := by
  have hE : 0 ≤ E := (mul_nonneg_iff_of_pos_left hc).mp ((abs_nonneg _).trans h)
  have hY : 0 ≤ Y := (abs_nonneg y).trans hy
  have hA : |c * y| ≤ c * Y := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hy hc.le
  obtain ⟨h1, h2⟩ := abs_le.mp h
  obtain ⟨h3, h4⟩ := abs_le.mp hA
  have h5 : |I| ≤ c * (Y + E) := by
    rw [mul_add]
    exact abs_le.mpr ⟨by linarith [h1, h3], by linarith [h2, h4]⟩
  exact h5.trans (mul_le_mul_of_nonneg_right hcc (add_nonneg hY hE))

/-- **A number close to a multiple of a centre that is bounded from below.** For real numbers
with `c₀ ≤ c ≤ c'` and `0 < c`: if `|I - c y| ≤ c E` and `0 ≤ Y ≤ y`, then `c₀ Y - c' E ≤ I`.
The number `I` is at least `c y - c E`, where `c y ≥ c Y ≥ c₀ Y` and `c E ≤ c' E`. -/
theorem mul_sub_mul_le_of_abs_sub_mul_le {I y Y E c₀ c c' : ℝ} (h0c : c₀ ≤ c) (hc : 0 < c)
    (hcc : c ≤ c') (h : |I - c * y| ≤ c * E) (hy : Y ≤ y) (hY : 0 ≤ Y) :
    c₀ * Y - c' * E ≤ I := by
  have hE : 0 ≤ E := (mul_nonneg_iff_of_pos_left hc).mp ((abs_nonneg _).trans h)
  have h1 := (abs_le.mp h).1
  have h2 : c * Y ≤ c * y := mul_le_mul_of_nonneg_left hy hc.le
  have h3 : c₀ * Y ≤ c * Y := mul_le_mul_of_nonneg_right h0c hY
  have h4 : c * E ≤ c' * E := mul_le_mul_of_nonneg_right hcc hE
  linarith [h1, h2, h3, h4]

/-- **The radius with the larger factor.** If `|I - c y| ≤ c E` with `0 < c ≤ c'`, then
`|I - c y| ≤ c' E`: the hypothesis gives `E ≥ 0`, so `c E ≤ c' E`. -/
theorem abs_sub_mul_le_mul_of_le {I y E c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c')
    (h : |I - c * y| ≤ c * E) : |I - c * y| ≤ c' * E :=
  h.trans (mul_le_mul_of_nonneg_right hcc
    ((mul_nonneg_iff_of_pos_left hc).mp ((abs_nonneg _).trans h)))

end PDE.Analysis
