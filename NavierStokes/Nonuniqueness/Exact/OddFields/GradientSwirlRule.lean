/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientSwirlQuotientGram
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRuleForms

/-!
# The sine rule on the swirl entries `(r, φ)` and `(θ, φ)` of the gradient

## Motivation

At a node in `β` the entries `(r, φ)` and `(θ, φ)` of the gradient of a stored odd field are
`-∑ x_l sin((2l+2)θ)` and `-∑ x_l R_l cos θ` with the regular quotient
`R_l = sin((2l+2)θ) / sin θ`, for the gradient bounds of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). What does the sine rule give on the sum of the
products of these two entries for two rows?

## The idea

`sin((2l+2)θ) = sin θ R_l`, so the sum of the two products is
`(sin² θ + cos² θ) (∑ x_l R_l)(∑ y_k R_k) = (∑ x_l R_l)(∑ y_k R_k)`. A product `R_l R_k` with
`l, k < L` is a combination of `cos(2jθ)`, `j ≤ 2L`, because `R_l` is a sum of cosines of odd
frequencies up to `2l + 1`. So the sine rule with `P ≥ 2L` intervals gives its integral
against `sin θ`, and a node sum is bilinear in the two combinations.

## Main results

* `sum_evenSineMode_mul_add_sum_quotient_mul_cos` (scope: all `L`, all coefficients, all `θ`):
  the sum of the products of the two entries is `(∑ x_l R_l)(∑ y_k R_k)`.
* `isEvenCosineSeries_evenSineQuotient_mul` (all `L`, all pairs of columns `l, k < L`):
  `R_l R_k` is an even cosine series of degree `2L`.
* `sum_quarterSinWeight_mul_evenSineQuotient_mul` (all `L`, all `P > 0` with `2L ≤ P`, all
  pairs of columns): the rule on `R_l R_k` is `evenSineQuotientGram l k`.
* `sum_quarterSinWeight_mul_sum_evenSineQuotient_mul_sum` (the same scope, all coefficients):
  the rule on `(∑ x_l R_l)(∑ y_k R_k)` is `∑_l ∑_k x_l y_k evenSineQuotientGram l k`.

## Relations

Uses `integral_evenSineQuotient_mul_evenSineQuotient_mul_sin`, `evenSineQuotientGram`
(`Exact/OddFields/GradientSwirlQuotientGram.lean`), `sum_mul_sum_mul_sum_eq_sum_sum`
(`Exact/OddFields/GradientRuleForms.lean`),
`PDE.Analysis.isEvenCosineSeries_sum_trigMode_mul_sum_trigMode`, `sin_mul_evenSineQuotient`
and `CAS.Analysis.IsEvenCosineSeries.integral_mul_sin_eq_rule`. The entry `(φ, θ)` is the
cosine form `sum_quarterSinWeight_mul_sum_evenCos_mul_sum` of `GradientRuleForms.lean`. The two
entries are `zero_two` and `one_two` of `GradientColumnForms`
(`Exact/OddFields/GradientColumnSums.lean`, `GradientColumnQuotients.lean`).

## What stays open

The three swirl entries are put into one statement in `GradientRowForm.lean` (`swirlPairing`,
`sum_quarterSinWeight_mul_swirlPairing`). The form `∑_{|l-k| < j ≤ l+k+2} 1/(2j-1)` of the Gram
number is `evenSineQuotientGram_eq_sum_Ioc` (`GradientMatrix.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis Finset

/-- **The sum of the products of the entries `(r, φ)` and `(θ, φ)` of two rows** is the product
of the two combinations of the regular quotients, for every `L`, all coefficients and every
`θ`: `(∑ x_l sin((2l+2)θ))(∑ y_k sin((2k+2)θ)) + (∑ x_l R_l cos θ)(∑ y_k R_k cos θ) =
(∑ x_l R_l)(∑ y_k R_k)`, because `sin((2l+2)θ) = sin θ R_l` and `sin² θ + cos² θ = 1`. -/
theorem sum_evenSineMode_mul_add_sum_quotient_mul_cos {L : ℕ} (x y : Fin L → ℝ) (θ : ℝ) :
    (∑ l : Fin L, x l * evenSineMode l θ) * (∑ k : Fin L, y k * evenSineMode k θ) +
        (∑ l : Fin L, x l * (evenSineQuotient l θ * Real.cos θ)) *
          (∑ k : Fin L, y k * (evenSineQuotient k θ * Real.cos θ)) =
      (∑ l : Fin L, x l * evenSineQuotient l θ) * ∑ k : Fin L, y k * evenSineQuotient k θ := by
  have hs : ∀ c : Fin L → ℝ, ∑ l : Fin L, c l * evenSineMode l θ =
      Real.sin θ * ∑ l : Fin L, c l * evenSineQuotient l θ := fun c ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun l _ ↦ by
      have h := sin_mul_evenSineQuotient l θ
      rw [evenSineMode]
      linear_combination (-(c l)) * h
  have hc : ∀ c : Fin L → ℝ, ∑ l : Fin L, c l * (evenSineQuotient l θ * Real.cos θ) =
      Real.cos θ * ∑ l : Fin L, c l * evenSineQuotient l θ := fun c ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [hs x, hs y, hc x, hc y]
  linear_combination ((∑ l : Fin L, x l * evenSineQuotient l θ) *
    ∑ k : Fin L, y k * evenSineQuotient k θ) * Real.sin_sq_add_cos_sq θ

/-- **A product of two regular quotients of the swirl sines is an even cosine series of degree
`2L`**, for every `L` and all columns `l, k < L`: `R_l` is `2 ∑_{i≤l} cos((2i+1)θ)`, a sum of
cosines of odd frequencies below `2L`. -/
theorem isEvenCosineSeries_evenSineQuotient_mul {L : ℕ} (l k : Fin L) :
    IsEvenCosineSeries (2 * L) (fun θ ↦ evenSineQuotient l θ * evenSineQuotient k θ) :=
  (isEvenCosineSeries_sum_trigMode_mul_sum_trigMode 0 (range (l.val + 1)) (range (k.val + 1))
    (D := 2 * L) (fun i ↦ 2 * i + 1) (fun i ↦ 2 * i + 1) (fun i _ i' _ ↦ by omega)
    (fun i hi ↦ by have h1 := mem_range.mp hi; have h2 := l.isLt; omega)
    (fun i hi ↦ by have h1 := mem_range.mp hi; have h2 := k.isLt; omega)
    (fun _ ↦ 2) (fun _ ↦ 2)).congr fun θ ↦ by
      simp only [evenSineQuotient, mul_sum, trigMode_zero, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]

/-- **The sine rule on a product of two regular quotients of the swirl sines.** For every `L`,
every `P > 0` with `2L ≤ P` and all columns `l, k < L`, the sum over the nodes `n π/(2P)` of the
sine weight times `R_l R_k` is `evenSineQuotientGram l k`: the product is an even cosine series
of degree `2L`, so the rule gives the integral
`integral_evenSineQuotient_mul_evenSineQuotient_mul_sin`. -/
theorem sum_quarterSinWeight_mul_evenSineQuotient_mul {L P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (l k : Fin L) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        (evenSineQuotient l (n * Real.pi / (2 * P)) *
          evenSineQuotient k (n * Real.pi / (2 * P))) =
      evenSineQuotientGram l k :=
  ((isEvenCosineSeries_evenSineQuotient_mul l k).integral_mul_sin_eq_rule hP hLP).symm.trans
    (integral_evenSineQuotient_mul_evenSineQuotient_mul_sin l k)

/-- **The sine rule on two combinations of the regular quotients of the swirl sines.** For
every `L`, every `P > 0` with `2L ≤ P` and all coefficients, the sum over the nodes of the sine
weight times `(∑ x_l R_l)(∑ y_k R_k)` is `∑_l ∑_k x_l y_k evenSineQuotientGram l k`. It is the
bilinear expansion with `sum_quarterSinWeight_mul_evenSineQuotient_mul` on each pair. -/
theorem sum_quarterSinWeight_mul_sum_evenSineQuotient_mul_sum {L P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (x y : Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        ((∑ l : Fin L, x l * evenSineQuotient l (n * Real.pi / (2 * P))) *
          ∑ k : Fin L, y k * evenSineQuotient k (n * Real.pi / (2 * P))) =
      ∑ l : Fin L, ∑ k : Fin L, x l * y k * evenSineQuotientGram l k := by
  have h := sum_mul_sum_mul_sum_eq_sum_sum (fun n : Fin (P + 1) ↦ quarterSinWeight P n)
    (fun (l : Fin L) (n : Fin (P + 1)) ↦ evenSineQuotient l (n * Real.pi / (2 * P)))
    (fun (k : Fin L) (n : Fin (P + 1)) ↦ evenSineQuotient k (n * Real.pi / (2 * P))) x y
  simp only [sum_quarterSinWeight_mul_evenSineQuotient_mul hP hLP] at h
  exact h

end NavierStokes.SpectralProfile.Eigenpair
