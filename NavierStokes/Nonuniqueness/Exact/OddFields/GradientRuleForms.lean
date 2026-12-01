/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.AngularGram
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientSwirlGram

/-!
# The sine rule on two combinations of the angular parts of a stored odd field

## Motivation

At a node in `β` every table of a stored odd field, and of its gradient, is a combination over
the columns of fixed angular functions, for the bounds of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). The sine rule is known on a product of two
angular functions. What does it give on a product of two combinations?

## The idea

A node sum is a finite sum, so it is bilinear: the rule on `(∑ x_l F_l)(∑ y_k G_k)` is
`∑_l ∑_k x_l y_k` times the rule on `F_l G_k`. No analysis is needed. For the scalar and the
polar basis the rule on a pair is zero off the diagonal, so the double sum is a single sum.

## Main results

* `sum_mul_sum_mul_sum_eq_sum_sum` (scope: all finite index types, all weights, functions and
  coefficients): the bilinear expansion of a weighted node sum of a product of two
  combinations.
* `sum_quarterSinWeight_mul_sum_columnAngular_mul_sum` (all `L`, all `P > 0` with `2L ≤ P`, all
  three components, all coefficients): the rule on two combinations of the angular parts of
  one component is `∑_l ∑_k x_l y_k angularGram c l k`.
* `sum_quarterSinWeight_mul_sum_scalar_mul_sum_scalar`,
  `sum_quarterSinWeight_mul_sum_polar_mul_sum_polar` (the same scope): for the scalar and the
  polar basis the value is `∑_l x_l y_l / (4l+3)` and `∑_l x_l y_l μ_l / (4l+3)`.
* `sum_quarterSinWeight_mul_sum_evenSineMode_mul_sum` (the same scope): the swirl sines, with
  `angularGram 2`.
* `sum_quarterSinWeight_mul_sum_evenCos_mul_sum` (the same scope): the cosines
  `cos((2l+2)θ)` of the `θ`-derivative of the swirl, with `(m_|l-k| + m_(l+k+2))/2`.

## Relations

Uses `sum_quarterSinWeight_mul_columnAngular_mul`, `angularGram`
(`Exact/OddFields/AngularGram.lean`, `StageValues.lean`) and
`sum_quarterSinWeight_mul_evenCos_mul_evenCos` (`Exact/OddFields/GradientSwirlGram.lean`). The
first statement is general and belongs with the finite sums of PDEAtlas; it is the node twin of
`PDE.Analysis.integral_sum_mul_sum_mul_eq_sum_sum`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/QuadrantPairings.lean`). The entries `(r, r)`,
`(θ, r)`, `(r, θ)`, `(φ, r)` of `GradientColumnForms` (`Exact/OddFields/GradientColumnSums.lean`)
are combinations of the scalar basis, the polar basis and the swirl sines.

## What stays open

The rule on two combinations of the regular quotients `evenSineQuotient l` is not here: it is
`sum_quarterSinWeight_mul_sum_evenSineQuotient_mul_sum` (`GradientSwirlRule.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis Finset

/-! ### A weighted node sum is bilinear -/

/-- **The weighted sum of a product of two combinations is the double sum of the weighted sums
of the products of their members**: for finite index types, weights `w`, functions `F i`,
`G j` on the nodes and coefficients `x`, `y`,
`∑_n w_n (∑_i x_i F_i(n)) (∑_j y_j G_j(n)) = ∑_i ∑_j x_i y_j ∑_n w_n F_i(n) G_j(n)`. The product
is expanded and the three sums are exchanged. -/
theorem sum_mul_sum_mul_sum_eq_sum_sum {ν ι κ : Type*} [Fintype ν] [Fintype ι] [Fintype κ]
    (w : ν → ℝ) (F : ι → ν → ℝ) (G : κ → ν → ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    ∑ n, w n * ((∑ i, x i * F i n) * ∑ j, y j * G j n) =
      ∑ i, ∑ j, x i * y j * ∑ n, w n * (F i n * G j n) := by
  have hL : ∀ n, w n * ((∑ i, x i * F i n) * ∑ j, y j * G j n) =
      ∑ i, ∑ j, x i * y j * (w n * (F i n * G j n)) := fun n ↦ by
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hR : ∀ i j, x i * y j * ∑ n, w n * (F i n * G j n) =
      ∑ n, x i * y j * (w n * (F i n * G j n)) := fun i j ↦ by rw [mul_sum]
  simp only [hL, hR]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]

/-- A double sum against a diagonal matrix is a single sum. -/
private theorem sum_sum_mul_mul_ite_val' {L : ℕ} (x y N : Fin L → ℝ) :
    ∑ l : Fin L, ∑ k : Fin L, x l * y k * (if (l : ℕ) = k then N l else 0) =
      ∑ l : Fin L, x l * y l * N l := by
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_eq_single l]
  · rw [ite_eq_left (rfl : (l : ℕ) = l)]
  · intro k _ hkl
    rw [ite_eq_right (fun h : (l : ℕ) = k ↦ hkl (Fin.ext h.symm)), mul_zero]
  · intro h
    exact absurd (mem_univ l) h

/-! ### The rule on two combinations of the angular parts -/

/-- **The sine rule on two combinations of the angular parts of one component.** For every
`L`, every `P > 0` with `2L ≤ P`, each of the three components and all coefficients, the sum
over the nodes `n π/(2P)` of the sine weight times `(∑ x_l A_l)(∑ y_k A_k)`, with
`A = columnAngular L c`, is `∑_l ∑_k x_l y_k angularGram c l k`. It is the bilinear expansion
with `sum_quarterSinWeight_mul_columnAngular_mul` on each pair. -/
theorem sum_quarterSinWeight_mul_sum_columnAngular_mul_sum {L P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (c : Fin 3) (x y : Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        ((∑ l : Fin L, x l * columnAngular L c l (n * Real.pi / (2 * P))) *
          ∑ k : Fin L, y k * columnAngular L c k (n * Real.pi / (2 * P))) =
      ∑ l : Fin L, ∑ k : Fin L, x l * y k * angularGram c l k := by
  have h := sum_mul_sum_mul_sum_eq_sum_sum (fun n : Fin (P + 1) ↦ quarterSinWeight P n)
    (fun (l : Fin L) (n : Fin (P + 1)) ↦ columnAngular L c l (n * Real.pi / (2 * P)))
    (fun (k : Fin L) (n : Fin (P + 1)) ↦ columnAngular L c k (n * Real.pi / (2 * P))) x y
  simp only [sum_quarterSinWeight_mul_columnAngular_mul hP hLP] at h
  exact h

/-- **The sine rule on two combinations of the scalar basis**: for every `L`, every `P > 0`
with `2L ≤ P` and all coefficients, the value is `∑_l x_l y_l / (4l+3)`. The Gram numbers
`angularGram 0` vanish off the diagonal. -/
theorem sum_quarterSinWeight_mul_sum_scalar_mul_sum_scalar {L P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (x y : Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        ((∑ l : Fin L, x l * scalarAngularBasis L l (n * Real.pi / (2 * P))) *
          ∑ k : Fin L, y k * scalarAngularBasis L k (n * Real.pi / (2 * P))) =
      ∑ l : Fin L, x l * y l * (1 / (4 * (l : ℝ) + 3)) := by
  have h := sum_quarterSinWeight_mul_sum_columnAngular_mul_sum hP hLP 0 x y
  exact h.trans (sum_sum_mul_mul_ite_val' x y fun l ↦ 1 / (4 * (l : ℝ) + 3))

/-- **The sine rule on two combinations of the polar basis**: for every `L`, every `P > 0`
with `2L ≤ P` and all coefficients, the value is `∑_l x_l y_l μ_l / (4l+3)` with
`μ_l = (2l+1)(2l+2)`. The Gram numbers `angularGram 1` vanish off the diagonal. -/
theorem sum_quarterSinWeight_mul_sum_polar_mul_sum_polar {L P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (x y : Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        ((∑ l : Fin L, x l * polarAngularBasis L l (n * Real.pi / (2 * P))) *
          ∑ k : Fin L, y k * polarAngularBasis L k (n * Real.pi / (2 * P))) =
      ∑ l : Fin L, x l * y l * (angularEigenvalue l / (4 * (l : ℝ) + 3)) := by
  have h := sum_quarterSinWeight_mul_sum_columnAngular_mul_sum hP hLP 1 x y
  exact h.trans (sum_sum_mul_mul_ite_val' x y fun l ↦ angularEigenvalue l / (4 * (l : ℝ) + 3))

/-- **The sine rule on two combinations of the swirl sines**: for every `L`, every `P > 0`
with `2L ≤ P` and all coefficients, the value is `∑_l ∑_k x_l y_k angularGram 2 l k`, with the
moments `(m_|l-k| - m_(l+k+2))/2`. It is the case of the swirl of
`sum_quarterSinWeight_mul_sum_columnAngular_mul_sum`. -/
theorem sum_quarterSinWeight_mul_sum_evenSineMode_mul_sum {L P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (x y : Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        ((∑ l : Fin L, x l * evenSineMode l (n * Real.pi / (2 * P))) *
          ∑ k : Fin L, y k * evenSineMode k (n * Real.pi / (2 * P))) =
      ∑ l : Fin L, ∑ k : Fin L, x l * y k * angularGram 2 l k :=
  sum_quarterSinWeight_mul_sum_columnAngular_mul_sum hP hLP 2 x y

/-- **The sine rule on two combinations of the cosines of the `θ`-derivative of the swirl**:
for every `L`, every `P > 0` with `2L ≤ P` and all coefficients, the sum over the nodes of the
sine weight times `(∑ x_l cos((2l+2)θ))(∑ y_k cos((2k+2)θ))` is
`∑_l ∑_k x_l y_k (m_|l-k| + m_(l+k+2))/2`. It is the bilinear expansion with
`sum_quarterSinWeight_mul_evenCos_mul_evenCos` on each pair, where `l + k + 2 ≤ 2L ≤ P`. -/
theorem sum_quarterSinWeight_mul_sum_evenCos_mul_sum {L P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (x y : Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        ((∑ l : Fin L, x l * Real.cos ((2 * (l : ℝ) + 2) * (n * Real.pi / (2 * P)))) *
          ∑ k : Fin L, y k * Real.cos ((2 * (k : ℝ) + 2) * (n * Real.pi / (2 * P)))) =
      ∑ l : Fin L, ∑ k : Fin L, x l * y k *
        ((quarterSinMoment (max (l : ℕ) k - min (l : ℕ) k) +
          quarterSinMoment ((l : ℕ) + k + 2)) / 2) := by
  have h := sum_mul_sum_mul_sum_eq_sum_sum (fun n : Fin (P + 1) ↦ quarterSinWeight P n)
    (fun (l : Fin L) (n : Fin (P + 1)) ↦
      Real.cos ((2 * (l : ℝ) + 2) * (n * Real.pi / (2 * P))))
    (fun (k : Fin L) (n : Fin (P + 1)) ↦
      Real.cos ((2 * (k : ℝ) + 2) * (n * Real.pi / (2 * P)))) x y
  have hpair : ∀ l k : Fin L, ∑ n : Fin (P + 1), quarterSinWeight P n *
      (Real.cos ((2 * (l : ℝ) + 2) * (n * Real.pi / (2 * P))) *
        Real.cos ((2 * (k : ℝ) + 2) * (n * Real.pi / (2 * P)))) =
      (quarterSinMoment (max (l : ℕ) k - min (l : ℕ) k) +
        quarterSinMoment ((l : ℕ) + k + 2)) / 2 := fun l k ↦
    sum_quarterSinWeight_mul_evenCos_mul_evenCos hP
      (by have h1 := l.isLt; have h2 := k.isLt; omega)
  simp only [hpair] at h
  exact h

end NavierStokes.SpectralProfile.Eigenpair
