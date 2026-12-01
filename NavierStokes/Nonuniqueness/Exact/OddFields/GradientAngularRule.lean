/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientAngularForm

/-!
# The sine rule on the tangential form of the gradient of a stored odd field

## Motivation

A kernel program for the gradient form of the stored odd fields takes the sums over the nodes
`b π/(2P)` in `θ` in closed form, for the gradient bounds of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). At a node in `β` the entries `(θ, θ)` and
`(φ, φ)` are the sums `∑ (b_l T_l' + a_l S_l)` and `∑ (a_l S_l + b_l Q_l cos θ)` over the
columns. Does the sine rule give the integral of the sum of their products for two rows?

## The idea

Each of `S_l`, `T_l'` and `Q_l cos θ` is a combination of the cosines `cos((2j+1)θ)` with
`j < L`, and so is each of the two sums over the columns. A product of two such combinations
is a combination of `cos(2kθ)` with `k ≤ 2L`, because a product of two cosines of odd
frequencies is half a sum of two cosines of even frequencies. The sine rule with `P ≥ 2L`
intervals integrates such a series against `sin θ` over `[0, π/2]` without error, and the
integral is the tangential Gram form.

## Main results

* `tangentialForm` (definition, all `L`, all coefficients): the sum of the products of the
  two entries for two rows, in the form of the tables, without the weight `sin θ`.
* `tangentialForm_eq_split` (all `L`, all coefficients, all `θ`): the same with the four
  combinations as separate sums.
* `integral_tangentialForm_mul_sin` (all `L`, all coefficients): its integral over `[0, π/2]`
  against `sin θ` is
  `∑_l (2 a_l a'_l + μ_l (a_l b'_l + b_l a'_l) + (μ_l² - μ_l) b_l b'_l) / (4l+3)`.
* `isEvenCosineSeries_tangentialForm` (all `L`, all coefficients): it is a combination of
  `cos(2kθ)`, `k ≤ 2L`.
* `sum_quarterSinWeight_mul_tangentialForm` (all `L`, all `P > 0` with `2L ≤ P`, all
  coefficients): the sine rule on it gives the same number.

## Relations

Uses `integral_tangential_form_mul_sin` (`Exact/OddFields/GradientAngularForm.lean`),
`deriv_polarAngularBasis`, `cos_mul_polarOverSin_eq_sum`
(`Exact/OddFields/GradientAngularGram.lean`),
`PDE.Analysis.isEvenCosineSeries_sum_trigMode_mul_sum_trigMode`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/ModeProducts.lean`) and
`CAS.Analysis.IsEvenCosineSeries.integral_mul_sin_eq_rule`. The two brackets of
`tangentialForm` are the sums `one_one` and `two_two` of `GradientColumnForms`
(`Exact/OddFields/GradientColumnSums.lean`) with `a_l = m_0 Q_0`, `b_l = m_1 Q_1`. The mass
twin is `sum_quarterSinWeight_mul_columnAngular_mul` (`Exact/OddFields/AngularGram.lean`).

## What stays open

The rule needs `2L ≤ P`; the node theorem of `OddGradientSplit.lean` has `2L + 1 ≤ P`, which
is stronger. The swirl entries are not in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis Finset

/-! ### Combinations of the cosines of odd frequencies -/

/-- A function is a combination of the cosines `cos((2j+1)θ)` with `j < L`. -/
private def IsOddCosineSum (L : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : Fin L → ℝ, ∀ θ, f θ = ∑ j : Fin L, c j * Real.cos ((2 * (j : ℝ) + 1) * θ)

/-- The scalar basis is a combination of the odd cosines, by definition. -/
private theorem isOddCosineSum_scalar (L : ℕ) (l : Fin L) :
    IsOddCosineSum L (scalarAngularBasis L l) :=
  ⟨fun j ↦ (angularConversion L l j : ℝ), fun _ ↦ rfl⟩

/-- The derivative of the polar basis is a combination of the odd cosines. -/
private theorem isOddCosineSum_deriv_polar (L : ℕ) (l : Fin L) :
    IsOddCosineSum L (deriv (polarAngularBasis L l)) :=
  ⟨fun j ↦ (2 * (j : ℝ) + 1) ^ 2 * (angularConversion L l j : ℝ),
    fun θ ↦ deriv_polarAngularBasis L l θ⟩

/-- The regular quotient of the polar basis times `cos θ` is a combination of the odd
cosines. -/
private theorem isOddCosineSum_polarOverSin_mul_cos (L : ℕ) (l : Fin L) :
    IsOddCosineSum L (fun θ ↦ polarOverSin L l θ * Real.cos θ) :=
  ⟨fun j ↦ (angularEigenvalue l - (2 * (j : ℝ) + 1) ^ 2) * (angularConversion L l j : ℝ),
    fun θ ↦ (mul_comm (polarOverSin L l θ) (Real.cos θ)).trans
      (cos_mul_polarOverSin_eq_sum L l θ)⟩

/-- A function that agrees with a combination of the odd cosines is one. -/
private theorem isOddCosineSum_congr {L : ℕ} {f g : ℝ → ℝ} (hf : IsOddCosineSum L f)
    (h : ∀ θ, f θ = g θ) : IsOddCosineSum L g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun θ ↦ by rw [← h, hc]⟩

/-- The sum of two combinations of the odd cosines is one. -/
private theorem isOddCosineSum_add {L : ℕ} {f g : ℝ → ℝ} (hf : IsOddCosineSum L f)
    (hg : IsOddCosineSum L g) : IsOddCosineSum L (fun θ ↦ f θ + g θ) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun j ↦ c j + d j, fun θ ↦ ?_⟩
  dsimp only
  rw [hc, hd, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- A finite combination of combinations of the odd cosines is one. -/
private theorem isOddCosineSum_sum {L : ℕ} {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, IsOddCosineSum L (f i)) (x : ι → ℝ) :
    IsOddCosineSum L (fun θ ↦ ∑ i, x i * f i θ) := by
  have h' : ∀ i, ∃ c : Fin L → ℝ, ∀ θ, f i θ =
      ∑ j : Fin L, c j * Real.cos ((2 * (j : ℝ) + 1) * θ) := h
  choose c hc using h'
  refine ⟨fun j ↦ ∑ i, x i * c i j, fun θ ↦ ?_⟩
  simp only [hc, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

/-- A product of two combinations of the odd cosines `cos((2j+1)θ)`, `j < L`, is a combination
of `cos(2kθ)` with `k ≤ 2L`. -/
private theorem isEvenCosineSeries_mul_of_oddCosineSum {L : ℕ} {f g : ℝ → ℝ}
    (hf : IsOddCosineSum L f) (hg : IsOddCosineSum L g) :
    IsEvenCosineSeries (2 * L) (fun θ ↦ f θ * g θ) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact (isEvenCosineSeries_sum_trigMode_mul_sum_trigMode 0 (univ : Finset (Fin L))
    (univ : Finset (Fin L)) (D := 2 * L) (fun j ↦ 2 * j.val + 1) (fun j ↦ 2 * j.val + 1)
    (fun j _ j' _ ↦ by omega) (fun j _ ↦ by have hj := j.isLt; omega)
    (fun j _ ↦ by have hj := j.isLt; omega) c d).congr fun θ ↦ by
      simp only [hc, hd, trigMode_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]

/-! ### The tangential form -/

/-- The sum of the products of the entries `(θ, θ)` and `(φ, φ)` of two rows at the angle `θ`,
without the weight `sin θ`: `(∑ (b_l T_l' + a_l S_l)) (∑ (b'_k T_k' + a'_k S_k)) +
(∑ (a_l S_l + b_l Q_l cos θ)) (∑ (a'_k S_k + b'_k Q_k cos θ))`, with `Q = polarOverSin`. -/
def tangentialForm (L : ℕ) (a b a' b' : Fin L → ℝ) (θ : ℝ) : ℝ :=
  (∑ l : Fin L, (b l * deriv (polarAngularBasis L l) θ + a l * scalarAngularBasis L l θ)) *
      (∑ k : Fin L,
        (b' k * deriv (polarAngularBasis L k) θ + a' k * scalarAngularBasis L k θ)) +
    (∑ l : Fin L, (a l * scalarAngularBasis L l θ + b l * (polarOverSin L l θ * Real.cos θ))) *
      (∑ k : Fin L,
        (a' k * scalarAngularBasis L k θ + b' k * (polarOverSin L k θ * Real.cos θ)))

/-- **The tangential form with the four combinations as separate sums**, for every `L`, all
coefficients and every `θ`: each bracket of `tangentialForm` is a sum of two sums
(`Finset.sum_add_distrib`), and `cos θ` leaves the sum of the quotients. -/
theorem tangentialForm_eq_split {L : ℕ} (a b a' b' : Fin L → ℝ) (θ : ℝ) :
    tangentialForm L a b a' b' θ =
      ((∑ l : Fin L, b l * deriv (polarAngularBasis L l) θ) +
            ∑ l : Fin L, a l * scalarAngularBasis L l θ) *
          ((∑ k : Fin L, b' k * deriv (polarAngularBasis L k) θ) +
            ∑ k : Fin L, a' k * scalarAngularBasis L k θ) +
        ((∑ l : Fin L, a l * scalarAngularBasis L l θ) +
            Real.cos θ * ∑ l : Fin L, b l * polarOverSin L l θ) *
          ((∑ k : Fin L, a' k * scalarAngularBasis L k θ) +
            Real.cos θ * ∑ k : Fin L, b' k * polarOverSin L k θ) := by
  have h1 : ∀ c d : Fin L → ℝ, ∑ l : Fin L, (d l * deriv (polarAngularBasis L l) θ +
      c l * scalarAngularBasis L l θ) =
      (∑ l : Fin L, d l * deriv (polarAngularBasis L l) θ) +
        ∑ l : Fin L, c l * scalarAngularBasis L l θ := fun c d ↦ sum_add_distrib
  have h2 : ∀ c d : Fin L → ℝ, ∑ l : Fin L, (c l * scalarAngularBasis L l θ +
      d l * (polarOverSin L l θ * Real.cos θ)) =
      (∑ l : Fin L, c l * scalarAngularBasis L l θ) +
        Real.cos θ * ∑ l : Fin L, d l * polarOverSin L l θ := fun c d ↦ by
    rw [sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun l _ ↦ by ring
  rw [tangentialForm, h1 a b, h1 a' b', h2 a b, h2 a' b']

/-- **The integral of the tangential form**, for every `L` and all coefficients:
`∫₀^{π/2} tangentialForm L a b a' b' θ · sin θ dθ` is
`∑_l (2 a_l a'_l + μ_l (a_l b'_l + b_l a'_l) + (μ_l² - μ_l) b_l b'_l) / (4l+3)`. It is
`integral_tangential_form_mul_sin` through `tangentialForm_eq_split`. -/
theorem integral_tangentialForm_mul_sin {L : ℕ} (a b a' b' : Fin L → ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), tangentialForm L a b a' b' θ * Real.sin θ =
      ∑ l : Fin L, (2 * (a l * a' l) + angularEigenvalue l * (a l * b' l + b l * a' l) +
        (angularEigenvalue l ^ 2 - angularEigenvalue l) * (b l * b' l)) / (4 * (l : ℝ) + 3) := by
  have h : ∫ θ in (0 : ℝ)..(Real.pi / 2), tangentialForm L a b a' b' θ * Real.sin θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (((∑ l : Fin L, b l * deriv (polarAngularBasis L l) θ) +
              ∑ l : Fin L, a l * scalarAngularBasis L l θ) *
            ((∑ k : Fin L, b' k * deriv (polarAngularBasis L k) θ) +
              ∑ k : Fin L, a' k * scalarAngularBasis L k θ) +
          ((∑ l : Fin L, a l * scalarAngularBasis L l θ) +
              Real.cos θ * ∑ l : Fin L, b l * polarOverSin L l θ) *
            ((∑ k : Fin L, a' k * scalarAngularBasis L k θ) +
              Real.cos θ * ∑ k : Fin L, b' k * polarOverSin L k θ)) * Real.sin θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp only [tangentialForm_eq_split]
  exact h.trans (integral_tangential_form_mul_sin a b a' b')

/-- **The tangential form is an even cosine series of degree `2L`**, for every `L` and all
coefficients: each of its four brackets is a combination of the cosines `cos((2j+1)θ)`,
`j < L`, and a product of two such combinations is a combination of `cos(2kθ)`, `k ≤ 2L`. -/
theorem isEvenCosineSeries_tangentialForm {L : ℕ} (a b a' b' : Fin L → ℝ) :
    IsEvenCosineSeries (2 * L) (tangentialForm L a b a' b') := by
  have hA : ∀ c d : Fin L → ℝ, IsOddCosineSum L (fun θ ↦ ∑ l : Fin L,
      (d l * deriv (polarAngularBasis L l) θ + c l * scalarAngularBasis L l θ)) := fun c d ↦
    isOddCosineSum_congr (isOddCosineSum_add
      (isOddCosineSum_sum (isOddCosineSum_deriv_polar L) d)
      (isOddCosineSum_sum (isOddCosineSum_scalar L) c)) fun _ ↦ sum_add_distrib.symm
  have hB : ∀ c d : Fin L → ℝ, IsOddCosineSum L (fun θ ↦ ∑ l : Fin L,
      (c l * scalarAngularBasis L l θ + d l * (polarOverSin L l θ * Real.cos θ))) := fun c d ↦
    isOddCosineSum_congr (isOddCosineSum_add
      (isOddCosineSum_sum (isOddCosineSum_scalar L) c)
      (isOddCosineSum_sum (isOddCosineSum_polarOverSin_mul_cos L) d)) fun _ ↦
        sum_add_distrib.symm
  have h := (isEvenCosineSeries_mul_of_oddCosineSum (hA a b) (hA a' b')).add
    (isEvenCosineSeries_mul_of_oddCosineSum (hB a b) (hB a' b'))
  exact h

/-- **The sine rule on the tangential form.** For every `L`, every `P > 0` with `2L ≤ P` and
all coefficients, the sum over the nodes `n π/(2P)` of `[0, π/2]` of the sine weight times
`tangentialForm L a b a' b'` is
`∑_l (2 a_l a'_l + μ_l (a_l b'_l + b_l a'_l) + (μ_l² - μ_l) b_l b'_l) / (4l+3)`: the form is an
even cosine series of degree `2L`, so the rule gives its integral against `sin θ`
(`integral_tangentialForm_mul_sin`). -/
theorem sum_quarterSinWeight_mul_tangentialForm {L P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P)
    (a b a' b' : Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        tangentialForm L a b a' b' (n * Real.pi / (2 * P)) =
      ∑ l : Fin L, (2 * (a l * a' l) + angularEigenvalue l * (a l * b' l + b l * a' l) +
        (angularEigenvalue l ^ 2 - angularEigenvalue l) * (b l * b' l)) / (4 * (l : ℝ) + 3) :=
  ((isEvenCosineSeries_tangentialForm a b a' b').integral_mul_sin_eq_rule hP hLP).symm.trans
    (integral_tangentialForm_mul_sin a b a' b')

end NavierStokes.SpectralProfile.Eigenpair
