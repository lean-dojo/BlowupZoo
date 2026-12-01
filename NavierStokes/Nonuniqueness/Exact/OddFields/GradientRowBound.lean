/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowForm
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSums

/-!
# Young's inequality for the row form of the gradient with five rows

## Motivation

A kernel program for the gradient bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) works with rounded rows. At a node in `β` the quadratic form of a family
of stored odd fields is a form of five combined rows: three in the meridional part and two in
the swirl (`Exact/OddFields/GradientRowForm.lean`). How does the form at the exact rows compare
with the form at rounded rows?

## The idea

The form of five rows is a sum of squares with nonnegative weights. The meridional part is
`∑_l (2 x₀² + μ_l x₁² + (μ_l - 2) x₂²)/(4l+3)` with `μ_l = (2l+1)(2l+2) ≥ 2`. The swirl part is,
by the sine rule, the sum over the nodes in `θ` of the positive sine weights times three squares
of combinations of the rows (`sum_quarterSinWeight_mul_swirlPairing`). For a square,
`u² ≤ (1+η) ũ² + (1+1/η)(u - ũ)²` for every `η > 0`, and each of the squared numbers is
additive in the rows. So the form at `x` is at most `(1+η)` times the form at `x̃` plus
`(1+1/η)` times the form at `x - x̃`. The form at a row with small entries is small: each term
is at most `ε²` times the absolute value of its coefficient.

## Main results

* `two_le_angularEigenvalue` (scope: all columns): `μ_l ≥ 2`.
* `diagRowForm`, `rowFormFive` (definitions, all `L`, all rows): the meridional part with three
  rows and the form with five rows `r 0`, `r 1`, `q 0`, `r 2`, `q 2`.
* `diagRowForm_le_young`, `swirlPairing_le_young`, `swirlRowForm_le_young`,
  `rowFormFive_le_young` (all `L`, all rows, all `η > 0`): Young's inequality for the parts and
  for the form.
* `rowFormFiveConstant` (definition), `rowFormFive_le_of_abs_le` (all `L`, all rows with entries
  at most `ε` in absolute value): `rowFormFive e f ≤ rowFormFiveConstant L · ε²`.

## Relations

Uses `swirlPairing`, `swirlRowForm`, `swirlGradientGram`,
`sum_quarterSinWeight_mul_swirlPairing` (`Exact/OddFields/GradientRowForm.lean`),
`PDE.sq_le_young`, Young's inequality for a square
(`Upstream/PDEAtlas/Analysis/Scalar/WeightedSums.lean`), and
`CAS.Analysis.quarterSinWeight_pos` (SymLean). The
form `rowFormFive` at the combined rows of a family is the right side of
`sum_sum_mul_mul_gradientRowForm` (`Exact/OddFields/GradientRowFamily.lean`). The mass twin of
this step is inside `FiniteRank.sum_nodes_sq_le_nodeGramOf` (`Exact/Trial/NodeGram.lean`).
`GradientRowMatrix.lean`, `GradientRowAssembly.lean`
and `GradientRowFinal.lean` use the theorems of this module.

## What stays open

`rowFormFiveConstant L` is a finite sum of absolute values of Gram numbers. It is not negative
(`rowFormFiveConstant_nonneg`, `GradientRowFinal.lean`) and at most `L² (4L² + 2L + 3)`
(`rowFormFiveConstant_le`, `GradientRowConstant.lean`); its value is not computed. The rounded
rows of the program and the integer matrices are not in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis Finset

variable {L : ℕ}

/-! ### The form of five rows -/

/-- The angular eigenvalue `μ_l = (2l+1)(2l+2)` is at least `2`, for every column. -/
theorem two_le_angularEigenvalue (l : Fin L) : 2 ≤ angularEigenvalue l := by
  have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  rw [angularEigenvalue]
  nlinarith [mul_nonneg hl hl]

/-- The meridional part of the row form with three rows `r 0`, `r 1`, `q 0`: with
`μ_l = (2l+1)(2l+2)`, `∑_l (2 r_0² + μ_l r_1² + (μ_l - 2) q_0²) / (4l+3)`. -/
def diagRowForm (r q : Fin 3 → Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, (2 * r 0 l ^ 2 + angularEigenvalue l * r 1 l ^ 2 +
    (angularEigenvalue l - 2) * q 0 l ^ 2) / (4 * (l : ℝ) + 3)

/-- The row form with the five rows `r 0`, `r 1`, `q 0` (meridional) and `r 2`, `q 2` (swirl):
`diagRowForm` plus the swirl row form of the rows with themselves. The row `q 1` does not
enter. -/
def rowFormFive (r q : Fin 3 → Fin L → ℝ) : ℝ :=
  diagRowForm r q + swirlRowForm r q r q

/-! ### Young's inequality -/

/-- **Young's inequality for the meridional part**: for all rows and every `η > 0`,
`diagRowForm r q ≤ (1+η) diagRowForm r' q' + (1+1/η) diagRowForm (r - r') (q - q')`. Column by
column, with the nonnegative weights `2`, `μ_l`, `μ_l - 2` over `4l+3`. -/
theorem diagRowForm_le_young (r q r' q' : Fin 3 → Fin L → ℝ) {η : ℝ} (hη : 0 < η) :
    diagRowForm r q ≤
      (1 + η) * diagRowForm r' q' + (1 + 1 / η) * diagRowForm (r - r') (q - q') := by
  rw [diagRowForm, diagRowForm, diagRowForm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ ↦ ?_
  have hμ := two_le_angularEigenvalue l
  have hd : (0 : ℝ) ≤ (4 * (l : ℝ) + 3)⁻¹ := inv_nonneg.mpr (by positivity)
  have e0 := mul_le_mul_of_nonneg_left (PDE.sq_le_young (r 0 l) (r' 0 l) hη)
    (by norm_num : (0 : ℝ) ≤ 2)
  have e1 := mul_le_mul_of_nonneg_left (PDE.sq_le_young (r 1 l) (r' 1 l) hη)
    (by linarith : (0 : ℝ) ≤ angularEigenvalue l)
  have e2 := mul_le_mul_of_nonneg_left (PDE.sq_le_young (q 0 l) (q' 0 l) hη)
    (by linarith : (0 : ℝ) ≤ angularEigenvalue l - 2)
  have hN : 2 * r 0 l ^ 2 + angularEigenvalue l * r 1 l ^ 2 +
        (angularEigenvalue l - 2) * q 0 l ^ 2 ≤
      (1 + η) * (2 * r' 0 l ^ 2 + angularEigenvalue l * r' 1 l ^ 2 +
          (angularEigenvalue l - 2) * q' 0 l ^ 2) +
        (1 + 1 / η) * (2 * (r 0 l - r' 0 l) ^ 2 + angularEigenvalue l * (r 1 l - r' 1 l) ^ 2 +
          (angularEigenvalue l - 2) * (q 0 l - q' 0 l) ^ 2) := by
    linarith
  have key := mul_le_mul_of_nonneg_right hN hd
  simp only [Pi.sub_apply]
  exact le_of_eq_of_le (by ring) (key.trans_eq (by ring))

/-- **Young's inequality for the swirl pairing of a row with itself at an angle**: for all
rows, every `η > 0` and every `θ`,
`swirlPairing L r q r q θ ≤ (1+η) swirlPairing L r' q' r' q' θ +
(1+1/η) swirlPairing L (r - r') (q - q') (r - r') (q - q') θ`. The pairing of a row with itself
is a sum of three squares of combinations of the row, and the combinations are additive. -/
theorem swirlPairing_le_young (r q r' q' : Fin 3 → Fin L → ℝ) {η : ℝ} (hη : 0 < η) (θ : ℝ) :
    swirlPairing L r q r q θ ≤ (1 + η) * swirlPairing L r' q' r' q' θ +
      (1 + 1 / η) * swirlPairing L (r - r') (q - q') (r - r') (q - q') θ := by
  have hA : ∑ l : Fin L, (r - r') 2 l * evenSineMode l θ =
      ∑ l : Fin L, r 2 l * evenSineMode l θ - ∑ l : Fin L, r' 2 l * evenSineMode l θ := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by simp only [Pi.sub_apply]; ring
  have hB : ∑ l : Fin L, (2 * (l : ℝ) + 2) * (q - q') 2 l * Real.cos ((2 * (l : ℝ) + 2) * θ) =
      ∑ l : Fin L, (2 * (l : ℝ) + 2) * q 2 l * Real.cos ((2 * (l : ℝ) + 2) * θ) -
        ∑ l : Fin L, (2 * (l : ℝ) + 2) * q' 2 l * Real.cos ((2 * (l : ℝ) + 2) * θ) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by simp only [Pi.sub_apply]; ring
  have hC : ∑ l : Fin L, (q - q') 2 l * evenSineQuotient l θ =
      ∑ l : Fin L, q 2 l * evenSineQuotient l θ - ∑ l : Fin L, q' 2 l * evenSineQuotient l θ := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by simp only [Pi.sub_apply]; ring
  have h1 := PDE.sq_le_young (∑ l : Fin L, r 2 l * evenSineMode l θ)
    (∑ l : Fin L, r' 2 l * evenSineMode l θ) hη
  have h2 := PDE.sq_le_young
    (∑ l : Fin L, (2 * (l : ℝ) + 2) * q 2 l * Real.cos ((2 * (l : ℝ) + 2) * θ))
    (∑ l : Fin L, (2 * (l : ℝ) + 2) * q' 2 l * Real.cos ((2 * (l : ℝ) + 2) * θ)) hη
  have h3 := PDE.sq_le_young (∑ l : Fin L, q 2 l * evenSineQuotient l θ)
    (∑ l : Fin L, q' 2 l * evenSineQuotient l θ) hη
  rw [swirlPairing, swirlPairing, swirlPairing, hA, hB, hC]
  nlinarith [h1, h2, h3]

/-- **Young's inequality for the swirl row form of a row with itself**: for all rows and every
`η > 0`, `swirlRowForm r q r q ≤ (1+η) swirlRowForm r' q' r' q' +
(1+1/η) swirlRowForm (r - r') (q - q') (r - r') (q - q')`. The form is the sine rule with
`2L + 1` intervals on the swirl pairing, with positive weights, and the pairing has the
inequality at every node. -/
theorem swirlRowForm_le_young (r q r' q' : Fin 3 → Fin L → ℝ) {η : ℝ} (hη : 0 < η) :
    swirlRowForm r q r q ≤ (1 + η) * swirlRowForm r' q' r' q' +
      (1 + 1 / η) * swirlRowForm (r - r') (q - q') (r - r') (q - q') := by
  have hP : 0 < 2 * L + 1 := by omega
  have hLP : 2 * L ≤ 2 * L + 1 := by omega
  rw [← sum_quarterSinWeight_mul_swirlPairing hP hLP r q r q,
    ← sum_quarterSinWeight_mul_swirlPairing hP hLP r' q' r' q',
    ← sum_quarterSinWeight_mul_swirlPairing hP hLP (r - r') (q - q') (r - r') (q - q'),
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  exact (mul_le_mul_of_nonneg_left (swirlPairing_le_young r q r' q' hη _)
    (quarterSinWeight_pos hP n).le).trans_eq (by ring)

/-- **Young's inequality for the row form with five rows**: for all rows `x = (r, q)`,
`x̃ = (r', q')` and every `η > 0`,
`rowFormFive x ≤ (1+η) rowFormFive x̃ + (1+1/η) rowFormFive (x - x̃)`. The sum of the
inequalities of the meridional part and of the swirl part. -/
theorem rowFormFive_le_young (r q r' q' : Fin 3 → Fin L → ℝ) {η : ℝ} (hη : 0 < η) :
    rowFormFive r q ≤
      (1 + η) * rowFormFive r' q' + (1 + 1 / η) * rowFormFive (r - r') (q - q') := by
  have h := add_le_add (diagRowForm_le_young r q r' q' hη) (swirlRowForm_le_young r q r' q' hη)
  rw [rowFormFive, rowFormFive, rowFormFive]
  exact h.trans_eq (by ring)

/-! ### The form at a row with small entries -/

/-- The constant of the form with five rows at a row with small entries:
`∑_l 2 μ_l/(4l+3) + ∑_l ∑_k (|angularGram 2 l k| + |swirlGradientGram l k|)`. -/
def rowFormFiveConstant (L : ℕ) : ℝ :=
  ∑ l : Fin L, 2 * angularEigenvalue l / (4 * (l : ℝ) + 3) +
    ∑ l : Fin L, ∑ k : Fin L, (|angularGram 2 l k| + |swirlGradientGram l k|)

/-- A product of two numbers of absolute value at most `ε` times a coefficient is at most `ε²`
times the absolute value of the coefficient. -/
theorem mul_mul_le_sq_mul_abs {x y G ε : ℝ} (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    x * y * G ≤ ε ^ 2 * |G| := by
  have hε : 0 ≤ ε := (abs_nonneg x).trans hx
  have h : |x * y * G| ≤ ε * ε * |G| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg y) hε) le_rfl (abs_nonneg G)
      (mul_nonneg hε hε)
  exact (le_abs_self _).trans (h.trans_eq (by ring))

/-- **The form with five rows at a row with small entries**: if every entry of the rows `e`,
`f` is at most `ε` in absolute value, then `rowFormFive e f ≤ rowFormFiveConstant L · ε²`. Each
square is at most `ε²`, the weights of the meridional part add up to `2 μ_l/(4l+3)` in the
column `l`, and each product of the swirl part is bounded with the absolute value of its Gram
number. -/
theorem rowFormFive_le_of_abs_le (e f : Fin 3 → Fin L → ℝ) {ε : ℝ}
    (he : ∀ c l, |e c l| ≤ ε) (hf : ∀ c l, |f c l| ≤ ε) :
    rowFormFive e f ≤ rowFormFiveConstant L * ε ^ 2 := by
  have hsq : ∀ x : ℝ, |x| ≤ ε → x ^ 2 ≤ ε ^ 2 := fun x hx ↦
    sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hdiag : diagRowForm e f ≤
      (∑ l : Fin L, 2 * angularEigenvalue l / (4 * (l : ℝ) + 3)) * ε ^ 2 := by
    rw [diagRowForm, sum_mul]
    refine sum_le_sum fun l _ ↦ ?_
    have hμ := two_le_angularEigenvalue l
    have hd : (0 : ℝ) ≤ (4 * (l : ℝ) + 3)⁻¹ := inv_nonneg.mpr (by positivity)
    have e0 := mul_le_mul_of_nonneg_left (hsq _ (he 0 l)) (by norm_num : (0 : ℝ) ≤ 2)
    have e1 := mul_le_mul_of_nonneg_left (hsq _ (he 1 l))
      (by linarith : (0 : ℝ) ≤ angularEigenvalue l)
    have e2 := mul_le_mul_of_nonneg_left (hsq _ (hf 0 l))
      (by linarith : (0 : ℝ) ≤ angularEigenvalue l - 2)
    have hN : 2 * e 0 l ^ 2 + angularEigenvalue l * e 1 l ^ 2 +
        (angularEigenvalue l - 2) * f 0 l ^ 2 ≤ 2 * angularEigenvalue l * ε ^ 2 := by
      linarith
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right hN hd).trans_eq (by ring))
  have hswirl : swirlRowForm e f e f ≤
      (∑ l : Fin L, ∑ k : Fin L, (|angularGram 2 l k| + |swirlGradientGram l k|)) * ε ^ 2 := by
    rw [swirlRowForm, sum_mul]
    refine sum_le_sum fun l _ ↦ ?_
    rw [sum_mul]
    refine sum_le_sum fun k _ ↦ ?_
    have h1 := mul_mul_le_sq_mul_abs (G := angularGram 2 l k) (he 2 l) (he 2 k)
    have h2 := mul_mul_le_sq_mul_abs (G := swirlGradientGram l k) (hf 2 l) (hf 2 k)
    exact (add_le_add h1 h2).trans_eq (by ring)
  rw [rowFormFive, rowFormFiveConstant, add_mul]
  exact add_le_add hdiag hswirl

end NavierStokes.SpectralProfile.Eigenpair
