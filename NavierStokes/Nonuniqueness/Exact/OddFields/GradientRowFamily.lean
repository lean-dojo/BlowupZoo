/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowForm

/-!
# The row form of the gradients of a family of stored odd fields

## Motivation

The bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is a bound
for the quadratic form `∑ᵢⱼ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩` of the gradients of the 25 stored
odd inverse fields. `GradientRowForm.lean` gives each pairing as a sum of row forms. Which
form of the combined rows `∑_j c_j (row of field j)` is the quadratic form at a node in `β`?

## The idea

The row forms are bilinear in the two rows: each term is a weight of the columns times a
product of a number of the first row and a number of the second row. So the sum over the
pairs `(i, j)` of `cᵢ cⱼ` times the row form of the rows `i`, `j` is the row form of the
combined row with itself. The divergence overwrite is linear, so it holds for the combined
rows, and the meridional part of the form is a sum of three squares with the weights
`2/(4l+3)`, `μ_l/(4l+3)`, `(μ_l - 2)/(4l+3)`.

## Main results

* `sum_sum_mul_mul_meridionalRowForm`, `sum_sum_mul_mul_swirlRowForm` (scope: all finite
  families of rows, all coefficients): the quadratic form of a family of rows is the row form
  of the combined rows.
* `Eigenpair.CandidateCoefficients.sum_sum_mul_mul_gradientRowForm` (all finite families of
  stored odd fields, all coefficients, all `β`): `∑ᵢⱼ cᵢ cⱼ gradientRowForm (F i) (F j) β` is
  `∑_l (2 X_l² + μ_l Θ_l² + (μ_l - 2) A_l²) / (4l+3)` plus the swirl row form of the combined
  rows, with `X`, `Θ`, `A` the combinations of `gradRadialRow 0`, `gradRadialRow 1`,
  `gradQuotientRow 0`.

## Relations

Uses `meridionalRowForm`, `swirlRowForm`, `meridionalRowForm_eq_of_divergence`,
`gradientRowForm`, `angularEigenvalue_mul_gradQuotientRow_one`
(`Exact/OddFields/GradientRowForm.lean`) and `sum_mul_sum_mul_sum_eq_sum_sum`
(`Exact/OddFields/GradientRuleForms.lean`). `GradientRowAssembly.lean` uses
`sum_sum_mul_mul_gradientRowForm`.

## What stays open

The sign of the swirl row form of the combined rows is not studied. The sum over the nodes in
`β` is in `GradientRowAssembly.lean` and `GradientRowFinal.lean`, as a bound from above.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis Finset

variable {L : ℕ}

/-! ### The row forms are bilinear -/

/-- **The quadratic form of a family of rows in the meridional row form is the row form of the
combined rows**: for a finite family of rows `r i`, `q i` and coefficients `c`,
`∑ᵢⱼ cᵢ cⱼ meridionalRowForm (r i) (q i) (r j) (q j)` is `meridionalRowForm` of the rows
`∑ᵢ cᵢ r i`, `∑ᵢ cᵢ q i` with themselves. The form is a sum of six weighted products, and each
is bilinear (`sum_mul_sum_mul_sum_eq_sum_sum`). -/
theorem sum_sum_mul_mul_meridionalRowForm {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (r q : ι → Fin 3 → Fin L → ℝ) :
    ∑ i, ∑ j, c i * c j * meridionalRowForm (r i) (q i) (r j) (q j) =
      meridionalRowForm (fun a l ↦ ∑ i, c i * r i a l) (fun a l ↦ ∑ i, c i * q i a l)
        (fun a l ↦ ∑ i, c i * r i a l) (fun a l ↦ ∑ i, c i * q i a l) := by
  have hs : ∀ r q r' q' : Fin 3 → Fin L → ℝ, meridionalRowForm r q r' q' =
      ∑ l : Fin L, 1 / (4 * (l : ℝ) + 3) * (r 0 l * r' 0 l) +
        ∑ l : Fin L, angularEigenvalue l / (4 * (l : ℝ) + 3) * (r 1 l * r' 1 l) +
        ∑ l : Fin L, (angularEigenvalue l + 2) / (4 * (l : ℝ) + 3) * (q 0 l * q' 0 l) +
        ∑ l : Fin L, 2 * angularEigenvalue l / (4 * (l : ℝ) + 3) * (q 0 l * q' 1 l) +
        ∑ l : Fin L, 2 * angularEigenvalue l / (4 * (l : ℝ) + 3) * (q 1 l * q' 0 l) +
        ∑ l : Fin L, angularEigenvalue l ^ 2 / (4 * (l : ℝ) + 3) * (q 1 l * q' 1 l) :=
    fun r q r' q' ↦ by
      rw [meridionalRowForm, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by ring
  have key : ∀ (w : Fin L → ℝ) (x y : ι → Fin L → ℝ),
      ∑ l : Fin L, w l * ((∑ i, c i * x i l) * ∑ j, c j * y j l) =
        ∑ i, ∑ j, c i * c j * ∑ l : Fin L, w l * (x i l * y j l) :=
    fun w x y ↦ sum_mul_sum_mul_sum_eq_sum_sum w x y c c
  simp only [hs, mul_add, sum_add_distrib]
  rw [key (fun l ↦ 1 / (4 * (l : ℝ) + 3)) (fun i l ↦ r i 0 l) (fun j l ↦ r j 0 l),
    key (fun l ↦ angularEigenvalue l / (4 * (l : ℝ) + 3)) (fun i l ↦ r i 1 l)
      (fun j l ↦ r j 1 l),
    key (fun l ↦ (angularEigenvalue l + 2) / (4 * (l : ℝ) + 3)) (fun i l ↦ q i 0 l)
      (fun j l ↦ q j 0 l),
    key (fun l ↦ 2 * angularEigenvalue l / (4 * (l : ℝ) + 3)) (fun i l ↦ q i 0 l)
      (fun j l ↦ q j 1 l),
    key (fun l ↦ 2 * angularEigenvalue l / (4 * (l : ℝ) + 3)) (fun i l ↦ q i 1 l)
      (fun j l ↦ q j 0 l),
    key (fun l ↦ angularEigenvalue l ^ 2 / (4 * (l : ℝ) + 3)) (fun i l ↦ q i 1 l)
      (fun j l ↦ q j 1 l)]

/-- **The quadratic form of a family of rows in the swirl row form is the row form of the
combined rows**: for a finite family of rows `r i`, `q i` and coefficients `c`,
`∑ᵢⱼ cᵢ cⱼ swirlRowForm (r i) (q i) (r j) (q j)` is `swirlRowForm` of the rows `∑ᵢ cᵢ r i`,
`∑ᵢ cᵢ q i` with themselves. The form is a sum of two double sums over the columns, and each
is bilinear (`sum_mul_sum_mul_sum_eq_sum_sum` on the pairs of columns). -/
theorem sum_sum_mul_mul_swirlRowForm {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (r q : ι → Fin 3 → Fin L → ℝ) :
    ∑ i, ∑ j, c i * c j * swirlRowForm (r i) (q i) (r j) (q j) =
      swirlRowForm (fun a l ↦ ∑ i, c i * r i a l) (fun a l ↦ ∑ i, c i * q i a l)
        (fun a l ↦ ∑ i, c i * r i a l) (fun a l ↦ ∑ i, c i * q i a l) := by
  have hs : ∀ r q r' q' : Fin 3 → Fin L → ℝ, swirlRowForm r q r' q' =
      ∑ l : Fin L, ∑ k : Fin L, angularGram 2 l k * (r 2 l * r' 2 k) +
        ∑ l : Fin L, ∑ k : Fin L, swirlGradientGram l k * (q 2 l * q' 2 k) :=
    fun r q r' q' ↦ by
      rw [swirlRowForm, ← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
  have key : ∀ (A : ℕ → ℕ → ℝ) (x y : ι → Fin L → ℝ),
      ∑ l : Fin L, ∑ k : Fin L, A l k * ((∑ i, c i * x i l) * ∑ j, c j * y j k) =
        ∑ i, ∑ j, c i * c j * ∑ l : Fin L, ∑ k : Fin L, A l k * (x i l * y j k) :=
    fun A x y ↦ by
      have h := sum_mul_sum_mul_sum_eq_sum_sum (fun p : Fin L × Fin L ↦ A p.1 p.2)
        (fun (i : ι) (p : Fin L × Fin L) ↦ x i p.1) (fun (j : ι) (p : Fin L × Fin L) ↦ y j p.2)
        c c
      simp only [Fintype.sum_prod_type] at h
      exact h
  simp only [hs, mul_add, sum_add_distrib]
  rw [key (fun l k ↦ angularGram 2 l k) (fun i l ↦ r i 2 l) (fun j l ↦ r j 2 l),
    key swirlGradientGram (fun i l ↦ q i 2 l) (fun j l ↦ q j 2 l)]

namespace CandidateCoefficients

variable {M n : ℕ}

/-! ### The quadratic form of a family of stored odd fields -/

/-- **The quadratic form of the row forms of a family of stored odd fields**, for every finite
family `F`, all coefficients `c` and every `β`: `∑ᵢⱼ cᵢ cⱼ gradientRowForm (F i) (F j) β` is
`∑_l (2 X_l² + μ_l Θ_l² + (μ_l - 2) A_l²) / (4l+3)` plus the swirl row form of the combined rows,
where `X_l = ∑_j c_j gradRadialRow 0`, `Θ_l = ∑_j c_j gradRadialRow 1` and
`A_l = ∑_j c_j gradQuotientRow 0` of the field `F j` at the column `l` and the angle `β`. The
row forms are bilinear, and the divergence overwrite holds for the combined rows. -/
theorem sum_sum_mul_mul_gradientRowForm (F : Fin n → CandidateCoefficients M L)
    (c : Fin n → ℝ) (β : ℝ) :
    ∑ i, ∑ j, c i * c j * (F i).gradientRowForm (F j) β =
      ∑ l : Fin L, (2 * (∑ j, c j * (F j).gradRadialRow 0 l β) ^ 2 +
          angularEigenvalue l * (∑ j, c j * (F j).gradRadialRow 1 l β) ^ 2 +
          (angularEigenvalue l - 2) * (∑ j, c j * (F j).gradQuotientRow 0 l β) ^ 2) /
          (4 * (l : ℝ) + 3) +
        swirlRowForm (fun a l ↦ ∑ j, c j * (F j).gradRadialRow a l β)
          (fun a l ↦ ∑ j, c j * (F j).gradQuotientRow a l β)
          (fun a l ↦ ∑ j, c j * (F j).gradRadialRow a l β)
          (fun a l ↦ ∑ j, c j * (F j).gradQuotientRow a l β) := by
  have hdiv : ∀ l : Fin L, angularEigenvalue l * ∑ j, c j * (F j).gradQuotientRow 1 l β =
      -(∑ j, c j * (F j).gradRadialRow 0 l β + 2 * ∑ j, c j * (F j).gradQuotientRow 0 l β) :=
    fun l ↦ by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by
        linear_combination c j * (F j).angularEigenvalue_mul_gradQuotientRow_one l β
  have hmer := sum_sum_mul_mul_meridionalRowForm c
    (fun (i : Fin n) (a : Fin 3) (l : Fin L) ↦ (F i).gradRadialRow a l β)
    (fun (i : Fin n) (a : Fin 3) (l : Fin L) ↦ (F i).gradQuotientRow a l β)
  have hswirl := sum_sum_mul_mul_swirlRowForm c
    (fun (i : Fin n) (a : Fin 3) (l : Fin L) ↦ (F i).gradRadialRow a l β)
    (fun (i : Fin n) (a : Fin 3) (l : Fin L) ↦ (F i).gradQuotientRow a l β)
  have hred := meridionalRowForm_eq_of_divergence
    (fun a l ↦ ∑ j, c j * (F j).gradRadialRow a l β)
    (fun a l ↦ ∑ j, c j * (F j).gradQuotientRow a l β)
    (fun a l ↦ ∑ j, c j * (F j).gradRadialRow a l β)
    (fun a l ↦ ∑ j, c j * (F j).gradQuotientRow a l β) hdiv hdiv
  simp only [gradientRowForm, mul_add, sum_add_distrib]
  rw [hmer, hswirl, hred]
  refine congrArg₂ (· + ·) (sum_congr rfl fun l _ ↦ ?_) rfl
  ring

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair
