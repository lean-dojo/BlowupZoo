/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowBound
public import NavierStokes.Nonuniqueness.Exact.FiniteRank.MassRowForms

/-!
# The row form of the gradient with five rows is below the forms of the integer matrices

## Motivation

The kernel program for the gradient bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) evaluates, at each node in `β`, the forms of integer matrices at rounded
rows: three matrices for each of two triples of rows. Is the row form of the gradient at the
rounded rows below these integer forms, and are the integer forms the form of the row Gram
matrix that the program stores?

## The idea

The five rows of the form are fixed multiples of five program rows: `r_0 = ρ₀ y₀₀`,
`r_2 = ρ₀ y₀₂`, `q_0 = ρ₁ y₁₀`, `q_2 = ρ₁ y₁₂` and `r_1 = (ρ₂/μ_l) y₁₁`. So the row form is
`ρ₀²` times the Gram forms of `y₀₀`, `y₀₂`, plus `ρ₁²` times those of `y₁₀`, `y₁₂`, plus `ρ₂²`
times that of `y₁₁`, each with its own Gram numbers. If a form `Φ` is above `C` times the Gram
form of its row, the row form is below the sum of the six forms with the factors `ρ²/C`.
The form of the middle row of the first triple is only used through its sign. On the side of
the program, the form of a row Gram matrix is the sum over its three components of the form
of the integer matrix at the combined rounded slots.

## Main results

* `rowFormFive_le_of_forms` (scope: all `L`, all positive constants `C₀`, `C₁`, `C₂`, all
  factors `ρ₀`, `ρ₁`, `ρ₂`, all six forms above the scaled Gram forms, all rows that are the
  multiples of program rows): `rowFormFive r q ≤ ρ₀²/C₀ (Φ₀₀ + Φ₀₁ + Φ₀₂) + ρ₁²/C₁ (Φ₁₀ + Φ₁₂)
  + ρ₂²/C₂ Φ₁₁`.
* `FiniteRank.sum_form_rowGramOf_eq_sum_forms` (all rows, all integer matrices whose packed
  columns meet the conditions of `massEntry_eq`, all coefficients): the form of `rowGramOf` is
  the sum over the three components of the form of the matrix at the combined rounded slots.

## Relations

Uses `rowFormFive`, `diagRowForm`, `two_le_angularEigenvalue`
(`Exact/OddFields/GradientRowBound.lean`), `swirlRowForm`, `swirlGradientGram`
(`Exact/OddFields/GradientRowForm.lean`), `sum_form_rowGramOf`, `sum_form_massEntry`
(`Exact/FiniteRank/MassRowForms.lean`). `rowGramOf_form_nonneg_of_form_nonneg` of that module
uses the equality of the second statement inside its proof. `GradientRowProgram.lean` uses
`rowFormFive_le_of_forms` and `sum_form_rowGramOf_eq_sum_forms`.

## What stays open

The hypotheses on the six forms are proved for `gradientEntry` in `GradientMatrix.lean`, for a
table that passes `oddReciprocalCheck 195 302`. The instance with the powers of two of the
programs is `rowFormFive_le_gradientRowGram` (`GradientRowFinal.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis Finset

variable {L : ℕ}

/-- **The row form with five rows is below forms that are above the scaled Gram forms.** Let
`C₀, C₁, C₂ > 0` and let six functions of a row satisfy, for every `u`:
`C₀ ∑_l 2 u_l²/(4l+3) ≤ Φ₀₀ u`, `0 ≤ Φ₀₁ u`, `C₀ uᵀ G5 u ≤ Φ₀₂ u`,
`C₁ ∑_l (μ_l - 2) u_l²/(4l+3) ≤ Φ₁₀ u`, `C₂ ∑_l u_l²/(μ_l (4l+3)) ≤ Φ₁₁ u` and
`C₁ uᵀ G7 u ≤ Φ₁₂ u`, with `G5 = angularGram 2` and `G7 = swirlGradientGram`. Let the five rows
be `r_0 = ρ₀ y₀₀`, `r_2 = ρ₀ y₀₂`, `q_0 = ρ₁ y₁₀`, `q_2 = ρ₁ y₁₂`, `r_1 = (ρ₂/μ_l) y₁₁`. Then
`rowFormFive r q ≤ ρ₀²/C₀ (Φ₀₀ y₀₀ + Φ₀₁ y₀₁ + Φ₀₂ y₀₂) + ρ₁²/C₁ (Φ₁₀ y₁₀ + Φ₁₂ y₁₂) +
ρ₂²/C₂ Φ₁₁ y₁₁` for every row `y₀₁`. The row form is the sum of the scaled Gram forms of the
five rows. -/
theorem rowFormFive_le_of_forms {ρ₀ ρ₁ ρ₂ C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) {Φ00 Φ01 Φ02 Φ10 Φ11 Φ12 : (ℕ → ℝ) → ℝ}
    (h00 : ∀ u : ℕ → ℝ, C₀ * ∑ l : Fin L, 2 * u l ^ 2 / (4 * (l : ℝ) + 3) ≤ Φ00 u)
    (h01 : ∀ u : ℕ → ℝ, 0 ≤ Φ01 u)
    (h02 : ∀ u : ℕ → ℝ,
      C₀ * ∑ l : Fin L, ∑ k : Fin L, u l * u k * angularGram 2 l k ≤ Φ02 u)
    (h10 : ∀ u : ℕ → ℝ,
      C₁ * ∑ l : Fin L, (angularEigenvalue l - 2) * u l ^ 2 / (4 * (l : ℝ) + 3) ≤ Φ10 u)
    (h11 : ∀ u : ℕ → ℝ,
      C₂ * ∑ l : Fin L, u l ^ 2 / (angularEigenvalue l * (4 * (l : ℝ) + 3)) ≤ Φ11 u)
    (h12 : ∀ u : ℕ → ℝ,
      C₁ * ∑ l : Fin L, ∑ k : Fin L, u l * u k * swirlGradientGram l k ≤ Φ12 u)
    (y00 y01 y02 y10 y11 y12 : ℕ → ℝ) (r q : Fin 3 → Fin L → ℝ)
    (hr0 : ∀ l : Fin L, r 0 l = ρ₀ * y00 l)
    (hr1 : ∀ l : Fin L, r 1 l = ρ₂ / angularEigenvalue l * y11 l)
    (hr2 : ∀ l : Fin L, r 2 l = ρ₀ * y02 l)
    (hq0 : ∀ l : Fin L, q 0 l = ρ₁ * y10 l)
    (hq2 : ∀ l : Fin L, q 2 l = ρ₁ * y12 l) :
    rowFormFive r q ≤ ρ₀ ^ 2 / C₀ * (Φ00 y00 + Φ01 y01 + Φ02 y02) +
      ρ₁ ^ 2 / C₁ * (Φ10 y10 + Φ12 y12) + ρ₂ ^ 2 / C₂ * Φ11 y11 := by
  have hd : diagRowForm r q =
      ρ₀ ^ 2 * ∑ l : Fin L, 2 * y00 l ^ 2 / (4 * (l : ℝ) + 3) +
        ρ₂ ^ 2 * ∑ l : Fin L, y11 l ^ 2 / (angularEigenvalue l * (4 * (l : ℝ) + 3)) +
        ρ₁ ^ 2 * ∑ l : Fin L, (angularEigenvalue l - 2) * y10 l ^ 2 / (4 * (l : ℝ) + 3) := by
    rw [diagRowForm, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    have hμ : angularEigenvalue l ≠ 0 :=
      (by have h := two_le_angularEigenvalue l; linarith : (0 : ℝ) < angularEigenvalue l).ne'
    rw [hr0 l, hr1 l, hq0 l]
    have hd3 : (4 * (l : ℝ) + 3) ≠ 0 := by positivity
    field_simp
  have hsw : swirlRowForm r q r q =
      ρ₀ ^ 2 * ∑ l : Fin L, ∑ k : Fin L, y02 l * y02 k * angularGram 2 l k +
        ρ₁ ^ 2 * ∑ l : Fin L, ∑ k : Fin L, y12 l * y12 k * swirlGradientGram l k := by
    rw [swirlRowForm, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hr2 l, hr2 k, hq2 l, hq2 k]
    ring
  have hinv : ∀ C X Y : ℝ, 0 < C → C * X ≤ Y → X ≤ C⁻¹ * Y := fun C X Y hC h ↦ by
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)
    rwa [inv_mul_cancel_left₀ hC.ne'] at h'
  have m00 := mul_le_mul_of_nonneg_left (hinv _ _ _ hC₀ (h00 y00)) (sq_nonneg ρ₀)
  have m02 := mul_le_mul_of_nonneg_left (hinv _ _ _ hC₀ (h02 y02)) (sq_nonneg ρ₀)
  have m10 := mul_le_mul_of_nonneg_left (hinv _ _ _ hC₁ (h10 y10)) (sq_nonneg ρ₁)
  have m11 := mul_le_mul_of_nonneg_left (hinv _ _ _ hC₂ (h11 y11)) (sq_nonneg ρ₂)
  have m12 := mul_le_mul_of_nonneg_left (hinv _ _ _ hC₁ (h12 y12)) (sq_nonneg ρ₁)
  have m01 : 0 ≤ ρ₀ ^ 2 * (C₀⁻¹ * Φ01 y01) :=
    mul_nonneg (sq_nonneg ρ₀) (mul_nonneg (inv_nonneg.mpr hC₀.le) (h01 y01))
  have hall := add_le_add (add_le_add (add_le_add m00 m11) m10) (add_le_add m02 m12)
  rw [rowFormFive, hd, hsw]
  exact (hall.trans (le_add_of_nonneg_right m01)).trans_eq (by ring)

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics CAS.Analysis Finset

variable {n : ℕ}

/-- **The form of a row Gram matrix is the sum of the forms of its three integer matrices at
the combined rounded slots.** For integer matrices `M k` whose packed columns `Mcol k` meet the
conditions of `massEntry_eq`, all rows `R` and every `c`,
`∑ᵢⱼ cᵢ cⱼ rowGramOf R Mcol i j = ∑_k ∑_{l,l'} v_k(l) v_k(l') M k l l'` with
`v_k(l) = ∑ⱼ cⱼ massRounded (R j k) l`. It is `sum_form_rowGramOf` and `sum_form_massEntry` in
each component. -/
theorem sum_form_rowGramOf_eq_sum_forms {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ}
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (R : ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * (rowGramOf R Mcol i j : ℝ) =
      ∑ k : Fin 3, ∑ l ∈ range 150, ∑ l' ∈ range 150,
        (∑ j, c j * (massRounded (R j k) l : ℝ)) *
          (∑ j, c j * (massRounded (R j k) l' : ℝ)) * (M k l l' : ℝ) := by
  rw [sum_form_rowGramOf]
  exact sum_congr rfl fun k _ ↦
    sum_form_massEntry (hMlt k k.isLt) (hM k k.isLt) (hMb k k.isLt) (fun j : Fin n ↦ R j k) c

end NavierStokes.Nonuniqueness.FiniteRank
