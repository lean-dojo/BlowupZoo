/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowMatrix

/-!
# The row form of the gradient at rounded rows is below the form of two row Gram matrices

## Motivation

The kernel program for the gradient bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) stores, for each node in `β`, the row Gram matrix of a first triple of
rounded rows plus a multiple of the row Gram matrix of a second triple. Is the row form of the
gradient at the rounded rows of a combination of fields below the form of this stored matrix?

## The idea

The form of a row Gram matrix is the sum over its three components of the form of the integer
matrix of the component at the combined rounded slots
(`sum_form_rowGramOf_eq_sum_forms`). If the six integer matrices are above the scaled Gram
numbers, the row form of the five rows that are the multiples of the combined rounded slots is
below the six forms with the factors `ρ²/C` (`rowFormFive_le_of_forms`). When the factors of
the second triple are a common multiple `κ` of the factor of the first, the sum is the factor
times the form of the first row Gram matrix plus `κ` times the second.

## Main results

* `rowFormFive_le_rowGramOf` (scope: all rows `R t j k`, all integer matrices `M t k` with
  packed columns that meet the conditions of `massEntry_eq` and forms above the scaled Gram
  numbers, all coefficients, all constants with `ρ₁²/C₁ = ρ₂²/C₂ = κ ρ₀²/C₀`):
  `rowFormFive r q ≤ ρ₀²/C₀ ∑ᵢⱼ cᵢ cⱼ (rowGramOf (R 0) (Mcol 0) i j +
  κ rowGramOf (R 1) (Mcol 1) i j)` for the rows `r`, `q` that are the multiples of the combined
  rounded slots.

## Relations

Uses `rowFormFive_le_of_forms`, `FiniteRank.sum_form_rowGramOf_eq_sum_forms`
(`Exact/OddFields/GradientRowMatrix.lean`), `rowGramOf`, `massRounded`. For the gradient
programs the matrices are `gradientEntry T t k` with the columns `gradientCol T t k`, the rows
are `gradientRowStage`, `κ = 2²⁰`, and the summand of `gradientPartialOf` is the matrix on the
right (`Exact/OddFields/GradientPrograms.lean`). `GradientRowFinal.lean` applies the theorem
(`rowFormFive_le_gradientRowGram`).

## What stays open

The hypotheses are not proved here: the six forms are in `GradientMatrix.lean`, the packed
columns in `GradientMatrixSlots.lean`, and the constants are chosen in `GradientRowFinal.lean`.
The sum over the nodes in `β` and the error of the rounded rows are not in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Numerics CAS.Analysis PDE.Analysis Finset
open NavierStokes.Nonuniqueness.FiniteRank (rowGramOf massRounded massWidth
  sum_form_rowGramOf_eq_sum_forms)

/-- **The row form at the combined rounded rows is below the form of the two row Gram
matrices.** Let `C₀, C₁, C₂ > 0`. Let `M t k` (`t < 2`, `k < 3`) be integer matrices on the 150
columns whose packed columns `Mcol t k` meet the conditions of `massEntry_eq`
(`Mcol t k l' < 2^(massWidth · 150)`, the signed slot `149 - l` of `Mcol t k l'` is `M t k l l'`,
and `|M t k l l'| ≤ 2^216`, for `l, l' < 150`), and let their forms be above the
scaled Gram forms: `C₀ ∑_l 2 u_l²/(4l+3) ≤` the form of `M 0 0`, the form of `M 0 1` is
nonnegative, `C₀ uᵀ G5 u ≤` the form of `M 0 2`, `C₁ ∑_l (μ_l - 2) u_l²/(4l+3) ≤` the form of
`M 1 0`, `C₂ ∑_l u_l²/(μ_l (4l+3)) ≤` the form of `M 1 1`, `C₁ uᵀ G7 u ≤` the form of `M 1 2`,
for every `u`. Let `ρ₁²/C₁ = ρ₂²/C₂ = κ ρ₀²/C₀`. For rows `R t j k`, coefficients `c` and the
combined rounded slots `v_tk(l) = ∑ⱼ cⱼ massRounded (R t j k) l`, let `r_0 = ρ₀ v₀₀`,
`r_2 = ρ₀ v₀₂`, `q_0 = ρ₁ v₁₀`, `q_2 = ρ₁ v₁₂`, `r_1 = (ρ₂/μ_l) v₁₁`. Then
`rowFormFive r q ≤ ρ₀²/C₀ ∑ᵢⱼ cᵢ cⱼ (rowGramOf (R 0) (Mcol 0) i j +
κ rowGramOf (R 1) (Mcol 1) i j)`. -/
theorem rowFormFive_le_rowGramOf {n : ℕ} {ρ₀ ρ₁ ρ₂ C₀ C₁ C₂ κ : ℝ} (hC₀ : 0 < C₀)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hκ₁ : ρ₁ ^ 2 / C₁ = κ * (ρ₀ ^ 2 / C₀))
    (hκ₂ : ρ₂ ^ 2 / C₂ = κ * (ρ₀ ^ 2 / C₀))
    {Mcol : ℕ → ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hMlt : ∀ t < 2, ∀ k < 3, ∀ l' < 150, Mcol t k l' < 2 ^ (massWidth * 150))
    (hM : ∀ t < 2, ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol t k l') = M t k l l')
    (hMb : ∀ t < 2, ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M t k l l').natAbs ≤ 2 ^ 216)
    (h00 : ∀ u : ℕ → ℝ, C₀ * ∑ l : Fin 150, 2 * u l ^ 2 / (4 * (l : ℝ) + 3) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (M 0 0 l l' : ℝ))
    (h01 : ∀ u : ℕ → ℝ,
      0 ≤ ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (M 0 1 l l' : ℝ))
    (h02 : ∀ u : ℕ → ℝ,
      C₀ * ∑ l : Fin 150, ∑ k : Fin 150, u l * u k * angularGram 2 l k ≤
        ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (M 0 2 l l' : ℝ))
    (h10 : ∀ u : ℕ → ℝ,
      C₁ * ∑ l : Fin 150, (angularEigenvalue l - 2) * u l ^ 2 / (4 * (l : ℝ) + 3) ≤
        ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (M 1 0 l l' : ℝ))
    (h11 : ∀ u : ℕ → ℝ,
      C₂ * ∑ l : Fin 150, u l ^ 2 / (angularEigenvalue l * (4 * (l : ℝ) + 3)) ≤
        ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (M 1 1 l l' : ℝ))
    (h12 : ∀ u : ℕ → ℝ,
      C₁ * ∑ l : Fin 150, ∑ k : Fin 150, u l * u k * swirlGradientGram l k ≤
        ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (M 1 2 l l' : ℝ))
    (R : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) (r q : Fin 3 → Fin 150 → ℝ)
    (hr0 : ∀ l : Fin 150, r 0 l = ρ₀ * ∑ j, c j * (massRounded (R 0 j 0) l : ℝ))
    (hr1 : ∀ l : Fin 150, r 1 l =
      ρ₂ / angularEigenvalue l * ∑ j, c j * (massRounded (R 1 j 1) l : ℝ))
    (hr2 : ∀ l : Fin 150, r 2 l = ρ₀ * ∑ j, c j * (massRounded (R 0 j 2) l : ℝ))
    (hq0 : ∀ l : Fin 150, q 0 l = ρ₁ * ∑ j, c j * (massRounded (R 1 j 0) l : ℝ))
    (hq2 : ∀ l : Fin 150, q 2 l = ρ₁ * ∑ j, c j * (massRounded (R 1 j 2) l : ℝ)) :
    rowFormFive r q ≤ ρ₀ ^ 2 / C₀ * ∑ i, ∑ j, c i * c j *
      ((rowGramOf (R 0) (Mcol 0) i j : ℝ) + κ * (rowGramOf (R 1) (Mcol 1) i j : ℝ)) := by
  have key := rowFormFive_le_of_forms hC₀ hC₁ hC₂ h00 h01 h02 h10 h11 h12
    (fun l ↦ ∑ j, c j * (massRounded (R 0 j 0) l : ℝ))
    (fun l ↦ ∑ j, c j * (massRounded (R 0 j 1) l : ℝ))
    (fun l ↦ ∑ j, c j * (massRounded (R 0 j 2) l : ℝ))
    (fun l ↦ ∑ j, c j * (massRounded (R 1 j 0) l : ℝ))
    (fun l ↦ ∑ j, c j * (massRounded (R 1 j 1) l : ℝ))
    (fun l ↦ ∑ j, c j * (massRounded (R 1 j 2) l : ℝ)) r q hr0 hr1 hr2 hq0 hq2
  have g0 := sum_form_rowGramOf_eq_sum_forms (Mcol := Mcol 0) (M := M 0) (hMlt 0 (by omega))
    (hM 0 (by omega)) (hMb 0 (by omega)) (R 0) c
  have g1 := sum_form_rowGramOf_eq_sum_forms (Mcol := Mcol 1) (M := M 1) (hMlt 1 (by omega))
    (hM 1 (by omega)) (hMb 1 (by omega)) (R 1) c
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at g0 g1
  have hsplit : ∑ i, ∑ j, c i * c j *
      ((rowGramOf (R 0) (Mcol 0) i j : ℝ) + κ * (rowGramOf (R 1) (Mcol 1) i j : ℝ)) =
      ∑ i, ∑ j, c i * c j * (rowGramOf (R 0) (Mcol 0) i j : ℝ) +
        κ * ∑ i, ∑ j, c i * c j * (rowGramOf (R 1) (Mcol 1) i j : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, g0, g1]
  exact key.trans_eq (by rw [hκ₁, hκ₂]; ring)

end NavierStokes.SpectralProfile.Eigenpair
