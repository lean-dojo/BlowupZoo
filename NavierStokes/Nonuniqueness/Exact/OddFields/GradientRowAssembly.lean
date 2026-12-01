/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowFamily
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowBound
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSums

/-!
# The gradient form of a family of stored odd fields from approximate rows

## Motivation

The bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is a bound
for the quadratic form `∑ᵢⱼ cᵢ cⱼ ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩` of the gradients of the stored odd
inverse fields. A kernel program has, at each node in `β`, rounded rows and a bound of the row
form at them. How does the quadratic form follow from such bounds at the nodes?

## The idea

Each pairing is `4π s³` times the sum over the nodes of the trapezoid rule of the row form of
the two fields (`integral_sum_inner_fderiv_eq_rowForm`). The quadratic form of the row forms at
a node is the form with five rows at the combined exact rows
(`sum_sum_mul_mul_gradientRowForm`). By Young's inequality it is at most `(1+η)` times the form
at any other rows plus `(1+1/η)` times the form at the difference
(`rowFormFive_le_young`). The weights of the rule are positive, so bounds of the two forms at
every node add up.

## Main results

* `Eigenpair.CandidateCoefficients.sum_sum_mul_mul_gradientRowForm_eq_rowFormFive` (all finite
  families of stored odd fields, all coefficients, all `β`): the quadratic form of the row
  forms is `rowFormFive` at the combined rows.
* `Eigenpair.CandidateCoefficients.sum_sum_mul_mul_integral_sum_inner_fderiv_le_of_rows` (all
  finite families of stored odd fields of one positive scale `s`, all `N` with `2M + 6 < 2N`,
  all coefficients, all `η > 0`, all rows `r a`, `q a` at the nodes with bounds `G a` of the
  form at them and `E a` of the form at the difference to the exact combined rows):
  `∑ᵢⱼ cᵢ cⱼ ∫ ∑_k ⟨∂_k v_i, ∂_k v_j⟩ ≤ 4π s³ ∑_a τ_a ((1+η) G_a + (1+1/η) E_a)`.

## Relations

Uses `integral_sum_inner_fderiv_eq_rowForm` (`Exact/OddFields/GradientRowForm.lean`),
`sum_sum_mul_mul_gradientRowForm` (`Exact/OddFields/GradientRowFamily.lean`),
`rowFormFive_le_young` (`Exact/OddFields/GradientRowBound.lean`),
`PDE.Analysis.sum_sum_mul_mul_mul_sum_eq`
(`Upstream/PDEAtlas/Analysis/Scalar/WeightedSums.lean`) and
`CAS.Analysis.quarterTrapezoidWeight_pos`. The mass twin is
`FiniteRank.sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf`
(`Exact/FiniteRank/MassRowForms.lean`).
`GradientRowFinal.lean` applies the last theorem,
`sum_sum_mul_mul_integral_sum_inner_fderiv_le_of_rows`, to the rounded rows of the programs
(`sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram`). There the bounds `G a` come
from `rowFormFive_le_rowGramOf` (`Exact/OddFields/GradientRowProgram.lean`) and the bounds
`E a` from `rowFormFive_le_of_abs_le` with the error of the rounded rows. The first two
theorems of this module are used inside it only.

## What stays open

The rows `r a`, `q a` and the bounds `G a`, `E a` are hypotheses: the rounded rows of the
program, their error and the integer forms are not in this module. `GradientRowFinal.lean`
supplies them, with the weights `π/(4N)` times the integer weights
(`quarterTrapezoidWeight_eq_trapezoidRowWeight`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory CAS.Analysis PDE.Analysis Finset
open scoped RealInnerProductSpace

variable {M L n : ℕ}

/-- **The quadratic form of the row forms of a family is the form with five rows at the
combined rows**, for every finite family of stored odd fields, all coefficients and every `β`:
`∑ᵢⱼ cᵢ cⱼ gradientRowForm (F i) (F j) β = rowFormFive` of the rows
`∑_j c_j gradRadialRow` and `∑_j c_j gradQuotientRow` of the fields `F j` at `β`. It is
`sum_sum_mul_mul_gradientRowForm` with the two definitions unfolded. -/
theorem sum_sum_mul_mul_gradientRowForm_eq_rowFormFive (F : Fin n → CandidateCoefficients M L)
    (c : Fin n → ℝ) (β : ℝ) :
    ∑ i, ∑ j, c i * c j * (F i).gradientRowForm (F j) β =
      rowFormFive (fun k l ↦ ∑ j, c j * (F j).gradRadialRow k l β)
        (fun k l ↦ ∑ j, c j * (F j).gradQuotientRow k l β) := by
  rw [rowFormFive, diagRowForm]
  exact sum_sum_mul_mul_gradientRowForm F c β

/-- **The gradient form of a family of stored odd fields from approximate rows.** For fields
`F j` of one positive scale `s`, every `N` with `2M + 6 < 2N`, every `c` and every `η > 0`, let
`r a`, `q a` be any rows at the nodes `a π/(2N)` of the trapezoid rule, let `G a` be a bound of
the form with five rows at them, and `E a` a bound of the form at the difference of the exact
combined rows `∑_j c_j gradRadialRow`, `∑_j c_j gradQuotientRow` and them. Then
`∑ᵢⱼ cᵢ cⱼ ∫ ∑_k ⟨∂_k v_i, ∂_k v_j⟩ ≤ 4π s³ ∑_a τ_a ((1+η) G_a + (1+1/η) E_a)` with the weights
`τ = quarterTrapezoidWeight N`. The bound is from above only. -/
theorem sum_sum_mul_mul_integral_sum_inner_fderiv_le_of_rows
    (F : Fin n → CandidateCoefficients M L) {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s)
    {N : ℕ} (hN : 2 * M + 3 + 3 < 2 * N) (c : Fin n → ℝ) {η : ℝ} (hη : 0 < η)
    (r q : Fin (N + 1) → Fin 3 → Fin L → ℝ) (G E : Fin (N + 1) → ℝ)
    (hG : ∀ a, rowFormFive (r a) (q a) ≤ G a)
    (hE : ∀ a : Fin (N + 1), rowFormFive
      ((fun k l ↦ ∑ j, c j * (F j).gradRadialRow k l (a * Real.pi / (2 * N))) - r a)
      ((fun k l ↦ ∑ j, c j * (F j).gradQuotientRow k l (a * Real.pi / (2 * N))) - q a) ≤
        E a) :
    ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (F i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      4 * Real.pi * s ^ 3 * ∑ a : Fin (N + 1),
        quarterTrapezoidWeight N a * ((1 + η) * G a + (1 + 1 / η) * E a) := by
  have hpos : (0 : ℝ) < 4 * Real.pi * s ^ 3 := by positivity
  have h1 : (0 : ℝ) ≤ 1 + η := by linarith
  have h2 : (0 : ℝ) ≤ 1 + 1 / η := by
    have h := one_div_pos.mpr hη
    linarith
  have hpair : ∀ i j : Fin n, ∫ x, ∑ k : Fin 3,
      ⟪fderiv ℝ (F i).cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * s ^ 3 * ∑ a : Fin (N + 1),
        quarterTrapezoidWeight N a * (F i).gradientRowForm (F j) (a * Real.pi / (2 * N)) :=
    fun i j ↦ by
      have h := (F i).integral_sum_inner_fderiv_eq_rowForm (F j) (by rw [hF i]; exact hs)
        (by rw [hF i, hF j]) hN
      rw [hF i] at h
      exact h
  have hform : ∀ a : Fin (N + 1),
      ∑ i, ∑ j, c i * c j * (F i).gradientRowForm (F j) (a * Real.pi / (2 * N)) ≤
        (1 + η) * G a + (1 + 1 / η) * E a := fun a ↦ by
    rw [sum_sum_mul_mul_gradientRowForm_eq_rowFormFive F c (a * Real.pi / (2 * N))]
    exact (rowFormFive_le_young _ _ (r a) (q a) hη).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hG a) h1) (mul_le_mul_of_nonneg_left (hE a) h2))
  simp only [hpair]
  rw [sum_sum_mul_mul_mul_sum_eq c (4 * Real.pi * s ^ 3)
    (fun a : Fin (N + 1) ↦ quarterTrapezoidWeight N a)
    (fun i j a ↦ (F i).gradientRowForm (F j) (a * Real.pi / (2 * N)))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ?_) hpos.le
  exact mul_le_mul_of_nonneg_left (hform a) (quarterTrapezoidWeight_pos (by omega) a).le

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
