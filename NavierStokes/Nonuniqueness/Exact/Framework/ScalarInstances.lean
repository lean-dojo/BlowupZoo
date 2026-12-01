/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Framework.ExactSolution

/-!
# Two instances of Theorem 3: one real unknown

## Motivation

Can the four assumptions of Theorem 3 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 24-26)
hold together with (3.16) and (3.17)? A theorem whose hypotheses cannot be met says nothing, so
we want at least one setting in which Lean checks all of them.

## The idea

Take `H₀ = H₁ = B = ℝ` and the equation `w + w² + E = 0` for one real number `w`: `L₁ w = w`,
`L₂ = 0`, `N(w) = w²`, and no finite-rank part (`n = 0`), so the interpolation operator is zero
and `δ₁ = 1`. With `K₀ = K₁ = K₃ = 1` and `K₂ = 1/2` the left side of (3.16) is `1/2`, and (3.17)
reads `1/4 - 4 ε₂ ≥ 0`. Theorem 3 then gives a root with `|w| ≤ (1/2 - √(1/4 - 4 ε₂))/2`.

This is a scalar analogue of the "simple case" of the toy model in Section 3.1 (p. 21), where
the linear operator is coercive and nothing has to be approximated. Because `n = 0` and
`L₂ = 0`, the clauses about the finite-rank part hold for an empty family: (3.11), the bounds
on `R` and `Φ` in (3.15). That instance shows that the hypotheses are consistent; it does not
exercise the finite-rank part of Theorem 3.

The second instance (`RankOne`) does. The equation is `2 w + w² + E = 0`, split as `L₁ w = w`
(coercive) and `L₂ w = w`. The finite-rank part has `n = 1`: `ψ = 1`, `s₁(f) = f`, so the
interpolation is exact (`δ₁ = 0`), and `φ = -1/2` solves `L φ = -L₂ ψ` exactly (`r = 0`,
`ε₁ = 0`), with `γ₁ = 1` and `γ₂ = 1/2`. The left side of (3.16) is `1`, (3.17) reads
`1 - 9 ε₂ ≥ 0`, and Theorem 3 gives a root with `|w| ≤ (1 - √(1 - 9 ε₂))/3`.

## Main results

* `aprioriBounds`, `finiteRankApproximation`, `residualEstimate`, `nonlinearEstimate` (**one
  example** setting, every residual `E` and bound `ε₂ ≥ |E|`): the four assumptions.
* `exists_root` (**family**: all `E` with `|E| ≤ ε₂ ≤ 1/16`): Theorem 3 in this setting, a root of
  `w + w² + E` with the radius (3.18).
* `RankOne.aprioriBounds`, `RankOne.finiteRankApproximation` and
  `Scalar.nonlinearEstimate_of_K₃_eq_one` (**one example** setting with `n = 1` and `L₂ = 1`):
  Assumptions 2, 3 and 5 with a finite-rank part that is not empty; Assumption 4 is the hypothesis
  `|E| ≤ ε₂`.
* `RankOne.exists_root` (**family**: all `E` with `|E| ≤ ε₂ ≤ 1/9`): Theorem 3 in that setting, a
  root of `2 w + w² + E`.

## Relations

`Scalar.exists_root` and `RankOne.exists_root` are `exists_errorEquation_norm_le` for the constants
`Scalar.constants ε₂` and `RankOne.constants ε₂`.

## What stays open

Nothing in this file. The toy model of Section 3.1 itself, the nonlinear Poisson equation on
the cube with its Sobolev spaces, is the instance `Framework.Toy.exists_solution` of
`Framework.ToyModel`.
-/

@[expose] public noncomputable section

open PDE.Analysis.Operator
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Framework.Scalar

set_option linter.missingDocs true

/-- The constants of the scalar instance: `K₀ = K₁ = K₃ = δ₁ = 1`, `K₂ = 1/2`, no finite-rank
part, and the residual bound `ε₂`. -/
def constants (ε₂ : ℝ) : Constants where
  K₀ := 1
  K₁ := 1
  K₂ := 1 / 2
  K₃ := 1
  δ₁ := 1
  ε₁ := 0
  ε₂ := ε₂
  γ₁ := 0
  γ₂ := 0

/-- The coefficient map of the empty finite-rank part. -/
def coefficients : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0) :=
  0

/-- The nonlinear term `N(u) = u²`, paired with `w` as `u² w`. -/
def nonlinearity (u : ℝ) : StrongDual ℝ ℝ :=
  (u ^ 2) • ContinuousLinearMap.id ℝ ℝ

/-- Assumption 2 for one real unknown: `L₁ = 1`, `L₂ = 0`. -/
theorem aprioriBounds (ε₂ : ℝ) :
    AprioriBounds (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (0 : ℝ →L[ℝ] ℝ) (constants ε₂) where
  injective := Function.injective_id
  compact := isCompactOperator_id
  K₀_pos := one_pos
  norm_embedding_le f := by simp [constants]
  K₁_pos := one_pos
  K₁_mul_norm_sq_le f := by
    rw [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, sq_abs]
    simp [constants, sq]
  K₂_pos := by norm_num [constants]
  norm_L₂_le f := by simp [constants]

/-- Assumption 3 with no finite-rank part: the interpolation operator is zero, so `δ₁ = 1`. -/
theorem finiteRankApproximation (ε₂ : ℝ) :
    FiniteRankApproximation (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (0 : ℝ →L[ℝ] ℝ) coefficients (fun i : Fin 0 ↦ i.elim0)
      (fun i : Fin 0 ↦ i.elim0) (fun i : Fin 0 ↦ i.elim0) (constants ε₂) where
  norm_interpolation_sub_le f := by simp [interpolation, coefficients, constants]
  inverseField_eq i := i.elim0
  norm_R_le := by simp [constants]
  γ₁_nonneg := le_rfl
  norm_coefficients_le f := by simp [coefficients, constants]
  eq_3_15_Φ := by simp [constants]

/-- Assumption 4: the residual is at most `ε₂`. -/
theorem residualEstimate {E ε₂ : ℝ} (hE : |E| ≤ ε₂) : ResidualEstimate E (constants ε₂) :=
  hE

/-- Assumption 5 for `N(u) = u²`, for any constants with `K₃ = 1`. -/
theorem nonlinearEstimate_of_K₃_eq_one {c : Constants} (hc : c.K₃ = 1) :
    NonlinearEstimate (ContinuousLinearMap.id ℝ ℝ) nonlinearity c where
  K₃_pos := by
    rw [hc]
    exact one_pos
  bounded u w := by
    simp only [nonlinearity, hc, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_pow, one_mul, sq_abs, le_refl]
  continuous := ⟨1, fun u₁ u₂ w ↦ by
    simp only [nonlinearity, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs, one_mul]
    rw [show u₁ ^ 2 * w - u₂ ^ 2 * w = (u₁ + u₂) * (u₁ - u₂) * w by ring, abs_mul, abs_mul]
    gcongr
    exact abs_add_le u₁ u₂⟩

/-- Assumption 5 for `N(u) = u²`, with `K₃ = 1`. -/
theorem nonlinearEstimate (ε₂ : ℝ) :
    NonlinearEstimate (ContinuousLinearMap.id ℝ ℝ) nonlinearity (constants ε₂) :=
  nonlinearEstimate_of_K₃_eq_one rfl

/-- **Theorem 3 for one real unknown.** If `|E| ≤ ε₂ ≤ 1/16`, the equation `w + w² + E = 0` has a
real root with `|w| ≤ (1/2 - √(1/4 - 4 ε₂)) / 2`, the radius (3.18) for the constants of this
setting. Every hypothesis of Theorem 3 is checked, so the theorem is not empty. -/
theorem exists_root {E ε₂ : ℝ} (hE : |E| ≤ ε₂) (hε : ε₂ ≤ 1 / 16) :
    ∃ w : ℝ, |w| ≤ (1 / 2 - √(1 / 4 - 4 * ε₂)) / 2 ∧ w + w ^ 2 + E = 0 := by
  have hcoer : (constants ε₂).coercivity = 1 / 2 := by
    norm_num [Constants.coercivity, constants]
  have hM : (constants ε₂).M₄ = 1 / 4 - 4 * ε₂ := by
    rw [Constants.M₄, hcoer]
    norm_num [constants]
  have hR : (constants ε₂).Rw = (1 / 2 - √(1 / 4 - 4 * ε₂)) / 2 := by
    rw [Constants.Rw, hcoer, hM]
    norm_num [constants]
  obtain ⟨w, hw, heq⟩ := exists_errorEquation_norm_le (aprioriBounds ε₂) (nonlinearEstimate ε₂)
      (finiteRankApproximation ε₂)
    (by rw [hcoer]; norm_num) (residualEstimate hE) (by rw [hM]; linarith)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (1 + (constants ε₂).γ₁ * (constants ε₂).γ₂) * (constants ε₂).Rw =
        (1 / 2 - √(1 / 4 - 4 * ε₂)) / 2 := by
      rw [hR]
      norm_num [constants]
    rw [← h1, ← Real.norm_eq_abs]
    exact hw
  · have h := heq 1
    simp only [nonlinearity, ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply,
      zero_apply, smul_apply, smul_eq_mul, mul_one, add_zero, RCLike.inner_apply, conj_trivial,
      one_mul] at h
    linarith

end NavierStokes.Nonuniqueness.Exact.Framework.Scalar

namespace NavierStokes.Nonuniqueness.Exact.Framework.RankOne

set_option linter.missingDocs true

/-- The constants of the instance with a rank-one part: `K₀ = K₁ = K₂ = K₃ = γ₁ = 1`,
`γ₂ = 1/2`, and `δ₁ = ε₁ = 0` because the interpolation and the approximate solution are
exact. -/
def constants (ε₂ : ℝ) : Constants where
  K₀ := 1
  K₁ := 1
  K₂ := 1
  K₃ := 1
  δ₁ := 0
  ε₁ := 0
  ε₂ := ε₂
  γ₁ := 1
  γ₂ := 1 / 2

/-- The coefficient map `s₁(f) = f` of the rank-one part. -/
def coefficients : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- `s₁(f) = f`. -/
theorem coefficients_apply (f : ℝ) (i : Fin 1) : coefficients f i = f := by
  simp [coefficients, Subsingleton.elim i 0]

/-- `|S(f)| = |f|`. -/
theorem norm_coefficients (f : ℝ) : ‖coefficients f‖ = ‖f‖ := by
  simp [coefficients, norm_smul]

/-- Assumption 2 for one real unknown: `L₁ = 1`, `L₂ = 1`. -/
theorem aprioriBounds (ε₂ : ℝ) :
    AprioriBounds (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (constants ε₂) where
  injective := Function.injective_id
  compact := isCompactOperator_id
  K₀_pos := one_pos
  norm_embedding_le f := by simp [constants]
  K₁_pos := one_pos
  K₁_mul_norm_sq_le f := by
    rw [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, sq_abs]
    simp [constants, sq]
  K₂_pos := one_pos
  norm_L₂_le f := by simp [constants]

/-- Assumption 3 with a rank-one part: `n = 1`, `ψ = 1`, `s₁(f) = f`, so the interpolation is
the identity and `δ₁ = 0`; `φ = -1/2` solves `L φ = -L₂ ψ` exactly, so `r = 0` and `ε₁ = 0`. -/
theorem finiteRankApproximation (ε₂ : ℝ) :
    FiniteRankApproximation (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) coefficients
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (-(1 / 2) : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (constants ε₂) where
  norm_interpolation_sub_le f := by
    have h : interpolation coefficients (fun _ : Fin 1 ↦ (1 : ℝ)) f = f := by
      simp [interpolation, reconstruction_apply, coefficients_apply]
    simp [h, constants]
  inverseField_eq i g := by
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply,
      RCLike.inner_apply, conj_trivial, add_zero]
    ring
  norm_R_le := by simp [constants]
  γ₁_nonneg := zero_le_one
  norm_coefficients_le f := by simp [norm_coefficients, constants]
  eq_3_15_Φ := by
    have h : ∑ _i : Fin 1, ‖(-(1 / 2) : ℝ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      simp
    rw [h, Real.sqrt_sq (by norm_num)]
    exact le_rfl

/-- **Theorem 3 with a finite-rank part that is not empty.** If `|E| ≤ ε₂ ≤ 1/9`, the equation
`2 w + w² + E = 0` has a real root with `|w| ≤ (1 - √(1 - 9 ε₂)) / 3`. Here `L₁ = 1` is the
coercive part, and `L₂ = 1` is handled by the finite-rank approximation with `n = 1`, `ψ = 1`
and `φ = -1/2`, so (3.11) and both bounds (3.15) hold for a family with one member. The bound is
`(1 + γ₁ γ₂) R_w` with the radius (3.18) for the constants of this setting. -/
theorem exists_root {E ε₂ : ℝ} (hE : |E| ≤ ε₂) (hε : ε₂ ≤ 1 / 9) :
    ∃ w : ℝ, |w| ≤ (1 - √(1 - 9 * ε₂)) / 3 ∧ 2 * w + w ^ 2 + E = 0 := by
  have hcoer : (constants ε₂).coercivity = 1 := by
    norm_num [Constants.coercivity, constants]
  have hM : (constants ε₂).M₄ = 1 - 9 * ε₂ := by
    rw [Constants.M₄, hcoer]
    simp only [constants]
    ring
  have hR : (constants ε₂).Rw = (1 - √(1 - 9 * ε₂)) * (2 / 9) := by
    rw [Constants.Rw, hcoer, hM]
    simp only [constants]
    ring
  obtain ⟨w, hw, heq⟩ := exists_errorEquation_norm_le (aprioriBounds ε₂)
    (Scalar.nonlinearEstimate_of_K₃_eq_one (c := constants ε₂) rfl) (finiteRankApproximation ε₂)
    (by rw [hcoer]; norm_num) (show ResidualEstimate E (constants ε₂) from hE)
    (by rw [hM]; linarith)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (1 + (constants ε₂).γ₁ * (constants ε₂).γ₂) * (constants ε₂).Rw =
        (1 - √(1 - 9 * ε₂)) / 3 := by
      rw [hR]
      simp only [constants]
      ring
    rw [← h1, ← Real.norm_eq_abs]
    exact hw
  · have h := heq 1
    simp only [Scalar.nonlinearity, ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply,
      smul_apply, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial, one_mul] at h
    linarith

end NavierStokes.Nonuniqueness.Exact.Framework.RankOne
