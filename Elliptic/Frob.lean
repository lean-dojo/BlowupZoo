/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.Defs

/-!
# The Frobenius pairing of matrices

## Motivation

What does the pairing `ξ : η` of `Elliptic.frob` satisfy, so that it can stand for the inner
product of gradients in an elliptic system?

## The idea

`ξ : η = ∑ᵢ ⟨ξ eᵢ, η eᵢ⟩` is a sum of inner products in `ℝᵐ`, so it is bilinear and symmetric,
`ξ : ξ = ∑ᵢ |ξ eᵢ|²` is nonnegative, and the inequality of Cauchy and Schwarz holds term by term
and then for the sum. Against the identity the pairing is the trace, and against `x ⊗ x` it is
`⟨x, ξ x⟩`, because `x = ∑ᵢ xᵢ eᵢ`. Three uses of the inequality of Cauchy and Schwarz bound the
form `ξ : η + (b : ξ)(b : η)` by `(1 + |b|²) |ξ| |η|`.

## Main results

* `Elliptic.frob_eq_sum` (all): `ξ : η = ∑ᵢⱼ ξʲᵢ ηʲᵢ`, the sum over the entries.
* `Elliptic.abs_frob_le` (all): `|ξ : η| ≤ |ξ| |η|`.
* `Elliptic.frob_self_le`, `Elliptic.sqrt_frob_self_le` (all): `|ξ|² ≤ n ‖ξ‖²` and
  `|ξ| ≤ √n ‖ξ‖`, with the operator norm on the right.
* `Elliptic.abs_frob_add_mul_le` (all): `|ξ : η + (b : ξ)(b : η)| ≤ (1 + |b|²) |ξ| |η|`, the bound
  for the coefficients of an integral `∫ |∇u|² + (b : ∇u)²`.
* `Elliptic.frob_id_eq_trace` (all): against the identity the pairing is Mathlib's trace.
* `Elliptic.frob_outer_left` (all): `(x ⊗ x) : ξ = ⟨x, ξ x⟩`.
* `Elliptic.frob_id_id`, `Elliptic.frob_id_outer`, `Elliptic.frob_outer_outer` (all): the three
  pairings of `I` and `x ⊗ x`, which are `n`, `|x|²` and `|x|⁴`.
* `Elliptic.outer_smul`, `Elliptic.norm_outer` (all): `(t x) ⊗ (t x) = t² x ⊗ x`, and the operator
  norm of `x ⊗ x` is `|x|²`.

## Relations

Uses the definitions of `Elliptic.Defs`. The matrix `x ⊗ x` of `Elliptic.outer` is Mathlib's
`InnerProductSpace.rankOne ℝ x x` by definition, `norm_outer` is `InnerProductSpace.norm_rankOne`,
and `frob_id_eq_trace` links the pairing with the identity to `LinearMap.trace`.
`Elliptic.System`, `Elliptic.WeakGradient`, `Elliptic.Radial`, `Elliptic.DeGiorgi.Family` and
`Elliptic.GiustiMiranda` use the lemmas here. The lemmas are general facts about matrices:
candidates for PDEAtlas.

## What stays open

The pairing is written with the standard basis of `ℝⁿ`. That it does not depend on the
orthonormal basis is not proved here, since nothing below needs it.
-/

open scoped InnerProductSpace

namespace Elliptic

local notation "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

/-- The Frobenius pairing is additive in its first argument. -/
theorem frob_add_left (ξ₁ ξ₂ η : (ℝ^n) →L[ℝ] ℝ^m) :
    frob (ξ₁ + ξ₂) η = frob ξ₁ η + frob ξ₂ η := by
  simp [frob, inner_add_left, Finset.sum_add_distrib]

/-- The Frobenius pairing is additive in its second argument. -/
theorem frob_add_right (ξ η₁ η₂ : (ℝ^n) →L[ℝ] ℝ^m) :
    frob ξ (η₁ + η₂) = frob ξ η₁ + frob ξ η₂ := by
  simp [frob, inner_add_right, Finset.sum_add_distrib]

/-- The Frobenius pairing is homogeneous in its first argument. -/
theorem frob_smul_left (t : ℝ) (ξ η : (ℝ^n) →L[ℝ] ℝ^m) : frob (t • ξ) η = t * frob ξ η := by
  simp [frob, inner_smul_left, Finset.mul_sum]

/-- The Frobenius pairing is homogeneous in its second argument. -/
theorem frob_smul_right (t : ℝ) (ξ η : (ℝ^n) →L[ℝ] ℝ^m) : frob ξ (t • η) = t * frob ξ η := by
  simp [frob, inner_smul_right, Finset.mul_sum]

/-- The Frobenius pairing is symmetric. -/
theorem frob_comm (ξ η : (ℝ^n) →L[ℝ] ℝ^m) : frob ξ η = frob η ξ := by
  simp [frob, real_inner_comm]

/-- The pairing with the zero matrix on the left is zero. -/
@[simp] theorem frob_zero_left (η : (ℝ^n) →L[ℝ] ℝ^m) : frob 0 η = 0 := by simp [frob]

/-- The pairing with the zero matrix on the right is zero. -/
@[simp] theorem frob_zero_right (ξ : (ℝ^n) →L[ℝ] ℝ^m) : frob ξ 0 = 0 := by simp [frob]

/-- The Frobenius pairing of a difference, in the first argument. -/
theorem frob_sub_left (ξ₁ ξ₂ η : (ℝ^n) →L[ℝ] ℝ^m) :
    frob (ξ₁ - ξ₂) η = frob ξ₁ η - frob ξ₂ η := by
  simp [frob, inner_sub_left, Finset.sum_sub_distrib]

/-- The Frobenius pairing of a difference, in the second argument. -/
theorem frob_sub_right (ξ η₁ η₂ : (ℝ^n) →L[ℝ] ℝ^m) :
    frob ξ (η₁ - η₂) = frob ξ η₁ - frob ξ η₂ := by
  simp [frob, inner_sub_right, Finset.sum_sub_distrib]

/-- `ξ : ξ = ∑ᵢ |ξ eᵢ|²`, the square of the Frobenius norm. -/
theorem frob_self (ξ : (ℝ^n) →L[ℝ] ℝ^m) :
    frob ξ ξ = ∑ i, ‖ξ (EuclideanSpace.single i 1)‖ ^ 2 := by
  simp [frob]

/-- The Frobenius pairing in entries: `ξ : η = ∑ᵢⱼ ξʲᵢ ηʲᵢ`, where `ξʲᵢ = (ξ eᵢ)ʲ`. -/
theorem frob_eq_sum (ξ η : (ℝ^n) →L[ℝ] ℝ^m) :
    frob ξ η = ∑ i, ∑ j, ξ (EuclideanSpace.single i 1) j * η (EuclideanSpace.single i 1) j := by
  simp only [frob, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `ξ : ξ ≥ 0`. -/
theorem frob_self_nonneg (ξ : (ℝ^n) →L[ℝ] ℝ^m) : 0 ≤ frob ξ ξ := by
  rw [frob_self]
  positivity

/-- The inequality of Cauchy and Schwarz for the Frobenius pairing: `|ξ : η| ≤ |ξ| |η|`. -/
theorem abs_frob_le (ξ η : (ℝ^n) →L[ℝ] ℝ^m) : |frob ξ η| ≤ √(frob ξ ξ) * √(frob η η) := by
  rw [frob_self, frob_self]
  calc |frob ξ η| ≤ ∑ i, |⟪ξ (EuclideanSpace.single i 1), η (EuclideanSpace.single i 1)⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖ξ (EuclideanSpace.single i 1)‖ * ‖η (EuclideanSpace.single i 1)‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The Frobenius norm is at most `√n` times the operator norm: `|ξ|² ≤ n ‖ξ‖²`. -/
theorem frob_self_le (ξ : (ℝ^n) →L[ℝ] ℝ^m) : frob ξ ξ ≤ n * ‖ξ‖ ^ 2 := by
  rw [frob_self]
  calc ∑ i : Fin n, ‖ξ (EuclideanSpace.single i 1)‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := ξ.le_opNorm (EuclideanSpace.single i (1 : ℝ))
        have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
        rw [h1, mul_one] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = n * ‖ξ‖ ^ 2 := by simp

/-- The same without squares: `|ξ| ≤ √n ‖ξ‖`. -/
theorem sqrt_frob_self_le (ξ : (ℝ^n) →L[ℝ] ℝ^m) : √(frob ξ ξ) ≤ √n * ‖ξ‖ := by
  calc √(frob ξ ξ) ≤ √(n * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (frob_self_le ξ)
    _ = √n * ‖ξ‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg ξ)]

/-- For every matrix `b`: `|ξ : η + (b : ξ)(b : η)| ≤ (1 + |b|²) |ξ| |η|`, by the inequality of
Cauchy and Schwarz for each of the three pairings. -/
theorem abs_frob_add_mul_le (b ξ η : (ℝ^n) →L[ℝ] ℝ^m) :
    |frob ξ η + frob b ξ * frob b η| ≤ (1 + frob b b) * (√(frob ξ ξ) * √(frob η η)) := by
  have hs := Real.mul_self_sqrt (frob_self_nonneg b)
  calc |frob ξ η + frob b ξ * frob b η|
      ≤ |frob ξ η| + |frob b ξ| * |frob b η| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ √(frob ξ ξ) * √(frob η η) +
        (√(frob b b) * √(frob ξ ξ)) * (√(frob b b) * √(frob η η)) :=
        add_le_add (abs_frob_le ξ η)
          (mul_le_mul (abs_frob_le _ ξ) (abs_frob_le _ η) (abs_nonneg _) (by positivity))
    _ = (1 + frob b b) * (√(frob ξ ξ) * √(frob η η)) := by
        linear_combination (√(frob ξ ξ) * √(frob η η)) * hs

/-- Against the identity the Frobenius pairing is the trace: `I : ξ = ∑ᵢ (ξ eᵢ)ᵢ`. -/
theorem frob_id_left (ξ : (ℝ^n) →L[ℝ] ℝ^n) :
    frob (ContinuousLinearMap.id ℝ (ℝ^n)) ξ = ∑ i, ξ (EuclideanSpace.single i 1) i := by
  simp [frob, EuclideanSpace.inner_single_left]

/-- Against the identity the Frobenius pairing is the trace of Mathlib. -/
theorem frob_id_eq_trace (ξ : (ℝ^n) →L[ℝ] ℝ^n) :
    frob (ContinuousLinearMap.id ℝ (ℝ^n)) ξ = LinearMap.trace ℝ (ℝ^n) ξ.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner ξ.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [frob]

/-- `(t x) ⊗ (t x) = t² (x ⊗ x)`. -/
theorem outer_smul (t : ℝ) (x : ℝ^n) : outer (t • x) = t ^ 2 • outer x := by
  ext1 h
  simp only [outer, InnerProductSpace.rankOne_apply, inner_smul_left, smul_apply, conj_trivial]
  module

/-- `0 ⊗ 0 = 0`. -/
@[simp] theorem outer_zero : outer (0 : ℝ^n) = 0 := by
  ext1 h
  simp [outer]

/-- The operator norm of `x ⊗ x` is `|x|²`. -/
theorem norm_outer (x : ℝ^n) : ‖outer x‖ = ‖x‖ ^ 2 := by
  rw [outer, InnerProductSpace.norm_rankOne, sq]

/-- `(x ⊗ x) : ξ = ⟨x, ξ x⟩`. -/
theorem frob_outer_left (x : ℝ^n) (ξ : (ℝ^n) →L[ℝ] ℝ^n) : frob (outer x) ξ = ⟪x, ξ x⟫_ℝ := by
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
    simpa using h.symm
  have h1 : ∀ i, ⟪outer x (EuclideanSpace.single i 1), ξ (EuclideanSpace.single i 1)⟫_ℝ =
      x i * ⟪x, ξ (EuclideanSpace.single i 1)⟫_ℝ := by
    intro i
    simp [outer, inner_smul_left, EuclideanSpace.inner_single_right]
  simp only [frob, h1]
  conv_rhs => rw [hx, map_sum, inner_sum]
  simp [inner_smul_right, ← hx]

/-- `I : I = n`, the trace of the identity. -/
@[simp] theorem frob_id_id :
    frob (ContinuousLinearMap.id ℝ (ℝ^n)) (ContinuousLinearMap.id ℝ (ℝ^n)) = n := by
  simp [frob_id_left]

/-- `I : (x ⊗ x) = |x|²`, the trace of `x ⊗ x`. -/
@[simp] theorem frob_id_outer (x : ℝ^n) :
    frob (ContinuousLinearMap.id ℝ (ℝ^n)) (outer x) = ‖x‖ ^ 2 := by
  rw [frob_comm, frob_outer_left]
  simp

/-- `(x ⊗ x) : I = |x|²`. -/
@[simp] theorem frob_outer_id (x : ℝ^n) :
    frob (outer x) (ContinuousLinearMap.id ℝ (ℝ^n)) = ‖x‖ ^ 2 := by
  rw [frob_comm, frob_id_outer]

/-- `(x ⊗ x) : (x ⊗ x) = |x|⁴`. -/
@[simp] theorem frob_outer_outer (x : ℝ^n) : frob (outer x) (outer x) = ‖x‖ ^ 4 := by
  rw [frob_outer_left]
  simp only [outer, InnerProductSpace.rankOne_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

end Elliptic
