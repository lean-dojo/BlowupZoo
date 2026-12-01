/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableTarget
public import NavierStokes.Nonuniqueness.Determinant.OddBallTablesSpec

/-!
# The targets of the odd table kernel against the frozen tables

At a meridian point `r = 32 u / v ≤ 32`, `θ ∈ (0, π)`, the targets `X_I` of the odd table kernel
with the tables `oddBallT` are `2 ψ_scale` times the frame components of `Q ψ̄_a - P_a`
(`P_a = oddTableField 22 (frozenP a)`, the frozen table of the odd residual split), so
`∑_I X^a_I X^b_I = 8 π² ⟪Q ψ̄_a - P_a, Q ψ̄_b - P_b⟫` (`sum_mul_oddTabX_eq`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.Determinant
open scoped RealInnerProductSpace

/-- The frame components of `Q ψ̄_a - P_a` at a meridian point are the targets over `2 ψ_scale`. -/
theorem oddTabX_eq {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (a : Fin 25) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) (I : Fin 3) :
    oddTabX u v (oddBallT u v) a I θ = 2 * psiScale *
      ⟪frame θ 0 I, publishedCompensation.cartesianOperator (point (32 * u / v) θ 0)
          (oddApproximateEigenfunction a (point (32 * u / v) θ 0)) -
        oddTableField 22 (frozenP a) (point (32 * u / v) θ 0)⟫ := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  set r : ℝ := 32 * u / v with hr
  have hr0 : 0 < r := by positivity
  have hr32 : r ≤ 32 := by
    rw [hr, div_le_iff₀ hvR]
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  set c : Fin 3 → ℝ := fun J ↦ oddFrame a r θ J with hc
  have hψ : oddApproximateEigenfunction a (point r θ 0) = ∑ J, c J • frame θ 0 J :=
    combination_point_eq_frame (k := fun i ↦ (oddMode i).kind)
      (l := fun i ↦ (oddMode i).degree) basisParameters_oddRoot
      (fun i ↦ eigenvectorNormalization * oddEigenvectors i a) hr0.ne' θ
  have hqI : ⟪frame θ 0 I, publishedCompensation.cartesianOperator (point r θ 0)
      (oddApproximateEigenfunction a (point r θ 0))⟫ = ∑ J, publishedCompensation.normalizedEntry
        (compensationSlot I J) (u * π / (2 * v)) θ * c J := by
    rw [hψ, cartesianOperator_point_frame _ hr0 hθ, inner_sum]
    simp only [inner_smul_right]
    rw [Finset.sum_eq_single I]
    · rw [real_inner_self_eq_norm_sq, (orthonormal_frame θ 0).1 I, one_pow, mul_one,
        sphericalMatrix_eq_gramMatrix _ hr32]
      unfold gramMatrix
      simp only [symmetricMatrixFromSix_apply]
      have ht : π * r / 64 = u * π / (2 * v) := by rw [hr]; ring
      rw [ht]
    · intro K _ hK
      rw [(orthonormal_frame θ 0).2 (Ne.symm hK), mul_zero]
    · intro h; exact absurd (Finset.mem_univ I) h
  have hPI : ⟪frame θ 0 I, oddTableField 22 (frozenP a) (point r θ 0)⟫ =
      eigenvectorNormalization * oddBallT u v a I θ := by
    rw [oddBallT_eq_inner hu hv a I hθ, ← mul_assoc,
      mul_inv_cancel₀ eigenvectorNormalization_pos.ne', one_mul]
  rw [inner_sub_right, hqI, hPI]
  unfold oddTabX tableTarget
  rw [sqrt_two_pi_eq_psiScale]
  ring

/-- **The products of the targets.** -/
theorem sum_mul_oddTabX_eq {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (a b : Fin 25) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    ∑ I, oddTabX u v (oddBallT u v) a I θ * oddTabX u v (oddBallT u v) b I θ =
      8 * π ^ 2 * ⟪publishedCompensation.cartesianOperator (point (32 * u / v) θ 0)
          (oddApproximateEigenfunction a (point (32 * u / v) θ 0)) -
        oddTableField 22 (frozenP a) (point (32 * u / v) θ 0),
        publishedCompensation.cartesianOperator (point (32 * u / v) θ 0)
          (oddApproximateEigenfunction b (point (32 * u / v) θ 0)) -
        oddTableField 22 (frozenP b) (point (32 * u / v) θ 0)⟫ := by
  set A := publishedCompensation.cartesianOperator (point (32 * u / v) θ 0)
      (oddApproximateEigenfunction a (point (32 * u / v) θ 0)) -
    oddTableField 22 (frozenP a) (point (32 * u / v) θ 0)
  set B := publishedCompensation.cartesianOperator (point (32 * u / v) θ 0)
      (oddApproximateEigenfunction b (point (32 * u / v) θ 0)) -
    oddTableField 22 (frozenP b) (point (32 * u / v) θ 0)
  have hAB : ⟪A, B⟫ = ∑ I, ⟪frame θ 0 I, A⟫ * ⟪frame θ 0 I, B⟫ := by
    rw [← (frameBasis θ 0).sum_inner_mul_inner A B]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [frameBasis_apply, real_inner_comm A]
  rw [hAB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [oddTabX_eq hu huv a hθ I, oddTabX_eq hu huv b hθ I]
  have e : ∀ x y : ℝ, 2 * psiScale * x * (2 * psiScale * y) = 8 * π ^ 2 * (x * y) :=
    fun x y ↦ by linear_combination (4 * x * y) * psiScale_sq
  exact e _ _

end NavierStokes.Nonuniqueness.Ball
