/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossChain
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableTarget

/-!
# The targets of the cross kernel against the frozen velocities

At a meridian point `r = 32 u / v ≤ 32`, `θ ∈ (0, π)`, the targets of the cross kernel on the
scaled inputs are `ψ_scale / 4` times the frame components of `Q ψ̄_a` and `-ψ_scale / 32` times
those of the frozen velocity `F_b = -σ B b` of a stored field `B b` of scale `22`, so their
products sum to `-(8 π² / 512) ⟪Q ψ̄_a, F_b⟫` (`sum_mul_velCrossX_eq`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.Determinant
open scoped RealInnerProductSpace

/-- The field side of the scaled cross kernel. -/
def velCrossXa (u v : ℕ) (a : Fin 25) (i : Fin 3) (θ : ℝ) : ℝ :=
  tableTarget (fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ / 8)
    psiScale (fun θ I ↦ oddFrame a (32 * u / v) θ I) (fun _ _ ↦ 0) i θ

/-- The velocity side of the scaled cross kernel. -/
def velCrossXb (B : ℕ → FiniteRank.OddCoefficients 300 150) (u v b : ℕ) (i : Fin 3) (θ : ℝ) : ℝ :=
  tableTarget (fun s θ ↦ publishedCompensation.normalizedEntry s (u * π / (2 * v)) θ / 8)
    psiScale (fun _ _ ↦ 0) (fun i θ ↦ velBallT B u v b i θ / 64) i θ

/-- **The products of the targets.** -/
theorem sum_mul_velCrossX_eq {B : ℕ → FiniteRank.OddCoefficients 300 150} {u v : ℕ} (hu : 0 < u)
    (huv : u ≤ v) (a : Fin 25) {b : ℕ} (hscale : (B b).scale = 22) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    ∑ i, velCrossXa u v a i θ * velCrossXb B u v b i θ =
      -(8 * π ^ 2 / 512) *
          ⟪compensatedOddEigenfunction publishedCompensation a (point (32 * u / v) θ 0),
        ((-eigenvectorNormalization) • B b).cartesianVelocity (point (32 * u / v) θ 0)⟫ := by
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
  set A := compensatedOddEigenfunction publishedCompensation a (point r θ 0) with hA
  set F := ((-eigenvectorNormalization) • B b).cartesianVelocity (point r θ 0) with hF
  have hqI : ∀ I, ⟪frame θ 0 I, A⟫ = ∑ J, publishedCompensation.normalizedEntry
      (compensationSlot I J) (u * π / (2 * v)) θ * c J := by
    intro I
    rw [hA, compensatedOddEigenfunction, hψ, cartesianOperator_point_frame _ hr0 hθ, inner_sum]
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
  have hXa : ∀ I, velCrossXa u v a I θ = psiScale / 4 * ⟪frame θ 0 I, A⟫ := by
    intro I
    rw [hqI]
    unfold velCrossXa tableTarget
    rw [mul_sum, mul_sum]
    simp only [mul_zero, sub_zero]
    refine sum_congr rfl fun J _ ↦ ?_
    ring
  have hXb : ∀ I, velCrossXb B u v b I θ = -(psiScale / 32) * ⟪frame θ 0 I, F⟫ := by
    intro I
    have h := velBallT_eq_inner hu hv hscale I θ
    unfold velCrossXb tableTarget
    simp only [mul_zero, sum_const_zero, zero_sub]
    rw [h, sqrt_two_pi_eq_psiScale]
    field_simp [eigenvectorNormalization_pos.ne']
    ring
  have hAB : ⟪A, F⟫ = ∑ I, ⟪frame θ 0 I, A⟫ * ⟪frame θ 0 I, F⟫ := by
    rw [← (frameBasis θ 0).sum_inner_mul_inner A F]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [frameBasis_apply, real_inner_comm A]
  rw [hAB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hXa I, hXb I]
  have e : ∀ x y : ℝ, psiScale / 4 * x * (-(psiScale / 32) * y) =
      -(8 * π ^ 2 / 512) * (x * y) :=
    fun x y ↦ by linear_combination (-(x * y) / 128) * psiScale_sq
  exact e _ _

end NavierStokes.Nonuniqueness.Ball
