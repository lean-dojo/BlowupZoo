/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableNodeCS
public import NavierStokes.Nonuniqueness.Ball.QGram.GramAssembly
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallTable

/-!
# The targets of the even table kernel against the intermediate tables

At a meridian point `r = 32 u / v ≤ 32`, `θ ∈ (0, π)`, the targets `X_I` of the even table kernel
with the tables `evenTableExact` are `2 ψ_scale` times the frame components of
`Q ψ̄_j - P_j` (`P_j = intermediateField j`), so `∑_I X_I² = 8 π² ‖Q ψ̄_j - P_j‖²`
(`sum_sq_evenTabX_eq`), using `√(2π) = 2 ψ_scale σ` (`sqrt_two_pi_eq_psiScale`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

/-- `√(2π) = 2 ψ_scale σ`. -/
theorem sqrt_two_pi_eq_psiScale : √(2 * π) = 2 * psiScale * eigenvectorNormalization := by
  have hπ := pi_pos
  have hσ := eigenvectorNormalization_pos
  have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  have h : √(2 * π) * √(2 / π) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π * (2 / π) = 2 ^ 2 by field_simp,
      Real.sqrt_sq (by norm_num)]
  unfold psiScale
  field_simp
  linarith

/-- **The targets of the even table kernel against the intermediate tables.** At a meridian point
`r = 32 u / v ≤ 32`, `θ ∈ (0, π)`, the targets are `2 ψ_scale` times the frame components of
`Q ψ̄_j - P_j`, so their squares sum to `8 π² ‖Q ψ̄_j - P_j‖²`. -/
theorem sum_sq_evenTabX_eq {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) (j : Fin 19) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    ∑ I, evenTabX u v (evenTableExact u v) j I θ * evenTabX u v (evenTableExact u v) j I θ =
      8 * π ^ 2 * ‖publishedCompensation.cartesianOperator (point (32 * u / v) θ 0)
          (evenApproximateEigenfunction j (point (32 * u / v) θ 0)) -
        intermediateField j (point (32 * u / v) θ 0)‖ ^ 2 := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  set r : ℝ := 32 * u / v with hr
  have hr0 : 0 < r := by positivity
  have hr32 : r ≤ 32 := by
    rw [hr, div_le_iff₀ hvR]
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  set c : Fin 3 → ℝ := fun J ↦ evenFrame j r θ J with hc
  have hψ : evenApproximateEigenfunction j (point r θ 0) = ∑ J, c J • frame θ 0 J := by
    have := combination_point_eq_frame (k := fun i ↦ (evenMode i).kind)
      (l := fun i ↦ (evenMode i).degree) basisParameters_evenRoot
      (fun i ↦ eigenvectorNormalization * evenEigenvectors i j) hr0.ne' θ
    exact this
  set q := publishedCompensation.cartesianOperator (point r θ 0)
    (evenApproximateEigenfunction j (point r θ 0)) with hq
  set P := intermediateField j (point r θ 0) with hP
  have hqI : ∀ I, ⟪frame θ 0 I, q⟫ = ∑ J, publishedCompensation.normalizedEntry
      (compensationSlot I J) (u * π / (2 * v)) θ * c J := by
    intro I
    rw [hq, hψ, cartesianOperator_point_frame _ hr0 hθ, inner_sum]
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
  have hPI : ∀ I, ⟪frame θ 0 I, P⟫ = eigenvectorNormalization * evenTableExact u v j I θ := by
    intro I
    rw [evenTableExact_eq_inner hu hv j I hθ, ← mul_assoc,
      mul_inv_cancel₀ eigenvectorNormalization_pos.ne', one_mul]
  have hX : ∀ I, evenTabX u v (evenTableExact u v) j I θ = 2 * psiScale * ⟪frame θ 0 I, q - P⟫ := by
    intro I
    rw [inner_sub_right, hqI, hPI]
    unfold evenTabX tableTarget
    rw [sqrt_two_pi_eq_psiScale]
    ring
  have hnorm : ‖q - P‖ ^ 2 = ∑ I, ⟪frame θ 0 I, q - P⟫ * ⟪frame θ 0 I, q - P⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← (frameBasis θ 0).sum_inner_mul_inner (q - P) (q - P)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [frameBasis_apply, real_inner_comm (q - P)]
  rw [hnorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hX I]
  have := psiScale_sq
  nlinarith [this]

end NavierStokes.Nonuniqueness.Ball
