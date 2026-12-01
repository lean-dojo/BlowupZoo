/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationGridBounds

/-!
# Compensation bounds on the full physical angular domain

The six source angular bases have exact parity about the equator. Absolute
radial derivative bounds on `[0, pi/2]` therefore extend to `[0, pi]` without
changing their constants. This transfer retains the source's odd sine basis
for `A13` and the sign reversal of `A12,A23`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- The signs of the six entries under reflection about the equator. -/
def compensationAngularReflectionSign (slot : Fin 6) : ℝ :=
  ![1, -1, 1, 1, -1, 1] slot

/-- The angular bases have the source's exact equatorial parity. -/
theorem compensationAngularMode_pi_sub (slot : Fin 6) (l : ℕ) (θ : ℝ) :
    compensationAngularMode slot l (Real.pi - θ) =
      compensationAngularReflectionSign slot * compensationAngularMode slot l θ := by
  have heven : 2 * (l : ℝ) * (Real.pi - θ) =
      (2 * l : ℕ) * Real.pi - 2 * (l : ℝ) * θ := by push_cast; ring
  have heven' : (2 * (l : ℝ) + 2) * (Real.pi - θ) =
      (2 * (l + 1) : ℕ) * Real.pi - (2 * (l : ℝ) + 2) * θ := by push_cast; ring
  have hodd : (2 * (l : ℝ) + 1) * (Real.pi - θ) =
      (2 * l + 1 : ℕ) * Real.pi - (2 * (l : ℝ) + 1) * θ := by push_cast; ring
  fin_cases slot <;> dsimp [compensationAngularMode, compensationAngularReflectionSign]
  all_goals first
    | rw [heven, Real.cos_nat_mul_pi_sub]; simp [pow_mul]
    | rw [heven', Real.sin_nat_mul_pi_sub]; simp [pow_mul]
    | rw [hodd, Real.sin_nat_mul_pi_sub]; simp [pow_add, pow_mul]

/-- Reflection preserves every radial derivative up to the entry's equatorial sign. -/
theorem CompensationCoefficients.iteratedDeriv_normalizedEntry_pi_sub {M L : ℕ}
    (Q : CompensationCoefficients M L) (slot : Fin 6) (k : ℕ) (t θ : ℝ) :
    iteratedDeriv k (fun r ↦ Q.normalizedEntry slot r (Real.pi - θ)) t =
      compensationAngularReflectionSign slot *
        iteratedDeriv k (fun r ↦ Q.normalizedEntry slot r θ) t := by
  rw [Q.iteratedDeriv_normalizedEntry_eq, Q.iteratedDeriv_normalizedEntry_eq]
  simp_rw [compensationAngularMode_pi_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

end NavierStokes.SpectralProfile
