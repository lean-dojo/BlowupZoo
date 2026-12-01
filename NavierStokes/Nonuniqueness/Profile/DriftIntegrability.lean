/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Drift
public import NavierStokes.Nonuniqueness.Profile.Integrability
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Whole-space integrability of the self-similar velocity drift

Radial cancellation makes `U + x · ∇U` square integrable, even when `U` itself
has an inverse-radius tail and need not be globally square integrable. This is
an integrability result; the bound `ε_U` on the `L²` norm of the stationary residual of the
frozen candidate is `lintegral_sq_frozenStationaryResidual_le_cert`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Filter
open scoped ENNReal

/-- The actual self-similar velocity drift is measurable. -/
theorem CandidateCoefficients.measurable_velocityDrift {M L : ℕ}
    (B : CandidateCoefficients M L) : Measurable (velocityDrift B.cartesianVelocity) := by
  exact B.continuous_cartesianVelocity.measurable.add
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
      ((measurable_fderiv ℝ B.cartesianVelocity).prodMk measurable_id))

/-- The drift has a nonsingular inverse-cubic majorant away from the origin. -/
theorem CandidateCoefficients.exists_one_add_norm_cube_bound_velocityDrift {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖velocityDrift B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 3 := by
  obtain ⟨A, hA, hnear⟩ := B.exists_cube_compactification_bound_velocityDrift
  obtain ⟨D, hD, hfar⟩ := B.exists_inv_radius_cube_bound_velocityDrift hscale
  refine ⟨8 * (A + D), by positivity, fun x hx ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hr : ‖x‖ ≤ 1
  · have hnorm : ‖velocityDrift B.cartesianVelocity x‖ ≤ A := by
      refine (hnear x hx).trans ?_
      exact mul_le_of_le_one_right hA
        (by simpa using pow_le_pow_left₀ (Real.cos_arctan_pos _).le (Real.cos_le_one _) 3)
    have hcube : (1 + ‖x‖) ^ 3 ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hcube (norm_nonneg
      (velocityDrift B.cartesianVelocity x))]
  · have hnorm := (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 3)).mp (hfar x hx)
    have hcube : (1 + ‖x‖) ^ 3 ≤ (2 * ‖x‖) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    nlinarith [mul_le_mul_of_nonneg_left hcube
      (norm_nonneg (velocityDrift B.cartesianVelocity x))]

/-- The full velocity drift has finite whole-space `L²` norm. -/
theorem CandidateCoefficients.memLp_two_velocityDrift {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (velocityDrift B.cartesianVelocity) 2 volume := by
  obtain ⟨C, hC, hbound⟩ := B.exists_one_add_norm_cube_bound_velocityDrift hscale
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    B.measurable_velocityDrift.aestronglyMeasurable hC (k := 3)
    (by filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx using hbound x hx)
    (by rw [finrank_euclideanSpace_fin]; norm_num)

end NavierStokes.SpectralProfile
