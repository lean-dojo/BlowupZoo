/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRadialMoments

/-!
# Explicit continuum radial bounds from exact published moments

The 36 exact rational moments of orders zero through five are the actual
absolute coefficient budgets of the full six compensation entries. They bound
spectral derivatives directly. The source unit-radius convention is retained:
its `k`th derivative costs `(pi/2)^k`, bounded with the checked rational upper
bound `1.5708` for `pi/2`.

These constants are coarse derivative bounds for interpolation remainders.
They do not prove the tighter published cancellation-sensitive endpoints.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

/-- The exact rational moment is the actual continuum frequency budget. -/
theorem publishedCompensation_radialDerivativeBudget_eq_moment (order slot : Fin 6) :
    publishedCompensation.radialDerivativeBudget slot order.val =
      (publishedCompensationRadialMoment order slot : ℝ) := by
  rw [publishedCompensation_radialDerivativeBudget_eq,
    publishedCompensation_radial_moment_eq]

/-- Exact proposed moments are nonnegative because they equal absolute frequency budgets. -/
theorem publishedCompensation_radialMoment_nonneg (order slot : Fin 6) :
    0 ≤ publishedCompensationRadialMoment order slot := by
  have h : 0 ≤ (publishedCompensationRadialMoment order slot : ℝ) := by
    rw [← publishedCompensation_radialDerivativeBudget_eq_moment]
    exact publishedCompensation.radialDerivativeBudget_nonneg slot order.val
  exact Rat.cast_nonneg.mp h

end NavierStokes.SpectralProfile
