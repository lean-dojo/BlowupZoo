/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationDerivativeBounds
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact absolute row sums of the published compensation coefficients

All 270,000 coefficients enter the checked absolute row sums (`publishedCompensation_row_sum`).
The radial derivative budget of each entry is the rational sum of these row sums against the
powers of the radial frequencies (`publishedCompensation_radialDerivativeBudget_eq`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- The natural frequencies agree exactly with the continuum frequencies. -/
theorem cast_compensationRadialFrequencyNat (slot : Fin 6) (m : ℕ) :
    (compensationRadialFrequencyNat slot m : ℝ) = compensationRadialFrequency slot m := by
  fin_cases slot <;> simp [compensationRadialFrequencyNat, compensationRadialFrequency]

/-- Exact absolute row sums for the six stored entries. -/
def publishedCompensationRowSum (slot : Fin 6) (m : Fin 300) : ℚ :=
  ![publishedCompensationRowSumA11 m, publishedCompensationRowSumA12 m,
    publishedCompensationRowSumA13 m, publishedCompensationRowSumA22 m,
    publishedCompensationRowSumA23 m, publishedCompensationRowSumA33 m] slot

/-- Every exact row sum uses all 150 angular coefficients in its source row. -/
theorem publishedCompensation_row_sum (slot : Fin 6) (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient slot m l|) =
      publishedCompensationRowSum slot m := by
  fin_cases slot
  · exact publishedCompensation_row_sum_A11 m
  · exact publishedCompensation_row_sum_A12 m
  · exact publishedCompensation_row_sum_A13 m
  · exact publishedCompensation_row_sum_A22 m
  · exact publishedCompensation_row_sum_A23 m
  · exact publishedCompensation_row_sum_A33 m

/-- Casting exact rational row sums preserves the continuum frequency-moment budget. -/
theorem publishedCompensation_radialDerivativeBudget_eq (slot : Fin 6) (k : ℕ) :
    publishedCompensation.radialDerivativeBudget slot k =
      ((∑ m : Fin 300, publishedCompensationRowSum slot m *
        (compensationRadialFrequencyNat slot m : ℚ) ^ k : ℚ) : ℝ) := by
  have hrow (m : Fin 300) :
      (∑ l : Fin 150, |publishedCompensation.coefficient slot m l|) =
        (publishedCompensationRowSum slot m : ℝ) := by
    change (∑ l : Fin 150, |(publishedCompensationCoefficient slot m l : ℝ)|) = _
    exact_mod_cast publishedCompensation_row_sum slot m
  unfold CompensationCoefficients.radialDerivativeBudget
  simp_rw [← Finset.sum_mul, hrow]
  push_cast
  simp only [cast_compensationRadialFrequencyNat]

end NavierStokes.SpectralProfile
