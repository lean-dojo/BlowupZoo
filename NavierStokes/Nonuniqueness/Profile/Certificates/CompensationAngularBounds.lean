/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularMoments
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRadialBounds

/-!
# Continuum compensation cell bounds from exact angular moments

All 24 mixed angular second moments are identified with their continuum budgets.
Together with the exact radial moments, they give explicit bilinear interpolation
remainders for derivative orders zero through three on every closed spectral cell.
Vertex enclosures are separate obligations; these remainder bounds do not establish
the published cancellation-sensitive derivative endpoints.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open scoped BigOperators
open PDE.Analysis.Approximation

/-- Casting the weighted source rows preserves the actual angular derivative budget. -/
theorem publishedCompensation_angularSecondDerivativeBudget_eq (slot : Fin 6) (k : ℕ) :
    publishedCompensation.angularSecondDerivativeBudget slot k =
      ((∑ m : Fin 300, publishedCompensationAngularRowSum slot m *
        (compensationRadialFrequencyNat slot m : ℚ) ^ k : ℚ) : ℝ) := by
  have hrow (m : Fin 300) :
      (∑ l : Fin 150, |publishedCompensation.coefficient slot m l| *
        compensationAngularFrequency slot l ^ 2) =
          (publishedCompensationAngularRowSum slot m : ℝ) := by
    change (∑ l : Fin 150, |(publishedCompensationCoefficient slot m l : ℝ)| *
      compensationAngularFrequency slot l ^ 2) = _
    simp_rw [← cast_compensationAngularFrequencyNat]
    exact_mod_cast publishedCompensation_angular_row_sum slot m
  have hswap (m : Fin 300) (l : Fin 150) :
      |publishedCompensation.coefficient slot m l| * compensationRadialFrequency slot m ^ k *
        compensationAngularFrequency slot l ^ 2 =
      (|publishedCompensation.coefficient slot m l| *
        compensationAngularFrequency slot l ^ 2) * compensationRadialFrequency slot m ^ k := by
    ring
  unfold CompensationCoefficients.angularSecondDerivativeBudget
  simp_rw [hswap, ← Finset.sum_mul, hrow]
  push_cast
  simp only [cast_compensationRadialFrequencyNat]

/-- The 24 exact rational moments are the actual continuum mixed derivative budgets. -/
theorem publishedCompensation_angularSecondDerivativeBudget_eq_moment
    (order : Fin 4) (slot : Fin 6) :
    publishedCompensation.angularSecondDerivativeBudget slot order.val =
      (publishedCompensationAngularMoment order slot : ℝ) := by
  rw [publishedCompensation_angularSecondDerivativeBudget_eq,
    publishedCompensation_angular_moment_eq]

/-- Exact mixed moments are nonnegative because all their summands are absolute budgets. -/
theorem publishedCompensation_angularMoment_nonneg (order : Fin 4) (slot : Fin 6) :
    0 ≤ publishedCompensationAngularMoment order slot := by
  have h : 0 ≤ (publishedCompensationAngularMoment order slot : ℝ) := by
    rw [← publishedCompensation_angularSecondDerivativeBudget_eq_moment]
    exact publishedCompensation.angularSecondDerivativeBudget_nonneg slot order.val
  exact Rat.cast_nonneg.mp h

/-- The exact pure moments give a sharp bilinear remainder on every spectral cell. -/
theorem abs_publishedCompensation_radialDerivative_sub_bilinearInterpolant_le_moments
    (order : Fin 4) (slot : Fin 6) {a b c d t θ : ℝ}
    (hab : a < b) (hcd : c < d) (ht : t ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) :
    |iteratedDeriv order.val (fun r ↦ publishedCompensation.normalizedEntry slot r θ) t -
      bilinearInterpolant (publishedCompensation.radialAngularDerivative slot order.val 0)
        a b c d t θ| ≤
      (publishedCompensationRadialMoment ⟨order.val + 2, by omega⟩ slot : ℝ) *
        (b - a) ^ 2 / 8 +
      (publishedCompensationAngularMoment order slot : ℝ) * (d - c) ^ 2 / 8 := by
  have h := publishedCompensation.abs_radialDerivative_sub_bilinearInterpolant_le
    slot order.val hab hcd ht hθ
  rw [publishedCompensation_angularSecondDerivativeBudget_eq_moment] at h
  rw [publishedCompensation_radialDerivativeBudget_eq_moment
    ⟨order.val + 2, by omega⟩ slot] at h
  exact h

end NavierStokes.SpectralProfile
