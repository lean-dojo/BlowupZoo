/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.ResidualGrams
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramFinal
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramFinalData
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramFrozen

/-!
# The residual certificate of the stored odd fields

The Gram enclosures of the zero family (`residualGrams`) with the final parameters of the route
(`Determinant.resFinalT`, `resFinalTp`, `resFinalDiag`, `resFinalErr`) as a
`Shifted.ResidualCertificate family` (**`residualCertificate`**), which passes its final checks
(`residualCertificate_checked`). Its kernel is the residual kernel of the route, so its subtracted
tables are the stored tables `storedP residualKernel`, and the frozen fields and their tables are
`-(4π)^(-1/2)` times the stored ones, so the residual Gram enclosure of a family encloses the
residuals of the frozen fields less their tables within `22³ (finalErr a b + gramRad / 2^80)` of
`22³ gramCenter a b / 2^80` (**`frozenResidualGram_enclosure`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted.Zero

open MeasureTheory FiniteRank
open Determinant (frozenP oddTableField oddTableField_smul gramRad resFinalT resFinalTp
  resFinalDiag resFinalErr residualKernel storedP)
open scoped RealInnerProductSpace

set_option linter.missingDocs true

/-- **The residual certificate of the stored odd fields.** -/
def residualCertificate : ResidualCertificate family :=
  { residualGrams with
    tLits := resFinalT
    tpLits := resFinalTp
    diagLits := resFinalDiag
    errLits := resFinalErr }

/-- The final parameters pass their rational checks. -/
theorem residualCertificate_checked : residualCertificate.Checked :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **The residual Gram enclosure of the frozen odd fields less their tables.** -/
theorem frozenResidualGram_enclosure {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    |(∫ x, ⟪(frozenOddFields ⟨a, by omega⟩).linearizedPressureResidual
          SpectralProfile.refinedCandidate 0 (-1) x - oddTableField 22 (frozenP a) x,
        (frozenOddFields ⟨b, hb⟩).linearizedPressureResidual
          SpectralProfile.refinedCandidate 0 (-1) x - oddTableField 22 (frozenP b) x⟫) -
        22 ^ 3 * ((gramCenter residualGrams a b : ℝ) / 2 ^ 80)| ≤
      22 ^ 3 * ((finalErr residualCertificate a b : ℝ) + (gramRad : ℝ) / 2 ^ 80) := by
  have ha : a < 25 := by omega
  have h := residualGram_enclosure residualCertificate residualCertificate_checked hab hb
  rw [show residualCertificate.kernel = residualKernel from rfl] at h
  set c : ℝ := -Ball.eigenvectorNormalization
  have hc2 : c ^ 2 = 1 / (4 * Real.pi) := by
    rw [neg_sq, Ball.eigenvectorNormalization_sq, one_div]
  have hres : ∀ (j : ℕ) (hj : j < 25), (frozenOddFields ⟨j, hj⟩).linearizedPressureResidual
      SpectralProfile.refinedCandidate 0 (-1) = c • (family.fieldN j).linearizedPressureResidual
        SpectralProfile.refinedCandidate 0 (-1) := by
    intro j hj
    rw [linearizedPressureResidual_frozenOddFields, family.fieldN_eq hj,
      show family.field = storedOddField from rfl]
  have htab : ∀ j, oddTableField 22 (frozenP j) =
      c • oddTableField 22 (fun k ↦ storedP residualKernel j k) := by
    intro j
    exact oddTableField_smul 22 c (fun k ↦ storedP residualKernel j k)
  have hsa := family.fieldN_scale a
  have hsb := family.fieldN_scale b
  rw [hsa, hsb] at h
  have e : (∫ x, ⟪(frozenOddFields ⟨a, by omega⟩).linearizedPressureResidual
          SpectralProfile.refinedCandidate 0 (-1) x - oddTableField 22 (frozenP a) x,
        (frozenOddFields ⟨b, hb⟩).linearizedPressureResidual
          SpectralProfile.refinedCandidate 0 (-1) x - oddTableField 22 (frozenP b) x⟫) =
      c ^ 2 * ∫ x, ⟪(family.fieldN a).linearizedPressureResidual SpectralProfile.refinedCandidate 0
          (-1) x - oddTableField 22 (fun k ↦ storedP residualKernel a k) x,
        (family.fieldN b).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField 22 (fun k ↦ storedP residualKernel b k) x⟫ := by
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [hres a ha, hres b hb, htab a, htab b]
    simp only [Pi.smul_apply, ← smul_sub, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [e, hc2]
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have e2 : 1 / (4 * Real.pi) * (∫ x, ⟪(family.fieldN a).linearizedPressureResidual
        SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField 22 (fun k ↦ storedP residualKernel a k) x,
      (family.fieldN b).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
        oddTableField 22 (fun k ↦ storedP residualKernel b k) x⟫) -
        22 ^ 3 * ((gramCenter residualGrams a b : ℝ) / 2 ^ 80) =
      1 / (4 * Real.pi) * ((∫ x, ⟪(family.fieldN a).linearizedPressureResidual
        SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField 22 (fun k ↦ storedP residualKernel a k) x,
      (family.fieldN b).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
        oddTableField 22 (fun k ↦ storedP residualKernel b k) x⟫) -
        4 * Real.pi * 22 ^ 3 * ((gramCenter residualGrams a b : ℝ) / 2 ^ 80)) := by
    field_simp
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi))]
  calc _ ≤ 1 / (4 * Real.pi) * (4 * Real.pi * 22 ^ 3 *
        ((finalErr residualCertificate a b : ℝ) + (gramRad : ℝ) / 2 ^ 80)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

end NavierStokes.Nonuniqueness.Shifted.Zero
