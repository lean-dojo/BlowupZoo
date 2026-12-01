/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.SpectralReconstruction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Physical radial balance of the reconstructed candidate

The radial compactification and the factor `cos β` transfer the exact
coefficient overwrite to the physical relation `r F' + 2F + μG = 0`.
No radial differentiation identity is assumed from the numerical source.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

/-- Physical radial evaluation of a compactified finite sine expansion. -/
def physicalRadialMode {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (r : ℝ) : ℝ :=
  let β := Real.arctan (r / scale)
  Real.cos β * oddSineEvaluation M β c

/-- The physical polar radial coefficient after its exact overwrite. -/
def physicalPolarMode {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  physicalRadialMode scale (polarCoefficients c l) r

/-- Differentiation of the physical finite sine expansion through the radial compactification. -/
theorem hasDerivAt_physicalRadialMode {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (r : ℝ) :
    HasDerivAt (physicalRadialMode scale c)
      ((-Real.sin (Real.arctan (r / scale)) * oddSineEvaluation M
          (Real.arctan (r / scale)) c + Real.cos (Real.arctan (r / scale)) *
            deriv (fun β ↦ oddSineEvaluation M β c) (Real.arctan (r / scale))) *
        ((1 / scale) / (1 + (r / scale) ^ 2))) r := by
  have hβ := ((hasDerivAt_id r).div_const scale).arctan
  have hf := (hasDerivAt_oddSineEvaluation M c (Real.arctan (r / scale))).comp r hβ
  have hd := hβ.cos.mul hf
  convert hd using 1
  · ext t
    rfl
  · rw [(hasDerivAt_oddSineEvaluation M c (Real.arctan (r / scale))).deriv]
    simp only [id_eq, Function.comp_def]
    ring

/-- The physical radial drift becomes `sin β cos β` after compactification. -/
theorem physical_radius_mul_compactification_derivative (scale r : ℝ) :
    r * ((1 / scale) / (1 + (r / scale) ^ 2)) =
      Real.sin (Real.arctan (r / scale)) * Real.cos (Real.arctan (r / scale)) := by
  have hcos : Real.cos (Real.arctan (r / scale)) ≠ 0 :=
    (Real.cos_arctan_pos _).ne'
  have hsin : Real.sin (Real.arctan (r / scale)) =
      (r / scale) * Real.cos (Real.arctan (r / scale)) := by
    have h := Real.tan_arctan (r / scale)
    rw [Real.tan_eq_sin_div_cos] at h
    exact (div_eq_iff hcos).mp h
  calc
    _ = (r / scale) * (1 / (1 + (r / scale) ^ 2)) := by ring
    _ = (r / scale) * Real.cos (Real.arctan (r / scale)) ^ 2 := by
      rw [Real.cos_sq_arctan]
    _ = _ := by rw [hsin]; ring

/-- The exact coefficient overwrite gives zero physical radial divergence balance. -/
theorem physicalRadialMode_balance {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (l : ℕ) (r : ℝ) :
    r * deriv (physicalRadialMode scale c) r + 2 * physicalRadialMode scale c r +
      evenAngularEigenvalue l * physicalPolarMode scale c l r = 0 := by
  let β := Real.arctan (r / scale)
  let δ := (1 / scale) / (1 + (r / scale) ^ 2)
  let f := fun t ↦ oddSineEvaluation M t c
  let g := oddSineEvaluation (M + 1) β (polarCoefficients c l)
  have hδ : r * δ = Real.sin β * Real.cos β :=
    physical_radius_mul_compactification_derivative scale r
  have hsq : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq β]
  rw [(hasDerivAt_physicalRadialMode scale c r).deriv]
  change r * ((-Real.sin β * f β + Real.cos β * deriv f β) * δ) +
    2 * (Real.cos β * f β) + evenAngularEigenvalue l * (Real.cos β * g) = 0
  have heq : r * ((-Real.sin β * f β + Real.cos β * deriv f β) * δ) +
      2 * (Real.cos β * f β) + evenAngularEigenvalue l * (Real.cos β * g) =
      Real.cos β * (radialDivergence f β + evenAngularEigenvalue l * g) := by
    rw [show r * ((-Real.sin β * f β + Real.cos β * deriv f β) * δ) =
      (r * δ) * (-Real.sin β * f β + Real.cos β * deriv f β) by ring, hδ]
    unfold radialDivergence
    rw [Real.sin_two_mul, Real.cos_two_mul]
    nlinarith only [congrArg (fun s ↦ s * Real.cos β * f β) hsq]
  rw [heq]
  exact mul_eq_zero_of_right _ (modal_divergence_eq_zero c l β)

end NavierStokes.SpectralProfile
