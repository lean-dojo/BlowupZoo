/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.Candidate
public import NavierStokes.Nonuniqueness.Profile.RadialPhysical

/-!
# Physical radial balance of the odd eigenfunction candidate

The actual mixed radial basis is transported through `β = arctan(r/scale)`.
The exact coefficient overwrite gives `r F' + 2F + μG = 0` for each odd degree.
The first radial and polar values at zero are opposite; they need not vanish.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

/-- Physical evaluation of the source's column-dependent compactified radial basis. -/
def physicalRadialMode {M : ℕ} (scale : ℝ) (l : ℕ) (c : Fin M → ℝ) (r : ℝ) : ℝ :=
  let β := Real.arctan (r / scale)
  Real.cos β * radialEvaluation M l β c

/-- Physical polar coefficient with its exact source overwrite. -/
def physicalPolarMode {M L : ℕ} (scale : ℝ) (c : Fin M → ℝ) (l : Fin L) (r : ℝ) : ℝ :=
  physicalRadialMode scale l (polarCoefficients c l) r

/-- Differentiation includes the actual mixed basis and compactification multiplier. -/
theorem hasDerivAt_physicalRadialMode {M : ℕ} (scale : ℝ) (l : ℕ)
    (c : Fin M → ℝ) (r : ℝ) :
    HasDerivAt (physicalRadialMode scale l c)
      ((-Real.sin (Real.arctan (r / scale)) * radialEvaluation M l
          (Real.arctan (r / scale)) c + Real.cos (Real.arctan (r / scale)) *
            deriv (fun β ↦ radialEvaluation M l β c) (Real.arctan (r / scale))) *
        ((1 / scale) / (1 + (r / scale) ^ 2))) r := by
  have hβ := ((hasDerivAt_id r).div_const scale).arctan
  have hf := (hasDerivAt_radialEvaluation M l c (Real.arctan (r / scale))).comp r hβ
  have hd := hβ.cos.mul hf
  convert hd using 1
  · ext t
    rfl
  · rw [(hasDerivAt_radialEvaluation M l c (Real.arctan (r / scale))).deriv]
    simp only [id_eq, Function.comp_def]
    ring

/-- The physical radial balance with a polar factor `cos β · g` is the compactification
factor times the compactified balance, for either radial branch and any eigenvalue. -/
theorem physicalRadialMode_balance_eq {M : ℕ} (scale : ℝ) (l : ℕ) (c : Fin M → ℝ)
    (μ g r : ℝ) :
    r * deriv (physicalRadialMode scale l c) r + 2 * physicalRadialMode scale l c r +
        μ * (Real.cos (Real.arctan (r / scale)) * g) =
      Real.cos (Real.arctan (r / scale)) *
        (radialDivergence (fun t ↦ radialEvaluation M l t c) (Real.arctan (r / scale)) +
          μ * g) := by
  let β := Real.arctan (r / scale)
  let δ := (1 / scale) / (1 + (r / scale) ^ 2)
  let f := fun t ↦ radialEvaluation M l t c
  have hδ : r * δ = Real.sin β * Real.cos β :=
    physical_radius_mul_compactification_derivative scale r
  have hsq : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq β]
  rw [(hasDerivAt_physicalRadialMode scale l c r).deriv]
  change r * ((-Real.sin β * f β + Real.cos β * deriv f β) * δ) +
    2 * (Real.cos β * f β) + μ * (Real.cos β * g) =
      Real.cos β * (radialDivergence f β + μ * g)
  rw [show r * ((-Real.sin β * f β + Real.cos β * deriv f β) * δ) =
    (r * δ) * (-Real.sin β * f β + Real.cos β * deriv f β) by ring, hδ]
  unfold radialDivergence
  rw [Real.sin_two_mul, Real.cos_two_mul]
  nlinarith only [congrArg (fun s ↦ s * Real.cos β * f β) hsq]

/-- The physical spherical divergence balance follows from the exact odd overwrite. -/
theorem physicalRadialMode_balance {M L : ℕ} (scale : ℝ) (c : Fin M → ℝ)
    (l : Fin L) (r : ℝ) :
    r * deriv (physicalRadialMode scale l c) r + 2 * physicalRadialMode scale l c r +
      angularEigenvalue l * physicalPolarMode scale c l r = 0 := by
  rw [show physicalPolarMode scale c l r = Real.cos (Real.arctan (r / scale)) *
    radialEvaluation (M + 1) l (Real.arctan (r / scale)) (polarCoefficients c l) from rfl,
    physicalRadialMode_balance_eq]
  exact mul_eq_zero_of_right _ (modal_divergence_eq_zero c l _)

/-- The first physical radial branch retains its exact coefficient sum at zero. -/
theorem physicalRadialMode_zero {M : ℕ} (scale : ℝ) (l : ℕ) (c : Fin M → ℝ) :
    physicalRadialMode scale l c 0 = if l = 0 then ∑ m, c m else 0 := by
  simp [physicalRadialMode, radialEvaluation_zero]

/-- Every radial factor of the even sine branch vanishes at the origin. -/
theorem physicalRadialMode_zero_of_ne_zero {M : ℕ} (scale : ℝ) {l : ℕ} (hl : l ≠ 0)
    (c : Fin M → ℝ) : physicalRadialMode scale l c 0 = 0 := by
  simp [physicalRadialMode_zero, hl]

/-- The first overwritten physical polar value is the negative radial coefficient sum. -/
theorem physicalPolarMode_zero_first {M L : ℕ} (scale : ℝ) (c : Fin M → ℝ)
    (l : Fin L) (hl : l.val = 0) :
    physicalPolarMode scale c l 0 = -∑ m, c m := by
  simpa [physicalPolarMode, physicalRadialMode] using firstPolarEvaluation_zero c l hl

end NavierStokes.SpectralProfile.Eigenpair
