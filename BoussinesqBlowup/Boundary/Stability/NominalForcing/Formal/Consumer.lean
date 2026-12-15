module

public import Upstream.PDEAtlas.Analysis.Scalar.BalancedQuadratic
public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.History
import Mathlib.Tactic

/-!
# The two nominal observations of the finite-rank nonlinearity

## Motivation
Do two signed nominal tests bound the actual relaxed finite-rank forcing at the same point?

## The idea
Keep the profile error fixed, normalize the actual coefficient history and perturbation stream,
and price both signs. The range has no frozen part, so the observed polynomial has no constant.

## Main results
* `FrozenProfile.abs_modifiedNonlinearTerm_le_of_nominal_pair` (all): the actual relaxed
  observation costs no more than the squared radius times a common bound on both nominal signs.

## Relations
Uses `jetCorrectedVelocityTerm_on_ray`, `FiniteRankData.duhamelSum_scale_history`, and
`PDE.Analysis.norm_linear_quadratic_le_of_endpoints`.

## What stays open
A code receipt must bound both exact observations with the stated weights and correction.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Two prices at the opposite normalized prescribed histories imply the stated price at the
original Duhamel state and perturbation stream. The frozen profile is the same at both signs. -/
theorem FrozenProfile.abs_modifiedNonlinearTerm_le_of_nominal_pair (profile : FrozenProfile)
    (data : FiniteRankData) (history : data.Mode → ℝ → ℝ) (time : ℝ) (stream : ℝ^2 → ℝ)
    (regular : ContDiffOn ℝ 2 stream {y | 0 ≤ y 1})
    (smooth : ∀ j, ContDiffOn ℝ 2 ((data.duhamelSum history time).component j) {y | 0 ≤ y 1})
    (component : Fin 3) (point : ℝ^2) (weight : ℝ) {radius price : ℝ} (large : 1 ≤ radius)
    (nominal : ∀ factor ∈ ({radius⁻¹, -radius⁻¹} : Set ℝ),
      |weight * (profile.modifiedNonlinearTerm
        (data.duhamelSum (fun m r ↦ factor * history m r) time) (factor • stream)).component
          component point| ≤ price) :
    |weight * (profile.modifiedNonlinearTerm (data.duhamelSum history time) stream).component
      component point| ≤ radius ^ 2 * price := by
  let obs (factor : ℝ) := weight * (profile.modifiedNonlinearTerm
    (data.duhamelSum (fun m r ↦ factor * history m r) time) (factor • stream)).component
      component point
  let range := data.duhamelSum history time
  let odd := weight * (jetCorrectedVelocityTerm (streamVelocity profile.poissonErrorStream)
    (streamStrain profile.poissonErrorStream) range).component component point
  let even := weight * (jetCorrectedVelocityTerm (streamVelocity stream) (streamStrain stream)
    range).component component point
  have formula (factor : ℝ) : obs factor = factor * odd + factor ^ 2 * even := by
    obtain ⟨velocity, strain⟩ := streamVelocity_strain_scale_history stream regular factor
    dsimp only [obs]
    rw [data.duhamelSum_scale_history]
    change weight * (jetCorrectedVelocityTerm _ _ (factor • range)).component component point = _
    rw [modifiedVelocity, modifiedStrain, velocity, strain, add_comm (factor • _),
      add_comm (factor * _), jetCorrectedVelocityTerm_on_ray _ _ _ _ _ _ smooth]
    dsimp only [odd, even]
    ring
  have pos : |obs radius⁻¹| ≤ price := nominal _ (by simp)
  have neg : |obs (-radius⁻¹)| ≤ price := nominal _ (by simp)
  rw [formula] at pos neg
  have bound := PDE.Analysis.norm_linear_quadratic_le_of_endpoints
    (radius⁻¹ * odd) (radius⁻¹ ^ 2 * even) large (by simpa using pos) (by simpa using neg)
  have nonzero : radius ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one large)
  have cancel : radius * (radius⁻¹ * odd) + radius ^ 2 * (radius⁻¹ ^ 2 * even) = odd + even := by
    field_simp
  simp only [Real.norm_eq_abs, smul_eq_mul, cancel] at bound
  have actual := formula 1
  simp only [obs, one_mul, one_smul, one_pow] at actual
  rwa [actual]

end Boussinesq.BoundaryBlowup
