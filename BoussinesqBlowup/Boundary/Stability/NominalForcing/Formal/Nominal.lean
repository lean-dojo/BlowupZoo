module

public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.Consumer
public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.Domain
import Mathlib.Tactic

/-!
# Spending a uniform nominal price on the relaxed history

## Motivation
Can the original nonlinear observation be paid without presupposing a relaxed certificate?

## The idea
Feed the two contracted splits to a receipt defined only on the nominal domain. They belong
to that domain by contraction, and the exact weighted observation costs at most the squared radius.

## Main results
* `FrozenProfile.abs_modifiedNonlinearTerm_le_of_nominal_tests` (all): a nominal price suffices.

## Relations
Uses `nominalStream_of_scaledHistory`, `energy₄_smul_le_of_abs_le_one`, and the physical pair bound.

## What stays open
Identifying the exact nominal price with the code and its weighted stream corrections.
-/

@[expose] public noncomputable section

open Set

namespace Boussinesq.BoundaryBlowup

private theorem nominalSign {radius factor : ℝ} (large : 1 ≤ radius)
    (member : factor ∈ ({radius⁻¹, -radius⁻¹} : Set ℝ)) :
    |factor| ≤ 1 ∧ |factor| * radius ≤ 1 := by
  have pos : 0 < radius := zero_lt_one.trans_le large
  have eq : |factor| = radius⁻¹ := by
    rcases Set.mem_insert_iff.mp member with eq | eq
    · simp [eq, abs_of_pos pos]
    · simp [Set.mem_singleton_iff.mp eq, abs_of_pos pos]
  rw [eq]
  exact ⟨inv_le_one_of_one_le₀ large, (inv_mul_cancel₀ pos.ne').le⟩

/-- The unrelaxed domain is that of the nonlinear table consumer: independent continuous
coefficients, bounded energy, and consistent streams. A uniform price on that domain suffices
for the physical relaxed term. No old nonlinear table or certificate bundle is a premise. -/
theorem FrozenProfile.abs_modifiedNonlinearTerm_le_of_nominal_tests (profile : FrozenProfile)
    (data : FiniteRankData) (caps : data.Mode → ℝ) (nonneg : ∀ m, 0 ≤ caps m)
    (history : data.Mode → ℝ → ℝ) {time : ℝ}
    (continuous : ∀ m, ContinuousOn (history m) (Icc 0 time))
    {radius : ℝ} (large : 1 ≤ radius)
    (bounded : ∀ m, ∀ r ∈ Icc 0 time, |history m r| ≤ radius * caps m)
    (rest total : PerturbationState) (part full : ℝ^2 → ℝ)
    (energy : energy₄ rest total ≤ ENNReal.ofReal energyThreshold)
    (eta : IsSmoothToBoundary 2 total.eta) (omega : IsSmoothToBoundary 2 total.omega)
    (odd : IsTangentiallyOdd rest.omega) (stream : IsHalfPlaneStream rest.omega part)
    (split : ∀ y, full y = part y + (∑ m, streamDuhamel (history m) (data.solutionStream m) time) y)
    (strain : streamStrain full = strainAtOrigin total.omega)
    (regular : ContDiffOn ℝ 2 full {y | 0 ≤ y 1})
    (smooth : ∀ j, ContDiffOn ℝ 2 ((data.duhamelSum history time).component j) {y | 0 ≤ y 1})
    (component : Fin 3) (point : ℝ^2) (weight price : ℝ)
    (nominal : ∀ (coeff : data.Mode → ℝ → ℝ) (rem whole : PerturbationState) (first both : ℝ^2 → ℝ),
      (∀ m, ContinuousOn (coeff m) (Icc 0 time)) → (∀ m, ∀ r ∈ Icc 0 time, |coeff m r| ≤ caps m) →
      energy₄ rem whole ≤ ENNReal.ofReal energyThreshold → IsTangentiallyOdd rem.omega →
      IsHalfPlaneStream rem.omega first →
      (∀ y, both y = first y + (∑ m, streamDuhamel (coeff m) (data.solutionStream m) time) y) →
      streamStrain both = strainAtOrigin whole.omega →
      |weight * (profile.modifiedNonlinearTerm (data.duhamelSum coeff time) both).component
        component point| ≤ price) :
    |weight * (profile.modifiedNonlinearTerm (data.duhamelSum history time) full).component
      component point| ≤ radius ^ 2 * price := by
  apply profile.abs_modifiedNonlinearTerm_le_of_nominal_pair data history time full regular smooth
    component point weight large
  intro factor member
  obtain ⟨small, budget⟩ := nominalSign large member
  obtain ⟨parity, first, recon, rate⟩ := nominalStream_of_scaledHistory data history time factor
    rest total part full odd stream split regular strain
  exact nominal _ (factor • rest) (factor • total) _ _
    (fun m ↦ continuousOn_const.mul (continuous m))
    (nominalCoefficient_of_scaledHistory history caps budget nonneg bounded)
    ((energy₄_smul_le_of_abs_le_one rest total eta omega small).trans energy) parity first recon
    rate

end Boussinesq.BoundaryBlowup
