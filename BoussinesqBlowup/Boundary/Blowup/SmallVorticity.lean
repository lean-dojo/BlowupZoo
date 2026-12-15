module

public import BoussinesqBlowup.Boundary.Blowup.EnergyBound
import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets

/-!
# A pure-vorticity small state

## Motivation
When does one scalar jet suffice for the three-component energy estimate?

## The idea
The two zero temperature components have zero jets. The only remaining scalar
condition is the physical mixed jet of the vorticity.

## Main results
* `IsSmallJet.pureVorticity` (all): assemble the state without enlarging its price.

## Relations
Supplies `energy₄_le_of_isSmallState` and the continuity proof for the velocity functionals.

## What stays open
The scalar jet bound and its mixed limit must still be proved.
-/

public section

open PDE
namespace Boussinesq.BoundaryBlowup

/-- Attach zero temperature components to a vorticity with a small weighted jet and zero
mixed limit. The existing small-state energy estimate then uses the same price. -/
theorem IsSmallJet.pureVorticity {g : ℝ^2 → ℝ} {δ : ℝ} (h : IsSmallJet (1 / 4) δ g)
    (hmixed : mixedDerivAtOrigin g = 0) : IsSmallState δ ⟨g, 0, 0⟩ := by
  have hzero (b : ℝ) : IsSmallJet b δ (0 : ℝ^2 → ℝ) :=
    ⟨differentiableOn_const 0, fun _ _ _ ↦ rfl, fun x _ ↦ by simpa using h.nonneg⟩
  refine ⟨fun j ↦ ?_, ?_, hmixed⟩
  · fin_cases j
    · exact h
    · exact hzero _
    · exact hzero _
  · change originLimit (∂[0] (∂[1] (0 : ℝ^2 → ℝ))) = 0
    have h0 : (∂[0] (∂[1] (0 : ℝ^2 → ℝ))) = fun _ ↦ 0 := by
      funext y
      change (∂[0] (fun z ↦ (∂[1] (fun _ : ℝ^2 ↦ (0 : ℝ))) z)) y = 0
      simp only [partialDeriv_const]
    rw [h0]
    exact originLimit_eq_of_tendsto tendsto_const_nhds

end Boussinesq.BoundaryBlowup
