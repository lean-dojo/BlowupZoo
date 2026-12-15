module

public import BoussinesqBlowup.Boundary.Blowup.TangentObservation
public import BoussinesqBlowup.Boundary.Blowup.Physical
public import BoussinesqBlowup.Boundary.FiniteRank.UniformObservation

/-!
# A fixed interior witness for the planar blowup

## Motivation
Must the frozen vorticity be larger than the global stability error at a specified point?

## The idea
Near the origin the perturbation is uniformly quadratic, but the profile is linear along the
interior diagonal with nonzero slope. One point sufficiently near the origin therefore works for
all times, even if the global error exceeds the profile value at that particular point.

## Main results
* `IsFiniteRankSplit.hasVorticityFloor` (family): a fixed positive lower bound along the history.

## Relations
Uses `FrozenProfile.Spec.exists_vorticity_observation` and
`IsFiniteRankSplit.exists_uniform_vorticity_collar` for the observation used in reconstruction.

## What stays open
The argument gives no certified numerical lower bound for the height at a prescribed radius.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter PDE IncompressibleFlow
open scoped Topology

/-- The actual finite-rank evolution has a common positive vorticity observation for all times.
Only the nonzero normalization jet, not a stored height, is needed to detect blowup. -/
theorem IsFiniteRankSplit.hasVorticityFloor {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (spec : P.Spec) (cert : Certificates P D B) {sol : VorticityStreamFields}
    {part : ℝ → PerturbationState} (split : IsFiniteRankSplit P D (perturbation P sol) part)
    {rate : ℝ → ℝ} (near : ∀ t ≥ 0, StaysNearProfile P sol rate t)
    (energy : ∀ t ≥ 0, energy₄ (part t) (perturbation P sol t) < ENNReal.ofReal energyThreshold) :
    HasVorticityFloor sol := by
  have observe (t : ℝ) (ht : 0 ≤ t) (x : ℝ^2) (hx : x ∈ quadrant) :
      |(perturbation P sol t).omega x| ≤ 200 * energyThreshold := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) energyThreshold_pos.le)).mp
    rw [← Real.eNorm_eq_ofReal_abs]
    exact (le_iSup₂ (f := fun y (_ : y ∈ upperHalfPlane) ↦ ‖(perturbation P sol t).omega y‖ₑ)
      x hx.2).trans (near t ht).vorticity_lt.le
  obtain ⟨cost, _, collar⟩ := split.exists_uniform_vorticity_collar cert observe energy
  obtain ⟨point, inside, _, lower, pos, witness⟩ := spec.exists_interior_vorticity_floor
    (fields := fun t : Ici (0 : ℝ) ↦ fun x ↦ sol.vorticity x t) zero_lt_one (by
      filter_upwards [collar] with x hx using fun t ↦ hx t t.property)
  exact hasVorticityFloor_of_point inside pos fun t ht ↦ witness (⟨t, ht⟩ : Ici (0 : ℝ))

end Boussinesq.BoundaryBlowup
