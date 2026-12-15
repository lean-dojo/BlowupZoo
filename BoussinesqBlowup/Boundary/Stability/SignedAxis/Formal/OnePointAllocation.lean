module

public import BoussinesqBlowup.Boundary.Interfaces.OnePointObservation
public import BoussinesqBlowup.Boundary.Stability.OnePointDampingFloor
public import BoussinesqBlowup.Boundary.Stability.GrowingWeights

/-!
# Uniform off-diagonal control from the physical one-point rows

## Motivation
Does the signed test in each weight also give the qualitative forcing cap in (A.11)?

## The idea
H1 bounds both numerical velocity quotients and the reaction. The explicit logarithmic slopes
then bound the adverse part of the damping. At a fixed weight the forcing coefficient is a
positive constant; finally there are only finitely many weights.

## Main results
* `SupWeight.exists_forcing_cap` (all profiles satisfying H1): one bound on all tested points.

## Relations
Uses `FrozenProfile.Spec.exists_dampingCoefficient_transport_cap` and
`WeightedAllowance.forcing_le`.

## What stays open
This qualitative bound does not verify a signed test at the authors' rounded parameters.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup.SupWeight

/-- Each of the seven forcing coefficients is a positive constant, including on the axis row. -/
theorem forcingScale_pos (w : SupWeight) : 0 < w.forcingScale := by
  cases w with
  | decay i => exact zero_lt_one
  | grow i => exact growScale_pos i
  | axis => exact div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num [holderCoupling])

/-- The common forcing cap requires no numerical bound on a table entry, even when the box is
empty. Only the certified scope of the one-point tests is used. -/
theorem exists_forcing_cap {P : FrozenProfile} (spec : P.Spec) (br : ResidualBudget)
    (bf : ForcingBudget) (table : StabilityTables) (rate : ℝ) (scope : Set (ℝ^2))
    (inside : scope ⊆ quadrant) (paid : ∀ w : SupWeight, ∀ x ∈ scope, w.margin P br bf rate x) :
    ∃ cap : ℝ, ∀ w : SupWeight, ∀ x ∈ scope,
      (w.observation P br bf table x).forcing energyThreshold w.forcingScale rate ≤ cap := by
  obtain ⟨speed, reaction, pos, _, bound⟩ := spec.exists_dampingCoefficient_transport_cap
  let slope : SupWeight → Fin 2 → ℝ
    | .decay i | .grow i => decaySlope i
    | .axis => axisSlope
  let height (w : SupWeight) := speed * slope w 0 + speed * slope w 1 + reaction
  let ceiling (w : SupWeight) := (height w - rate) * energyThreshold / w.forcingScale
  obtain ⟨cap, hcap⟩ := (Set.finite_range ceiling).bddAbove
  refine ⟨cap, fun w x hx ↦ ?_⟩
  have hs : weightTransportBound (fun _ ↦ speed) w.weight x ≤
      speed * slope w 0 + speed * slope w 1 := by
    cases w with
    | decay i => exact weightTransportBound_decayWeight_le i (fun _ ↦ pos) (inside hx)
    | grow i => exact weightTransportBound_growWeight_le i (fun _ ↦ pos) (inside hx)
    | axis => exact weightTransportBound_axisWeight_le (fun _ ↦ pos) (inside hx)
  have bd := (bound w.component w.weight x (inside hx)).trans (add_le_add hs (le_refl reaction))
  exact ((w.observation P br bf table x).forcing_le energyThreshold w.forcingScale rate
    energyThreshold_pos.le w.forcingScale_pos (paid w x hx) (abs_le.mp bd).1).trans
      (hcap (Set.mem_range_self (f := ceiling) w))

end Boussinesq.BoundaryBlowup.SupWeight
