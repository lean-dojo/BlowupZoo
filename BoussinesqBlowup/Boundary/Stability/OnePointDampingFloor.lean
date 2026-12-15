module

public import BoussinesqBlowup.Boundary.Stability.ProfileTransportBounds
public import BoussinesqBlowup.Boundary.Stability.WeightedForcing
public import BoussinesqBlowup.Boundary.Stability.FarFieldWeights

/-!
# A qualitative floor for the one-point damping

## Motivation
Can a signed one-point stability margin control its forcing without a second numerical cap?

## The idea
The two components of the transport are bounded by constants times their own coordinates.
The logarithmic derivative of the weight therefore costs only its two coordinate slopes.
The reaction adds a bounded velocity derivative and a constant rate.

## Main results
* `FrozenProfile.Spec.exists_dampingCoefficient_transport_cap` (all): a bound independent
  of the component and point; the choice of scalar weight enters only through its slopes.

## Relations
`abs_weightTransport_le` supplies the transport estimate. The decay, axis and growth bounds in
`FarFieldWeights` give constant right sides for the three one-point weights.

## What stays open
A finite damping floor is not the signed numerical stability margin.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.FrozenProfile.Spec

/-- A single speed bound and reaction bound cover all scalar weights and components. A signed
margin hence bounds the unscaled forcing whenever the weight has bounded coordinate slopes. -/
theorem exists_dampingCoefficient_transport_cap {P : FrozenProfile} (spec : P.Spec) :
    ∃ speed reaction : ℝ, 0 ≤ speed ∧ 0 ≤ reaction ∧ ∀ component weight point,
      point ∈ quadrant → |P.dampingCoefficient component weight point| ≤
        weightTransportBound (fun _ ↦ speed) weight point + reaction := by
  obtain ⟨speed, hspeed, transport⟩ := spec.exists_numericalTransport_bounds
  obtain ⟨cap, hcap, gradient⟩ := spec.exists_abs_numericalVelocityDeriv_le
  refine ⟨speed, 2 * |P.numericalVorticityRate| + cap, hspeed, by positivity, ?_⟩
  intro component weight point hp
  obtain ⟨_, ⟨horizontal, vertical⟩, _⟩ := transport point hp
  have quotient {value coord : ℝ} (pos : 0 < coord) (bound : |value| ≤ speed * coord) :
      |value / coord| ≤ speed := by rwa [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  have ht := abs_weightTransport_le (ρ := weight) (r := fun _ ↦ speed) hp
    ⟨quotient hp.1 horizontal, quotient hp.2 vertical⟩
  have hg := ((gradient 0 0).1 point hp.2).trans (mul_le_of_le_one_right hcap
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg point])
      (by linarith [spec.farFieldExponent_mem.2])))
  unfold FrozenProfile.dampingCoefficient
  rw [PDE.advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans (add_le_add ht ?_)
  fin_cases component <;> simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] <;>
    rw [abs_le] <;> constructor <;>
    linarith [le_abs_self P.numericalVorticityRate, neg_le_abs P.numericalVorticityRate,
      (abs_le.mp hg).1, (abs_le.mp hg).2]

end Boussinesq.BoundaryBlowup.FrozenProfile.Spec
