module

public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Analysis.EnergyControl
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# What the directional cubic jet pays in the vorticity norms

## Motivation
Does the singular horizontal factor in the printed weight survive a bound near the origin?

## The idea
Keep the vanishing horizontal coordinate until it cancels the singular weight; only
then bound it by the radius. Each remaining radial exponent is nonnegative.

## Main results
* `vorticityWeight_le_of_axisJet` (all): costs for both the decaying and growing weights.

## Relations
Uses `decayWeight_zero_expand` and `growWeight_zero_eq`; the directional vanishing is
visible term by term in `PDE.Analysis.rectangular_cubic_jet`.

## What stays open
The bounds on the three actual derivative moments and the final budgets are separate.
-/

@[expose] public section

namespace Boussinesq.BoundaryBlowup

/-- After cancelling the horizontal jet, each monomial is bounded by its power of the outer
radius. -/
theorem axisJet_mul_power_le {u r R a b : ℝ} (hu : 0 < u) (hur : u ≤ r) (hrR : r ≤ R)
    (ha : 0 ≤ 1 + a) (hb : 0 ≤ (1 + a) + (2 + b)) :
    u * r ^ 2 * (u ^ a * r ^ b) ≤ R ^ ((1 + a) + (2 + b)) := by
  have hr := hu.trans_le hur
  calc u * r ^ 2 * (u ^ a * r ^ b) = (u * u ^ a) * (r ^ 2 * r ^ b) := by ring
    _ = u ^ (1 + a) * r ^ (2 + b) := by
      rw [Real.rpow_add hu, Real.rpow_add hr, Real.rpow_one, Real.rpow_two]
    _ ≤ r ^ (1 + a) * r ^ (2 + b) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu.le hur ha) (Real.rpow_nonneg hr.le _)
    _ ≤ _ := by rw [← Real.rpow_add hr]; exact Real.rpow_le_rpow hr.le hrR hb

/-- A directional cubic jet gives finite costs for both exact vorticity weights, uniformly
towards the wall. -/
theorem vorticityWeight_le_of_axisJet {value radius bound : ℝ} {x : ℝ^2} (hx : x ∈ quadrant)
    (hR : ‖x‖ ≤ radius) (hK : 0 ≤ bound) (hjet : |value| ≤ bound * (x 0 * ‖x‖ ^ 2)) :
    let price := radius ^ (1 / 10 : ℝ) + 3 / 5 * radius ^ 2 + 3 / 10 * radius ^ (17 / 6 : ℝ)
    |value| * decayWeight 0 x ≤ bound * price ∧
      |value| * growWeight 0 x ≤ bound * (price + radius ^ (49 / 16 : ℝ)) := by
  intro price
  have hu : 0 < x 0 := hx.1
  have hur := (le_abs_self (x 0)).trans (EuclideanSpace.abs_apply_le_norm x 0)
  have term := @axisJet_mul_power_le (x 0) ‖x‖ radius
  have lead := @term (-(1 / 2)) (-(12 / 5)) hu hur hR (by norm_num) (by norm_num)
  have middle := @term (-(1 / 2)) (-(1 / 2)) hu hur hR (by norm_num) (by norm_num)
  have tail := @term 0 (-(1 / 6)) hu hur hR (by norm_num) (by norm_num)
  have extra := @term 0 (1 / 16) hu hur hR (by norm_num) (by norm_num)
  norm_num [Real.rpow_two] at lead middle tail extra
  have base : x 0 * ‖x‖ ^ 2 * decayWeight 0 x ≤ price := by
    rw [decayWeight_zero_expand, abs_of_pos hu]
    dsimp [price]
    linarith only [lead, middle, tail]
  have priced := (mul_le_mul_of_nonneg_right hjet (decayWeight_pos 0 hx).le).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left base hK)
  refine ⟨priced, ?_⟩
  rw [growWeight_zero_eq, mul_add, mul_add]
  exact add_le_add priced
    ((mul_le_mul_of_nonneg_right hjet (Real.rpow_nonneg (norm_nonneg _) _)).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left extra hK))

end Boussinesq.BoundaryBlowup
