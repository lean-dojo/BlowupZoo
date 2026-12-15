module

public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.RegionalPrices
public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Rational
public import Upstream.PDEAtlas.Analysis.Integration.PowerMomentCells

/-!
# Energy-normalized cubic moment prices near the origin

## Motivation
Does rounding an individual Taylor coefficient invalidate the normalized origin price?

## The idea
The first coefficient rounds down. Compare each binary coefficient against its exact
rational mass using the lower endpoint of the energy, then multiply by the nonnegative
height and the cube of the step of the same cell.

## Main results
* `first_cubic_moment` (example): one third rounds strictly below its exact value.
* `normalized_cubic_cell_charge` (construction): the exact mass fits the normalized price.

## Relations
Uses `Model.roundRat`, `energyThresholdFloorWord` and `PDE.Analysis.moment_subinterval_mass`.

## What stays open
This does not transfer the other branches of the residual minimum or certify either full
residual margin.
-/

@[expose] public section

open FloatLib.Floats.Formats.BinaryInterchange
namespace Boussinesq.BoundaryBlowup

/-- Numerator of the quadratic mass of a unit cell, indexed backwards from the endpoint. -/
def cellCubicNumerator (j : ℕ) : ℕ := (j + 1) ^ 3 - j ^ 3

/-- Compare the exact mass at the lower endpoint with the binary coefficient at the exact
threshold. -/
def cubicMomentPriceCheck (j : ℕ) : Bool :=
  let numerator := cellCubicNumerator j
  let rounded := Model.roundRat FloatFormat.binary64 false numerator 3
  let floor : Model FloatFormat.binary64 := Model.ofNatBits energyThresholdFloorWord
  match rounded.toRat?, floor.toRat? with
  | some price, some energy => decide ((numerator : ℚ) * energy / 3 ≤ price * energyThreshold)
  | _, _ => false

/-- The nearest binary coefficient on the cell abutting the endpoint is less than one third. -/
theorem first_cubic_moment :
    (Model.roundRat FloatFormat.binary64 false (cellCubicNumerator 0) 3).toRat? =
      some ((1 - (1 : ℚ) / 2 ^ 54) / 3) := by decide +kernel

/-- Every origin index passes the rational comparison in the binary64 model. -/
theorem normalized_cubic_moment_grid :
    (List.range originMomentCells).all cubicMomentPriceCheck = true := by
  decide +kernel

/-- Extract the energy-normalized rational inequality for a given origin cell. -/
theorem normalized_cubic_moment_le {index : ℕ} (hi : index < originMomentCells) {price energy : ℚ}
    (hp : (Model.roundRat FloatFormat.binary64 false (cellCubicNumerator index) 3).toRat? =
      some price)
    (he : (Model.ofNatBits (fmt := FloatFormat.binary64) energyThresholdFloorWord).toRat? =
      some energy) :
    (cellCubicNumerator index : ℚ) * energy / 3 ≤ price * energyThreshold := by
  have entry := List.all_eq_true.mp normalized_cubic_moment_grid index (List.mem_range.mpr hi)
  simpa only [cubicMomentPriceCheck, hp, he, decide_eq_true_eq] using entry

/-- Exact mass on a reversed subinterval, with its actual nonnegative cell height. The lower
energy endpoint pays the possible downward rounding of this moment, before summing the caps. -/
theorem normalized_cubic_cell_charge {index : ℕ} (hi : index < originMomentCells)
    {price energy : ℚ}
    (hp : (Model.roundRat FloatFormat.binary64 false (cellCubicNumerator index) 3).toRat? =
      some price)
    (he : (Model.ofNatBits (fmt := FloatFormat.binary64) energyThresholdFloorWord).toRat? =
      some energy)
    (endpoint step cap : ℝ) (hs : 0 ≤ step) (hc : 0 ≤ cap) :
    cap * (∫ point in (endpoint - ((index : ℝ) + 1) * step)..(endpoint - index * step),
      (endpoint - point) ^ 2) * energy ≤ cap * price * step ^ 3 * energyThreshold := by
  have hr : (cellCubicNumerator index : ℝ) * (energy : ℝ) / 3 ≤ (price : ℝ) * energyThreshold := by
    exact_mod_cast normalized_cubic_moment_le hi hp he
  have hn : index ^ 3 ≤ (index + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) _
  simp only [cellCubicNumerator, Nat.cast_sub hn, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hr
  rw [PDE.Analysis.moment_subinterval_mass]
  calc _ = cap * step ^ 3 * ((((index : ℝ) + 1) ^ 3 - index ^ 3) * (energy : ℝ) / 3) := by
         norm_num; ring
       _ ≤ cap * step ^ 3 * ((price : ℝ) * energyThreshold) :=
         mul_le_mul_of_nonneg_left hr (mul_nonneg hc (pow_nonneg hs _))
       _ = _ := by ring

end Boussinesq.BoundaryBlowup
