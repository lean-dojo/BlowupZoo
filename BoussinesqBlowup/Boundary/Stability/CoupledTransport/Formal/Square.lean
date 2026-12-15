module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.Tail
public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance

/-!
# Integrating outside the last mesh square

## Motivation
At what radius can the exterior caps for the uncut integral start?

## The idea
Every exterior point has at least one coordinate above the side length, so its radius is
larger than that length. Extend the caps by zero below it and add the interior integral.

## Main results
* `ForcingBudget.uncutTransport_lintegral_le_square_add_radial` (all): mesh and radial prices.

## Relations
Uses `ForcingBudget.uncutTransport_lintegral_le_radial_caps` and `lt_norm_of_mem_farRegion`.

## What stays open
The square price and both caps must bound the same normalized integrand.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Real Set MeasureTheory PDE
open scoped ENNReal

/-- Integrate the mesh square and the exterior at the same radius. On a circle between
`Y` and `√2 Y`, the radial caps must cover every arc lying outside the square. -/
theorem ForcingBudget.uncutTransport_lintegral_le_square_add_radial {k : Fin 4} (bf : ForcingBudget)
    (hk : 2 ≤ (k : ℕ)) {Y : ℝ} (hY : 0 ≤ Y) (A B : ℝ → ℝ) {mesh : ℝ≥0∞}
    (hpos : ∀ r ∈ Ioi Y, 0 ≤ A r ∧ 0 ≤ B r) :
    let M := fun y ↦ 4 * energyThreshold / (π * strainWeight (strainComponent k).castSucc y)
    let S := fun y ↦ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y
    let D := fun y ↦ bf.transportRatio 0 y + bf.transportRatio 1 y
    (∫⁻ y in boxRegion Y, ENNReal.ofReal (M y * bf.strainTransportBound k y)) ≤ mesh →
    (∀ y ∈ farRegion Y, 0 ≤ bf.transportRatio 0 y ∧ 0 ≤ bf.transportRatio 1 y ∧ 0 ≤ S y ∧
      M y * S y / ‖y‖ ≤ A ‖y‖ ∧ M y * D y / ‖y‖ ≤ B ‖y‖) →
    (∫⁻ y in quadrant, ENNReal.ofReal (M y * bf.strainTransportBound k y)) ≤ mesh +
      ∫⁻ r in Ioi Y, ENNReal.ofReal ((A r + B r) / 2) := by
  intro M S D hmesh htail
  let F := fun y ↦ ENNReal.ofReal (M y * bf.strainTransportBound k y)
  have hcover : quadrant ⊆ boxRegion Y ∪ farRegion Y := fun _ ↦ mem_boxRegion_or_mem_farRegion
  apply (lintegral_mono_set (f := F) hcover).trans
    ((lintegral_union_le ..).trans (add_le_add hmesh ?_))
  have hm : MeasurableSet (farRegion Y) := by
    change MeasurableSet (quadrant ∩ ({y : ℝ^2 | Y < y 0} ∪ {y : ℝ^2 | Y < y 1}))
    exact isOpen_quadrant.measurableSet.inter ((measurableSet_lt measurable_const
      (show Measurable (fun y : ℝ^2 ↦ y 0) by fun_prop)).union (measurableSet_lt
      measurable_const (show Measurable (fun y : ℝ^2 ↦ y 1) by fun_prop)))
  have hr := bf.uncutTransport_lintegral_le_radial_caps hk hm (fun _ h ↦ h.1)
    ((Ioi Y).indicator A) ((Ioi Y).indicator B) (fun r _ ↦ by
      by_cases hr : r ∈ Ioi Y
      · simpa only [Set.indicator_of_mem hr] using hpos r hr
      · simp [Set.indicator, hr]) (fun y hy ↦ by
        simpa only [Set.indicator_of_mem (show ‖y‖ ∈ Ioi Y from lt_norm_of_mem_farRegion hy)]
          using htail y hy)
  have hint := setLIntegral_indicator (μ := volume) (t := Ioi (0 : ℝ))
    (s := Ioi Y) measurableSet_Ioi (fun r ↦ ENNReal.ofReal ((A r + B r) / 2))
  rw [inter_eq_left.mpr (Ioi_subset_Ioi hY)] at hint
  refine hr.trans_eq ((lintegral_congr fun r ↦ ?_).trans hint)
  by_cases hr : r ∈ Ioi Y <;> simp [Set.indicator, hr]

end Boussinesq.BoundaryBlowup
