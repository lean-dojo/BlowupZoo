module

public import BoussinesqBlowup.Boundary.Interfaces.Constants
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearTables
public import Upstream.PDEAtlas.Analysis.Approximation.PowerCell
import Mathlib.Tactic.FinCases

/-!
# Temperature weight and slope on a bounded exterior cell

## Motivation
Can the ordinary temperature weight change at a stationary point without losing its price?

## The idea
Bound each changed power and coefficient on the whole radial interval. For an
ordinary derivative multiply each coefficient by its exponent and lower the exponent
by one. Both resulting rational error sums fit the same absolute allowance.

## Main results
* `temperatureWeight_cell_defect` (all): uniform error for value and ordinary slope.
* `temperatureWeight_product_cell_price` (all): transfer of the weighted derivative price.
* `temperatureWeight_increment_cell_price` (all): a vanishing reserve
  for the actual ordered-pair integrand.
* `strainFlowIncrement_le_temperature_cell` (all): the resulting mode-weighted
  time-integral comparison.

## Relations
Uses `PDE.Analysis.abs_sub_sum_rpow_le_on_cell` and the coefficients of `holderWeight`.

## What stays open
The Hölder consumer also needs height, pair geometry and actual slack in every retained price.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis
open MeasureTheory Set

/-- The ordinary printed or binary temperature weight as a function of radius. -/
def radialTemperatureWeight (binary : Bool) (radius : ℝ) : ℝ :=
  ∑ i : Fin 4, ((if binary then binaryHolderWeightCoeff 1 i else holderWeightCoeff 1 i : ℚ) : ℝ) *
    radius ^ ((if binary then binaryTemperatureExponent i else holderWeightExponent 1 i : ℚ) : ℝ)

private def coeff (binary slope : Bool) (i : Fin 4) : ℚ :=
  (if binary then binaryHolderWeightCoeff 1 i else holderWeightCoeff 1 i) *
    (if slope then (if binary then binaryTemperatureExponent i else holderWeightExponent 1 i)
      else 1)

private def power (binary slope : Bool) (i : Fin 4) : ℚ :=
  (if binary then binaryTemperatureExponent i else holderWeightExponent 1 i)
    - if slope then 1 else 0

private theorem temperature_sum (binary slope : Bool) {radius : ℝ} (hr : 0 < radius) :
    (if slope then deriv (radialTemperatureWeight binary) radius
      else radialTemperatureWeight binary radius) =
      ∑ i : Fin 4, (coeff binary slope i : ℝ) * radius ^ (power binary slope i : ℝ) := by
  cases slope with
  | false => simp [radialTemperatureWeight, coeff, power]
  | true =>
    let coefficient := fun i : Fin 4 ↦
      ((if binary then binaryHolderWeightCoeff 1 i else holderWeightCoeff 1 i : ℚ) : ℝ)
    let exponent := fun i : Fin 4 ↦
      ((if binary then binaryTemperatureExponent i else holderWeightExponent 1 i : ℚ) : ℝ)
    have hd := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦
      (Real.hasDerivAt_rpow_const (x := radius) (p := exponent i) (Or.inl hr.ne')).const_mul
        (coefficient i)
    change deriv (fun dist : ℝ ↦ ∑ i : Fin 4, coefficient i * dist ^ exponent i) radius = _
    rw [hd.deriv]
    cases binary <;> simp [coefficient, exponent, coeff, power, mul_assoc]

/-- The same absolute reserve covers the printed-minus-binary value and ordinary radial
derivative everywhere on the cell, including both endpoints and zeros of the binary slope. -/
theorem temperatureWeight_cell_defect (slope : Bool) {radius : ℝ} (hl : 1 ≤ radius)
    (hu : radius ≤ (temperatureCellReserve.1 : ℝ)) :
    |(if slope then deriv (radialTemperatureWeight false) radius
        else radialTemperatureWeight false radius) -
      (if slope then deriv (radialTemperatureWeight true) radius
        else radialTemperatureWeight true radius)| <
        (temperatureCellReserve.2 : ℝ) := by
  simp only [temperature_sum _ _ (zero_lt_one.trans_le hl)]
  have small (binary : Bool) (i : Fin 4) : (power binary slope i : ℝ) ≤ 1 := by
    exact_mod_cast (show power binary slope i ≤ 1 by
      cases binary <;> cases slope <;> fin_cases i <;> decide +kernel)
  refine (abs_sub_sum_rpow_le_on_cell Finset.univ _ _ _ _ hl hu (fun i _ ↦ small false i)
    (fun i _ ↦ small true i)).trans_lt ?_
  exact_mod_cast (show (∑ i : Fin 4,
      (|coeff false slope i - coeff true slope i| * temperatureCellReserve.1 +
    |coeff true slope i| * (temperatureCellReserve.1 * ((temperatureCellReserve.1 - 1) *
      |power false slope i - power true slope i|)))) < temperatureCellReserve.2 by
    cases slope <;> decide +kernel)

/-- Keep the derivative price of the binary mode-weight product intact and add the two
actual mode multipliers times the proved allowance. This does not postulate spare budget. -/
theorem temperatureWeight_product_cell_price {radius first second price : ℝ} (hl : 1 ≤ radius)
    (hu : radius ≤ (temperatureCellReserve.1 : ℝ))
    (hp : |first * radialTemperatureWeight true radius + second *
        deriv (radialTemperatureWeight true) radius| ≤ price) :
    |first * radialTemperatureWeight false radius +
      second * deriv (radialTemperatureWeight false) radius| ≤
      price + (|first| + |second|) * (temperatureCellReserve.2 : ℝ) := by
  rw [add_mul]
  exact abs_weighted_sum_le_of_two_defects hp (temperatureWeight_cell_defect false hl hu).le
    (temperatureWeight_cell_defect true hl hu).le

private theorem weight_differentiable (binary : Bool) {radius : ℝ} (hr : 0 < radius) :
    DifferentiableAt ℝ (radialTemperatureWeight binary) radius := by
  unfold radialTemperatureWeight
  fun_prop (disch := positivity)

/-- Transferring the actual temperature-mode increment costs its mode increment and the
smaller endpoint mode height times the change in radius. The latter uses the radial mean
value theorem, so neither a second derivative nor a physical segment inside the cell is needed. -/
theorem temperatureWeight_increment_cell_price {component : Fin 3} (hc : component ≠ 0)
    {x z : ℝ^2} (hx : ‖x‖ ∈ Set.Icc 1 (temperatureCellReserve.1 : ℝ))
    (hz : ‖z‖ ∈ Set.Icc 1 (temperatureCellReserve.1 : ℝ)) (left right : ℝ) :
    |left * holderWeight component x - right * holderWeight component z| ≤
      |left * radialTemperatureWeight true ‖x‖ - right * radialTemperatureWeight true ‖z‖| +
        (temperatureCellReserve.2 : ℝ) * (|left - right| + min |left| |right| * |‖x‖ - ‖z‖|) := by
  let defect := fun r ↦ radialTemperatureWeight false r - radialTemperatureWeight true r
  have lipschitz {r q : ℝ} (hr : r ∈ Set.Icc 1 (temperatureCellReserve.1 : ℝ))
      (hq : q ∈ Set.Icc 1 (temperatureCellReserve.1 : ℝ)) :
      |defect r - defect q| ≤ (temperatureCellReserve.2 : ℝ) * |r - q| := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := defect)
      (f' := fun s ↦ deriv (radialTemperatureWeight false) s -
        deriv (radialTemperatureWeight true) s)
      (s := Set.Icc 1 (temperatureCellReserve.1 : ℝ)) _ _ (convex_Icc ..) hq hr
    · intro s hs
      have pos := zero_lt_one.trans_le hs.1
      exact ((weight_differentiable false pos).hasDerivAt.sub
        (weight_differentiable true pos).hasDerivAt).hasDerivWithinAt
    · intro s hs
      exact (temperatureWeight_cell_defect true hs.1 hs.2).le
  have height (y : ℝ^2) : holderWeight component y = radialTemperatureWeight false ‖y‖ := by
    fin_cases component <;> first | contradiction | rfl
  have bound {a b r q : ℝ} (hr : r ∈ Set.Icc 1 (temperatureCellReserve.1 : ℝ))
      (hq : q ∈ Set.Icc 1 (temperatureCellReserve.1 : ℝ)) :
      |a * defect r - b * defect q| ≤ (temperatureCellReserve.2 : ℝ) * (|a-b| + |b| * |r-q|) := by
    have hab := abs_mul_sub_mul_le_of_le (a := a) (c := b) (le_refl _) (lipschitz hr hq)
      (le_refl _) (temperatureWeight_cell_defect false hr.1 hr.2).le
    exact hab.trans_eq (by ring)
  have inc : |left * defect ‖x‖ - right * defect ‖z‖| ≤
      (temperatureCellReserve.2 : ℝ) * (|left - right| + min |left| |right| * |‖x‖ - ‖z‖|) := by
    rcases le_total |left| |right| with h | h
    · rw [min_eq_left h, abs_sub_comm (left * defect ‖x‖), abs_sub_comm left, abs_sub_comm ‖x‖]
      exact bound hz hx
    · rw [min_eq_right h]; exact bound hx hz
  rw [height x, height z]
  calc
    _ = |(left * radialTemperatureWeight true ‖x‖ - right * radialTemperatureWeight true ‖z‖) +
        (left * defect ‖x‖ - right * defect ‖z‖)| := by congr 1; dsimp only [defect]; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl inc)

/-- For both temperature components, the exact left side of the ordered strain-flow
certificate is bounded by the binary integrand plus the same-mode radial reserve. The
remaining numerical question is whether this price fits the original row. -/
theorem strainFlowIncrement_le_temperature_cell (D : FiniteRankData) (st : SpaceTimeBudget D)
    {j : Fin 3} (hj : j ≠ 0) {x z : ℝ^2} (hx : ‖x‖ ∈ Icc 1 (temperatureCellReserve.1 : ℝ))
    (hz : ‖z‖ ∈ Icc 1 (temperatureCellReserve.1 : ℝ)) :
    (∑ m, ENNReal.ofReal (st.coefficient m * energyThreshold) * ∫⁻ τ in Ioi 0, ENNReal.ofReal
      |strainFlowScalar j ((D.solution m τ).component j) x * holderWeight j x -
        strainFlowScalar j ((D.solution m τ).component j) z * holderWeight j z|) ≤
    ∑ m, ENNReal.ofReal (st.coefficient m * energyThreshold) * ∫⁻ τ in Ioi 0,
      let value := strainFlowScalar j ((D.solution m τ).component j)
      ENNReal.ofReal (|value x * radialTemperatureWeight true ‖x‖ -
        value z * radialTemperatureWeight true ‖z‖| +
        (temperatureCellReserve.2 : ℝ) * (|value x - value z| +
          min |value x| |value z| * |‖x‖ - ‖z‖|)) := by
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_right
    (lintegral_mono fun τ ↦ ENNReal.ofReal_le_ofReal ?_) _
  exact temperatureWeight_increment_cell_price hj hx hz _ _

end Boussinesq.BoundaryBlowup
