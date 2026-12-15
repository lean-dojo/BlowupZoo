module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.PartnerCalibration
public import Upstream.PDEAtlas.Analysis.Approximation.RadialPowerRatio

/-!
# The exact-real radial operands of the partner table

## Motivation
Which of the three operands need an interior derivative estimate on an outer parent?

## The idea
Evaluate the ordinary and leading-power quotient bounds from the radial coefficients. Both
bound the binary ratio, and the nodal maximum includes the lower corner before padding.

## Main results
* `partner_ratio_le_endpointPrice` (all): the two exact-real formula operands cover the cell.
* `partner_ratio_le_source_min` (all): the complete outer minimum pays the printed weight.

## Relations
Uses `ratio_le_radialEndpointPrice` and `partner_ratio_le_corner_prices`.

## What stays open
Identifying outward-rounded operands at the loaded mesh and paying the other signed terms.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis

/-- The vorticity powers in the ratio writer differ from the printed ones only at the tail. -/
def binaryPartnerNumeratorPower (term : Fin 4) : ℝ :=
  if term = 2 then (binaryVorticityTail : ℝ) else (holderWeightExponent 0 term : ℝ)

/-- The real-arithmetic value of one candidate in the ordinary/regularized minimum.
The fourth numerator coefficient is zero; its exponent never affects the price. -/
def partnerEndpointPrice (regular : Bool) (lo hi : ℝ) : ℝ :=
  radialEndpointPrice (fun i ↦ (binaryHolderWeightCoeff 0 i : ℝ)) binaryPartnerNumeratorPower
    (fun i ↦ (binaryHolderWeightCoeff 1 i : ℝ)) (fun i ↦ (binaryTemperatureExponent i : ℝ))
    (if regular then binaryPartnerNumeratorPower 0 else 0)
    (if regular then (binaryTemperatureExponent 0 : ℝ) else 0)
    lo hi

/-- The binary ratio is bounded for both choices of shifts, even away from the lower corner. -/
theorem partner_ratio_le_endpointPrice (regular : Bool) {point : ℝ^2} {lo hi : ℝ}
    (positive : 0 < lo) (lower : lo ≤ ‖point‖) (upper : ‖point‖ ≤ hi) :
    binaryHolderWeightZero point / radialTemperatureWeight true ‖point‖ ≤
      partnerEndpointPrice regular lo hi := by
  have numerator : binaryHolderWeightZero point =
      ∑ i : Fin 4, (binaryHolderWeightCoeff 0 i : ℝ) * ‖point‖ ^ binaryPartnerNumeratorPower i := by
    norm_num [binaryHolderWeightZero, radialPrice, Fin.sum_univ_four, binaryHolderWeightCoeff,
      binaryPartnerNumeratorPower, holderWeightExponent]
  rw [numerator]
  unfold partnerEndpointPrice radialTemperatureWeight
  apply ratio_le_radialEndpointPrice _ _ _ _ _ _ _ positive lower upper
  · intro i; fin_cases i <;> norm_num [binaryHolderWeightCoeff, binaryHolderTailCoeff]
  · intro i; fin_cases i <;> norm_num [binaryHolderWeightCoeff, binaryVorticityTailCoeff]
  · exact ⟨0, by norm_num [binaryHolderWeightCoeff]⟩

/-- The exact-real minimum of the direct, regularized and padded nodal candidates pays the
printed ratio there. The other nodes need no analytic bound, but are evaluated by the code. -/
theorem partner_ratio_le_source_min {corner point : ℝ^2} {hi padding : ℝ}
    (outer : (3 / 2 : ℝ) ^ 6 ≤ ‖corner‖) (ordered : ‖corner‖ ≤ ‖point‖) (top : ‖point‖ ≤ hi)
    (otherNodes : ℝ) (pad : 0 ≤ padding) :
    49 / 50 * (holderWeight 0 point / holderWeight 1 point) ≤
      min (min (partnerEndpointPrice false ‖corner‖ hi) (partnerEndpointPrice true ‖corner‖ hi))
        (max |binaryHolderWeightZero corner / radialTemperatureWeight true ‖corner‖| otherNodes +
          padding) := by
  have pos : 0 < ‖corner‖ := lt_of_lt_of_le (by norm_num) outer
  exact partner_ratio_le_corner_prices outer ordered
    (partner_ratio_le_endpointPrice false pos le_rfl (ordered.trans top))
    (partner_ratio_le_endpointPrice true pos le_rfl (ordered.trans top))
    ((le_abs_self _).trans (le_max_left ..)) pad

end Boussinesq.BoundaryBlowup
