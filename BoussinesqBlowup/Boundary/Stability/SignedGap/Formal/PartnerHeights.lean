module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.LocalCoupling
import Upstream.PDEAtlas.Analysis.Approximation.WeightedEndpointSupport

/-!
# Paying the local temperature coupling from two heights

## Motivation
When can the value of the weight ratio pay the whole local vorticity increment?

## The idea
The singular part of the decay weight bounds the weighted temperature at either endpoint
by a multiple of the square root of its distance from the axis. If both heights fit in the
partner's increment budget, split the product at the endpoint with the larger radial ratio.

## Main results
* `eta_holderHeight_le` (family): a two-coefficient comparison for one endpoint.
* `vorticityCoupling_le_of_partnerHeights` (family): a single common ratio price suffices.

## Relations
Uses `IsHolderPairControlled`, `abs_sub_mul_holderWeight_le_div` and
`PDE.Analysis.abs_weightedEndpoint_le_of_common_cap`.

## What stays open
The physical extent of the parent and its two competing stored prices must be checked.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Two scalar coefficient checks make `μ ψ₂ ≤ k √x φ₂`. The middle radial powers lie
between the two singular powers of the decay weight; only its growing Hölder tail costs
the extra cube root. No wall trace or lower radial cutoff is needed. -/
theorem eta_holderHeight_le {point : ℝ^2} (inside : point ∈ quadrant) {factor : ℝ}
    (positive : 0 ≤ factor) :
    let coeff := fun idx : Fin 4 ↦ (holderWeightCoeff 1 idx : ℝ)
    let scale : ℝ := holderScale 1
    scale * (coeff 0 + coeff 1 + coeff 2) ≤ factor * decayCoeff 1 0 →
    scale * (coeff 1 + coeff 2 + coeff 3 * ‖point‖ ^ (1 / 3 : ℝ)) ≤ factor * decayCoeff 1 2 →
    scale * holderWeight 1 point ≤ factor * √(point 0) * decayWeight 1 point := by
  intro coeff scale leading tail
  have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant inside)
  have hs := Real.sqrt_pos.mpr inside.1
  let low := ‖point‖ ^ (-(5 / 2) : ℝ)
  let high := ‖point‖ ^ (-(1 / 6) : ℝ)
  have lowNonneg : 0 ≤ low := Real.rpow_nonneg hr.le _
  have highNonneg : 0 ≤ high := Real.rpow_nonneg hr.le _
  have middle {expo : ℝ} (hl : -(5 / 2) ≤ expo) (hh : expo ≤ -(1 / 6)) :
      ‖point‖ ^ expo ≤ low + high := by
    rcases le_total ‖point‖ 1 with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hr h hl) highNonneg
    · exact le_add_of_nonneg_of_le lowNonneg (Real.rpow_le_rpow_of_exponent_le h hh)
  have first := middle (expo := -1) (by norm_num) (by norm_num)
  have second := middle (expo := -(1/2)) (by norm_num) (by norm_num)
  have last : ‖point‖ ^ (1 / 6 : ℝ) = ‖point‖ ^ (1 / 3 : ℝ) * high := by
    dsimp [high]; rw [← Real.rpow_add hr]; norm_num
  have price := add_le_add (mul_le_mul_of_nonneg_right leading lowNonneg)
    (mul_le_mul_of_nonneg_right tail highNonneg)
  have inner : scale * holderWeight 1 point ≤
      factor * ((decayCoeff 1 0 : ℝ) * low + (decayCoeff 1 2 : ℝ) * high) := by
    simp only [holderWeight, Fin.sum_univ_four]
    norm_num [coeff, scale, holderScale, holderWeightCoeff, holderWeightExponent, decayCoeff,
      low, high] at price first second ⊢
    dsimp [high] at last
    linarith only [price, first, second, last]
  apply inner.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ positive
  rw [decayWeight, abs_of_pos inside.1, Real.rpow_neg inside.1.le, ← Real.sqrt_eq_rpow,
    mul_add, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hs.le (Finset.sum_nonneg fun idx _ ↦ ?_))
  · simp only [Fin.sum_univ_three, low, high, decayExponent]
    norm_num [decayCoeff]
    exact Real.rpow_nonneg hr.le _
  · exact mul_nonneg (by fin_cases idx <;> norm_num [decayCoeff]) (Real.rpow_nonneg hr.le _)

/-- If the weighted partner values and their increment all fit in the same budget, the
larger of the two nonnegative ratios pays the physical local term. This works in either
order, using the component seminorm and the sup control only at the two endpoints. -/
theorem vorticityCoupling_le_of_partnerHeights {state : PerturbationState} {energy : ℝ}
    (he : 0 ≤ energy) {left right : ℝ^2} (hl : left ∈ quadrant) (hr : right ∈ quadrant)
    (ne : left ≠ right) (control : IsHolderPairControlled state energy 0 left right)
    {gapInv upper : ℝ} (gap : (holderGap 1 (left - right))⁻¹ = gapInv)
    (heights : ∀ p ∈ ({left, right} : Set (ℝ^2)),
      (holderScale 1 : ℝ) * holderWeight 1 p ≤ gapInv * decayWeight 1 p)
    (ratios : ∀ p ∈ ({left, right} : Set (ℝ^2)), holderWeight 0 p / holderWeight 1 p ≤ upper) :
    |state.eta left * holderWeight 0 left - state.eta right * holderWeight 0 right| ≤
      upper * (energy / holderScale 1 * gapInv) := by
  let value := fun p ↦ state.eta p * holderWeight 1 p
  let ratio := fun p ↦ holderWeight 0 p / holderWeight 1 p
  let budget := energy / (holderScale 1 : ℝ) * gapInv
  have scale : 0 < (holderScale 1 : ℝ) := by norm_num [holderScale]
  have hg : 0 ≤ gapInv := gap ▸ inv_nonneg.mpr (holderGap_nonneg _ _)
  have hb : 0 ≤ budget := mul_nonneg (div_nonneg he scale.le) hg
  have endpoints (p : ℝ^2) (hp : p ∈ quadrant) (hm : p ∈ ({left, right} : Set (ℝ^2))) :
      |value p| ≤ budget := by
    have height := heights p hm
    have bound := abs_mul_holderWeight_le 1 hp (control.sup 1 (Or.inr rfl) p hm)
    have paid : holderWeight 1 p / decayWeight 1 p ≤ gapInv / (holderScale 1 : ℝ) := by
      rw [div_le_div_iff₀ (decayWeight_pos 1 hp) scale]; simpa [mul_comm] using height
    exact bound.trans ((mul_le_mul_of_nonneg_right paid he).trans_eq (by dsimp [budget]; ring))
  have diff : |value left - value right| ≤ budget := by
    have paid := abs_sub_mul_holderWeight_le_div he 1 (control.holder 1) hl hr ne
    simpa [value, budget, ← gap, PerturbationState.component, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using paid
  have ident (p : ℝ^2) (hp : p ∈ quadrant) :
      state.eta p * holderWeight 0 p = ratio p * value p := by
    dsimp only [ratio, value]; field_simp [(holderWeight_pos 1 (ne_zero_of_mem_quadrant hp)).ne']
  rw [ident left hl, ident right hr]
  have hleft := endpoints left hl (by simp)
  have hright := endpoints right hr (by simp)
  have nonneg (p : ℝ^2) (hp : p ∈ quadrant) : 0 ≤ ratio p :=
    div_nonneg (holderWeight_pos 0 (ne_zero_of_mem_quadrant hp)).le
      (holderWeight_pos 1 (ne_zero_of_mem_quadrant hp)).le
  exact (PDE.Analysis.abs_weightedEndpoint_le_of_common_cap (nonneg _ hl) (nonneg _ hr)
    hleft hright diff).trans (mul_le_mul_of_nonneg_right
      (max_le (ratios left (by simp)) (ratios right (by simp))) hb)

end Boussinesq.BoundaryBlowup
