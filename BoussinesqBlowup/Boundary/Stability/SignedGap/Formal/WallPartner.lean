module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.PartnerHeights
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.RadialRatio
import Upstream.PDEAtlas.Analysis.Approximation.WeightedEndpointSupport

/-!
# The temperature height seen from the wall

## Motivation
Does the partner's global energy pay the full horizontal increment from the wall?

## The idea
On a fixed positive horizontal segment the singular decay weight forces the weighted
temperature to zero at the wall. Approach the wall strictly inside the quadrant and apply
the horizontal seminorm; no boundary value or regularity of the state is required.

## Main results
* `eta_holderHeight_le_of_wall` (all): the sharp half-order height at any positive radius.
* `vorticityCoupling_le_of_wall_order` (family): the common price on an ordered outer pair.

## Relations
Uses `eta_holderHeight_le`, `holderGap_horizontal` and `abs_sub_mul_holderWeight_le_div`.
Together with `holderRatio_le_of_outer_roots` this pays the heavy endpoint of the outer pair.

## What stays open
The common parent ratio and the direct alternative in the actual signed row.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Set
open scoped Topology

/-- Along the positive horizontal ray the scaled partner seminorm and the decay bound on
the segment to the wall imply the wall half-order height with constant one. -/
theorem eta_holderHeight_le_of_wall (state : PerturbationState) {energy abscissa height : ℝ}
    (he : 0 ≤ energy) (ha : 0 < abscissa) (hy : 0 < height)
    (seminorm : ENNReal.ofReal (holderScale 1) * weightedHolder 1 state.eta ≤ ENNReal.ofReal energy)
    (supremum : ∀ x ∈ Ioo 0 abscissa,
      |state.eta !₂[x, height] * decayWeight 1 !₂[x, height]| ≤ energy) :
    |state.eta !₂[abscissa, height] * holderWeight 1 !₂[abscissa, height]| ≤
      energy / holderScale 1 * √abscissa := by
  let point := fun x : ℝ ↦ (!₂[x, height] : ℝ^2)
  let value := fun x ↦ state.eta (point x) * holderWeight 1 (point x)
  let factor := 1 + ‖point abscissa‖ ^ (1/3 : ℝ)
  let rate := energy / (holderScale 1 : ℝ)
  have scale : 0 < (holderScale 1 : ℝ) := by norm_num [holderScale]
  have hr : 0 ≤ rate := div_nonneg he scale.le
  have inside {x : ℝ} (hx : 0 < x) : point x ∈ quadrant := ⟨hx, hy⟩
  have normSq (x : ℝ) : ‖point x‖ ^ 2 = x ^ 2 + height ^ 2 := by
    simp [point, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have upper (x : ℝ) (hx : x ∈ Ioo 0 abscissa) : |value x| ≤ rate * factor * √x := by
    have normLe : ‖point x‖ ≤ ‖point abscissa‖ := by
      nlinarith [normSq x, normSq abscissa, norm_nonneg (point abscissa),
        mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg ha.le hx.1.le)]
    have cube := Real.rpow_le_rpow (norm_nonneg _) normLe (by norm_num : (0 : ℝ) ≤ 1/3)
    have cubeNonneg := Real.rpow_nonneg (norm_nonneg (point abscissa)) (1/3 : ℝ)
    have paid := eta_holderHeight_le (inside hx.1) (factor := factor)
      (by dsimp [factor]; positivity)
      (by norm_num [holderScale, holderWeightCoeff, decayCoeff, factor]; linarith)
      (by norm_num [holderScale, holderWeightCoeff, decayCoeff, factor]; linarith)
    have price : holderWeight 1 (point x) / decayWeight 1 (point x) ≤
        factor * √x / (holderScale 1 : ℝ) := by
      rw [div_le_div_iff₀ (decayWeight_pos 1 (inside hx.1)) scale]
      change (holderScale 1 : ℝ) * holderWeight 1 (point x) ≤
        factor * √x * decayWeight 1 (point x) at paid
      simpa [mul_comm] using paid
    exact (abs_mul_holderWeight_le (W₁ := state) 1 (inside hx.1) (supremum x hx)).trans
      ((mul_le_mul_of_nonneg_right price he).trans_eq (by dsimp [rate]; ring))
  have near : Tendsto (fun x : ℝ ↦ rate * √abscissa + rate * factor * √x) (𝓝[>] 0)
      (𝓝 (rate * √abscissa)) := by
    have cont : Continuous (fun x : ℝ ↦ rate * √abscissa + rate * factor * √x) := by fun_prop
    simpa using (cont.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply ge_of_tendsto near
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds ha)] with x
    (hx : 0 < x) (order : x < abscissa)
  have diff := abs_sub_mul_holderWeight_le_div (W₁ := state) he 1 seminorm (inside ha) (inside hx)
    (fun eq ↦ order.ne (congrArg (fun p : ℝ^2 ↦ p 0) eq).symm)
  have horizontal := holderGap_horizontal 1 (delta := point abscissa - point x)
    (by simpa [point] using (sub_ne_zero.mpr order.ne')) (by simp [point])
  change holderGap 1 (point abscissa - point x) = (√|abscissa - x|)⁻¹ at horizontal
  rw [horizontal, abs_of_pos (sub_pos.mpr order), div_mul_eq_div_div, div_inv_eq_mul] at diff
  change |value abscissa| ≤ _
  calc _ ≤ |value abscissa - value x| + |value x| := by
         simpa using abs_add_le (value abscissa - value x) (value x)
       _ ≤ _ := add_le_add (diff.trans (mul_le_mul_of_nonneg_left
         (Real.sqrt_le_sqrt (sub_le_self _ hx.le)) hr)) (upper x ⟨hx, order⟩)

/-- If the larger ratio is at the near endpoint, its sharp wall height and the horizontal
increment pay the physical temperature forcing whenever the gap reaches that endpoint's
distance to the wall. Only the segment to the near endpoint needs sup control. -/
theorem vorticityCoupling_le_of_wall_order (state : PerturbationState)
    {energy near far height : ℝ} (he : 0 ≤ energy) (hn : 0 < near) (hy : 0 < height)
    (width : near ≤ far - near) :
    let left : ℝ^2 := !₂[near, height]
    let right : ℝ^2 := !₂[far, height]
    let ratio := fun p ↦ holderWeight 0 p / holderWeight 1 p
    IsHolderPairControlled state energy 0 left right → ratio right ≤ ratio left →
    (∀ x ∈ Ioo 0 near, |state.eta !₂[x, height] * decayWeight 1 !₂[x, height]| ≤ energy) →
    |state.eta left * holderWeight 0 left - state.eta right * holderWeight 0 right| ≤
      ratio left * (energy / holderScale 1 * √(far - near)) := by
  intro left right ratio control order supremum
  have pos := hn.trans_le width
  have hl : left ∈ quadrant := ⟨hn, hy⟩
  have hr : right ∈ quadrant := ⟨by change 0 < far; linarith, hy⟩
  have nearHeight := eta_holderHeight_le_of_wall state he hn hy (control.holder 1) supremum
  have diff := abs_sub_mul_holderWeight_le_div (W₁ := state) he 1 (control.holder 1) hl hr
    (fun eq ↦ (sub_pos.mp pos).ne (congrArg (fun p : ℝ^2 ↦ p 0) eq))
  have gap := holderGap_horizontal 1 (delta := left - right)
    (by change near - far ≠ 0; linarith) (by simp [left, right])
  change holderGap 1 (left - right) = (√|near - far|)⁻¹ at gap
  rw [gap, abs_sub_comm near far, abs_of_pos pos, div_mul_eq_div_div, div_inv_eq_mul] at diff
  have agree (p : ℝ^2) (hp : p ∈ quadrant) :
      state.eta p * holderWeight 0 p = ratio p * (state.eta p * holderWeight 1 p) := by
    dsimp [ratio]; field_simp [(holderWeight_pos 1 (ne_zero_of_mem_quadrant hp)).ne']
  rw [agree _ hl, agree _ hr]
  exact PDE.Analysis.abs_weightedEndpoint_le_of_ordered
    (div_nonneg (holderWeight_pos 0 (ne_zero_of_mem_quadrant hr)).le
      (holderWeight_pos 1 (ne_zero_of_mem_quadrant hr)).le) order
    (nearHeight.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt width)
      (div_nonneg he (holderScale_nonneg 1)))) diff

end Boussinesq.BoundaryBlowup
