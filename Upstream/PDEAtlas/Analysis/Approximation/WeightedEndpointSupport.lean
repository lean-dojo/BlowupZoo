module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The support of two endpoint intervals with a signed increment

## Motivation
What is the sharp price of a weighted difference when the two values are not independent?

## The idea
Write the linear expression three ways, once for each choice of two upper constraints.
The largest feasible first coordinate and its smallest compatible second coordinate attain
the least of these prices. Lower interval endpoints still matter for feasibility.

## Main results
* `weightedEndpoint_le` (all): a signed price from the two endpoints and their increment.
* `weightedEndpoint_attained` (all): for any nonempty intersection of the three intervals,
  the price is attained, even in degenerate cases.
* `abs_weightedEndpoint_le_of_common_cap` (all): two nonnegative weights need just their
  maximum if both heights and the increment have one cap.

## Relations
The half-Hölder estimates can apply this to the physical weights at two observations before
multiplying by the gap weight. Unlike `holderQuotient_le_min_of_endpoint_heights`, this uses
the signed intervals and prices the weighted difference itself.

## What stays open
Attainment for these scalar intervals does not imply attainment by a solution of an equation.
-/

public section

namespace PDE.Analysis

/-- The three upper prices of a signed weighted difference, with weights `first ≥ second ≥ 0`. -/
def weightedEndpointPrice (first second top floor cap jump : ℝ) : ℝ :=
  min (first * top - second * floor)
    (min ((first - second) * top + second * jump) ((first - second) * cap + first * jump))

/-- All three prices hold for the same endpoint values. No consistency of unrelated samples
or symmetry of the signed increment is required. -/
theorem weightedEndpoint_le {first second top floor cap jump left right : ℝ}
    (hs : 0 ≤ second) (hw : second ≤ first) (ht : left ≤ top) (hf : floor ≤ right)
    (hc : right ≤ cap) (hj : left - right ≤ jump) :
    first * left - second * right ≤ weightedEndpointPrice first second top floor cap jump := by
  have hp := hs.trans hw
  refine le_min (sub_le_sub (mul_le_mul_of_nonneg_left ht hp) (mul_le_mul_of_nonneg_left hf hs)) ?_
  apply le_min
  · calc _ = (first - second) * left + second * (left - right) := by ring
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hw))
           (mul_le_mul_of_nonneg_left hj hs)
  · calc _ = (first - second) * right + first * (left - right) := by ring
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hw))
           (mul_le_mul_of_nonneg_left hj hp)

/-- The signed price is exact on a nonempty feasible set. Maximize the first value subject to
the upper increment, then use the least compatible second value. -/
theorem weightedEndpoint_attained {first second low top floor cap fall jump : ℝ}
    (hs : 0 ≤ second) (hw : second ≤ first)
    (feasible : ∃ left ∈ Set.Icc low top, ∃ right ∈ Set.Icc floor cap,
      left - right ∈ Set.Icc fall jump) :
    ∃ left ∈ Set.Icc low top, ∃ right ∈ Set.Icc floor cap,
      left - right ∈ Set.Icc fall jump ∧
        first * left - second * right = weightedEndpointPrice first second top floor cap jump := by
  obtain ⟨start, hstart, stop, hstop, hrange⟩ := feasible
  let left := min top (cap + jump)
  let right := max floor (left - jump)
  have hleft : start ≤ left := le_min hstart.2 (by linarith [hrange.2, hstop.2])
  have ht : left ≤ top := min_le_left _ _
  have hl : left ≤ cap + jump := min_le_right _ _
  have hf : floor ≤ right := le_max_left _ _
  have hc : right ≤ cap := max_le (hstop.1.trans hstop.2) (by linarith)
  have hj : left - right ≤ jump := by linarith [le_max_right floor (left - jump)]
  have hfall : right ≤ left - fall := max_le (by linarith [hrange.1, hstop.1])
    (by linarith [hrange.1.trans hrange.2])
  refine ⟨left, ⟨hstart.1.trans hleft, ht⟩, right, ⟨hf, hc⟩, ⟨by linarith, hj⟩,
    le_antisymm (weightedEndpoint_le hs hw ht hf hc hj) ?_⟩
  unfold weightedEndpointPrice
  rcases le_total top (cap + jump) with htop | hcap
  · have he : left = top := min_eq_left htop
    rcases le_total (left - jump) floor with hfloor | hdiff
    · rw [show right = floor from max_eq_left hfloor, he]
      exact min_le_left _ _
    · rw [show right = left - jump from max_eq_right hdiff, he]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by ring)
  · have he : left = cap + jump := min_eq_right hcap
    have hr : right = cap := by simp [right, he, max_eq_right (hstop.1.trans hstop.2)]
    rw [hr, he]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by ring)

/-- With ordered nonnegative weights, only the height at the heavier endpoint and the
increment must fit the budget. The two coefficients in the splitting add to its weight. -/
theorem abs_weightedEndpoint_le_of_ordered {first second left right budget : ℝ}
    (small : 0 ≤ second) (order : second ≤ first) (height : |left| ≤ budget)
    (jump : |left - right| ≤ budget) : |first * left - second * right| ≤ first * budget := by
  calc _ = |(first - second) * left + second * (left - right)| := by congr 1; ring
       _ ≤ |(first - second) * left| + |second * (left - right)| := abs_add_le ..
       _ ≤ (first - second) * budget + second * budget := by
         rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr order), abs_of_nonneg small]
         exact add_le_add (mul_le_mul_of_nonneg_left height (sub_nonneg.mpr order))
           (mul_le_mul_of_nonneg_left jump small)
       _ = _ := by ring

/-- When the two endpoint values and their difference have the same absolute bound,
the larger nonnegative weight pays the weighted difference in either orientation. -/
theorem abs_weightedEndpoint_le_of_common_cap {first second left right budget : ℝ}
    (hf : 0 ≤ first) (hs : 0 ≤ second) (hl : |left| ≤ budget) (hr : |right| ≤ budget)
    (hd : |left - right| ≤ budget) :
    |first * left - second * right| ≤ max first second * budget := by
  rcases le_total second first with order | order
  · rw [max_eq_left order]; exact abs_weightedEndpoint_le_of_ordered hs order hl hd
  · rw [max_eq_right order, abs_sub_comm]
    exact abs_weightedEndpoint_le_of_ordered hf order hr (by rwa [abs_sub_comm])

end PDE.Analysis
