module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.ModePrefix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# A stopped prefix on a leg above a positive knot

## Motivation
When does a weighted cell derivative pay for the ordinary far Hölder check?

## The idea
Apply the integral speed estimate on each atom and time fiber. Divide the combined weighted
slope by the square root of the lower knot, then interpolate with the two endpoint heights.

## Main results
* `FiniteRankData.prefixEdgePrice_le_postHolderFar` (all): price an entire stopped leg.

## Relations
Uses `FiniteRankData.prefixEdgePrice_le_common_root`; supplies one leg of the far residual.

## What stays open
The physical cell enclosures and the other legs of a cross-cell observation are not supplied.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE.Analysis

/-- A single positive-knot cell pays for the stopped absolute residual along its whole leg.
The speed bound is checked separately on the atoms and almost every time fiber; only the sum
of their speeds needs the weighted cell price. -/
theorem FiniteRankData.prefixEdgePrice_le_postHolderFar (D : FiniteRankData) (P : FrozenProfile)
    (coeff : D.Mode → ℝ) (hn : ∀ m, 0 ≤ coeff m) {time knot lo hi height speed weighted far : ℝ}
    (ht : 0 ≤ time) (hk : 0 < knot) (hklo : knot ≤ lo) (order : lo ≤ hi)
    (hw : 0 ≤ weighted) (hs : weighted / √knot ≤ speed) (hfar : √(2 * speed * height) ≤ far)
    (j : Fin 3) (point : ℝ → ℝ^2) (slope : D.Mode → ℝ → PerturbationState → ℝ)
    (flow : D.Mode → ℝ → PerturbationState) :
    let μ := volume.restrict (Ioc 0 time)
    let first m := D.solution m 0 - D.range P m
    let value (st : PerturbationState) u := st.component j (point u) * holderWeight j (point u)
    let mass m := atomFlowMass μ (first m) (D.jump m) (flow m)
    let regular m st := ContinuousOn (value st) (Icc lo hi) ∧
      DifferentiableOn ℝ (value st) (Ioo lo hi) ∧
      ∀ᵐ u, u ∈ Ioo lo hi → ‖deriv (value st) u‖ ≤ slope m u st
    (∀ m, ∀ u ∈ ({lo, hi} : Set ℝ), Integrable (fun s ↦ value (flow m s) u) μ) →
    (∀ m, ∀ st ∈ ({first m, D.jump m} : Set PerturbationState), regular m st ∧
      IntervalIntegrable (fun u ↦ slope m u st) volume lo hi) →
    (∀ m, Integrable (fun p : ℝ × ℝ ↦ slope m p.1 (flow m p.2))
      ((volume.restrict (Ioc lo hi)).prod μ)) →
    (∀ m, ∀ᵐ s ∂μ, regular m (flow m s)) →
    (∀ u ∈ ({lo, hi} : Set ℝ), ∑ m, coeff m * mass m (fun st ↦ |value st u|) ≤ height) →
    (∀ u ∈ Icc lo hi, (∑ m, coeff m * mass m (slope m u)) * √u ≤ weighted) →
    D.prefixEdgePrice P coeff time j (point lo) (point hi) flow ≤ far * √(hi - lo) := by
  intro μ first value mass regular ends atoms joint fibers heights speeds
  have displacement m st (hr : regular m st)
      (hint : IntervalIntegrable (fun u ↦ slope m u st) volume lo hi) :
      |value st lo - value st hi| ≤ ∫ u in lo..hi, slope m u st := by
    simpa only [Real.norm_eq_abs, abs_sub_comm (value st hi)] using
      norm_sub_le_integral_of_norm_deriv_le_of_le order hr.1 hr.2.1 hr.2.2 hint
  have root := D.prefixEdgePrice_le_common_root P coeff hn (height := 2 * height) (deriv := speed)
    ht order j point slope flow ends (fun m st hst ↦ (atoms m st hst).2) joint
    (fun m st hst ↦ displacement m st (atoms m st hst).1 (atoms m st hst).2)
  refine (root ?_ ?_ ?_).trans ?_
  · intro m
    filter_upwards [fibers m, (joint m).prod_left_ae] with s reg hint
    exact displacement m _ reg ((intervalIntegrable_iff_integrableOn_Ioc_of_le order).2 hint)
  · simp only [mul_add, Finset.sum_add_distrib, two_mul]
    exact add_le_add (heights lo (by simp)) (heights hi (by simp))
  · intro u hu
    have hku := hklo.trans hu.1
    have hroot := Real.sqrt_pos.2 (hk.trans_le hku)
    exact (((le_div_iff₀ hroot).2 (speeds u hu)).trans
      (div_le_div_of_nonneg_left hw (Real.sqrt_pos.2 hk) (Real.sqrt_le_sqrt hku))).trans hs
  · rw [show 2 * height * speed = 2 * speed * height by ring]
    exact mul_le_mul_of_nonneg_right hfar (Real.sqrt_nonneg _)

end Boussinesq.BoundaryBlowup
