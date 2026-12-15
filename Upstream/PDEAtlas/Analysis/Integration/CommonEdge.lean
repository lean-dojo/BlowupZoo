module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute edge costs for a family of observations

## Motivation
Can a single spatial derivative budget price absolute increments before integration over samples?

## The idea
Integrate the endpoint triangle inequality. Independently integrate the segment inequality and
use Fubini to add the derivative prices at one spatial coordinate before moving along the edge.

## Main results
* `integral_abs_edge_le_masses` (all): both bounds for the absolute increments of the samples.
* `atomFlowMass_edge_le` (all): include two independently priced atoms with the flow.
* `sum_edge_le_common_root` (all): interpolate after summation with nonnegative coefficients.

## Relations
Uses `MeasureTheory.integral_integral_swap` and the endpoint triangle inequality.

## What stays open
The derivative prices have to cover the whole segment, not just its endpoints.
-/

public noncomputable section

namespace PDE.Analysis

open MeasureTheory Set

/-- Absolute sample increments cost at most the combined endpoint masses or the integrated
directional derivative mass. The derivative cap need not be uniform in the sample variable. -/
theorem integral_abs_edge_le_masses {Sample : Type*} [MeasurableSpace Sample]
    {μ : Measure Sample} [SFinite μ] {lo hi : ℝ} (order : lo ≤ hi)
    {left right : Sample → ℝ} (hl : Integrable left μ) (hr : Integrable right μ)
    (slope : ℝ → Sample → ℝ)
    (hj : Integrable (Function.uncurry slope) ((volume.restrict (Ioc lo hi)).prod μ))
    (hedge : ∀ᵐ s ∂μ, |left s - right s| ≤ ∫ u in lo..hi, slope u s) :
    (∫ s, |left s - right s| ∂μ) ≤ (∫ s, |left s| ∂μ) + ∫ s, |right s| ∂μ ∧
    (∫ s, |left s - right s| ∂μ) ≤ ∫ u in lo..hi, ∫ s, slope u s ∂μ := by
  constructor
  · rw [← integral_add hl.abs hr.abs]
    exact integral_mono (hl.sub hr).abs (hl.abs.add hr.abs) fun s ↦ abs_sub _ _
  · simp only [intervalIntegral.integral_of_le order] at hedge ⊢
    rw [integral_integral_swap hj]
    exact integral_mono_ae (hl.sub hr).abs hj.integral_prod_right hedge

/-- Applying an observation to two atoms and a distributed density, without cancellation
between separately sampled contributions when the observation is nonnegative. -/
@[expose] def atomFlowMass {Sample State : Type*} [MeasurableSpace Sample] (μ : Measure Sample)
    (first last : State) (flow : Sample → State) (observe : State → ℝ) : ℝ :=
  observe first + observe last + ∫ s, observe (flow s) ∂μ

/-- The same-coordinate estimate with two extra point masses, as required for a stopped
convolution with initial mismatch and stopping jump. The derivative integrals add exactly. -/
theorem atomFlowMass_edge_le {Sample State : Type*} [MeasurableSpace Sample] {μ : Measure Sample}
    [SFinite μ] {lo hi : ℝ} (order : lo ≤ hi) (first last : State) (flow : Sample → State)
    (left right : State → ℝ) (slope : ℝ → State → ℝ)
    (hl : Integrable (fun s ↦ left (flow s)) μ) (hr : Integrable (fun s ↦ right (flow s)) μ)
    (hfirst : IntervalIntegrable (fun u ↦ slope u first) volume lo hi)
    (hlast : IntervalIntegrable (fun u ↦ slope u last) volume lo hi)
    (hj : Integrable (fun p : ℝ × Sample ↦ slope p.1 (flow p.2))
      ((volume.restrict (Ioc lo hi)).prod μ))
    (step : ∀ state ∈ ({first, last} : Set State),
      |left state - right state| ≤ ∫ u in lo..hi, slope u state)
    (hflow : ∀ᵐ s ∂μ, |left (flow s) - right (flow s)| ≤ ∫ u in lo..hi, slope u (flow s)) :
    let mass := atomFlowMass μ first last flow
    let cost := mass (fun state ↦ |left state - right state|)
    cost ≤ mass (fun state ↦ |left state|) + mass (fun state ↦ |right state|) ∧
    cost ≤ ∫ u in lo..hi, mass (slope u) := by
  have obs := integral_abs_edge_le_masses order hl hr (fun u s ↦ slope u (flow s)) hj
    hflow
  dsimp only [atomFlowMass]
  constructor
  · linarith only [obs.1, abs_sub (left first) (right first), abs_sub (left last) (right last)]
  · have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le order).2 hj.integral_prod_left
    rw [intervalIntegral.integral_add (hfirst.add hlast) hm,
      intervalIntegral.integral_add hfirst hlast]
    exact add_le_add (add_le_add (step first (by simp)) (step last (by simp))) obs.2

/-- A finite sum of absolute edge costs uses the two summed endpoint prices and one summed
directional slope budget. Interpolating after the sum costs no extra factor for the modes. -/
theorem sum_edge_le_common_root {Mode : Type*} [Fintype Mode] {lo hi : ℝ} (order : lo ≤ hi)
    (cost left right coeff : Mode → ℝ) (slope : Mode → ℝ → ℝ) {height deriv : ℝ}
    (hn : ∀ m, 0 ≤ coeff m) (hc : ∀ m, 0 ≤ cost m)
    (hh : ∀ m, cost m ≤ left m + right m) (hd : ∀ m, cost m ≤ ∫ u in lo..hi, slope m u)
    (hiSlope : ∀ m, IntervalIntegrable (slope m) volume lo hi)
    (hheight : ∑ m, coeff m * (left m + right m) ≤ height)
    (hderiv : ∀ u ∈ Icc lo hi, ∑ m, coeff m * slope m u ≤ deriv) :
    (∑ m, coeff m * cost m) ≤ √(height * deriv) * √(hi - lo) := by
  have hnCost := Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ mul_nonneg (hn m) (hc m)
  have hcost := (Finset.sum_le_sum (s := Finset.univ) fun m _ ↦
    mul_le_mul_of_nonneg_left (hh m) (hn m)).trans hheight
  have hiSum : ∀ m ∈ Finset.univ, IntervalIntegrable (fun u ↦ coeff m * slope m u) volume lo hi :=
    fun m _ ↦ (hiSlope m).const_mul _
  have slopeCost : (∑ m, coeff m * cost m) ≤ (hi - lo) * deriv := by
    calc _ ≤ ∑ m, coeff m * ∫ u in lo..hi, slope m u :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hd m) (hn m)
         _ = ∫ u in lo..hi, ∑ m, coeff m * slope m u := by
            rw [intervalIntegral.integral_finsetSum hiSum]
            simp only [intervalIntegral.integral_const_mul]
         _ ≤ ∫ _ in lo..hi, deriv := intervalIntegral.integral_mono_on order
            (by convert IntervalIntegrable.sum _ hiSum using 1; ext u; simp)
            intervalIntegrable_const hderiv
         _ = _ := by simp
  have hprod := mul_le_mul hcost slopeCost hnCost (hnCost.trans hcost)
  rw [← Real.sqrt_mul' _ (sub_nonneg.mpr order)]
  exact Real.le_sqrt_of_sq_le (by nlinarith only [hprod])

end PDE.Analysis
