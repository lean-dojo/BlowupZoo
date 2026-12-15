module

public import PDE.FDeriv.PartialDeriv.Slices
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Signed derivative bounds across one cell seam

## Motivation
How does a one-sided derivative bound pay for the increment across two adjacent cells?

## The idea
Apply the scalar mean value theorem separately on either side of the seam. A cell of
zero traversal length pays nothing; no derivative at the seam is needed.

## Main results
* `PDE.signed_sub_le_on_split` (all): the weighted price on a split unit interval.
* `PDE.signed_coordinate_sub_le` (all): its form in terms of the physical partial derivative.

## Relations
Uses `exists_deriv_eq_slope` and `PDE.hasDerivAt_comp_coordinateLine`. The two-path
gap estimate applies this comparison separately to each leg and output component.

## What stays open
The derivative enclosures and continuity across the seam are inputs.
-/

public section

namespace PDE

open Set

/-- Bound a signed increment by the traversal-length average of two derivative caps.
The scalar multiplier need not be positive, and either piece can be empty. -/
theorem signed_sub_le_on_split {f : ℝ → ℝ} {seam weight : ℝ} (price : Bool → ℝ)
    (hs : seam ∈ Icc 0 1) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ (side : Bool) t, t ∈ (if side then Ioo 0 seam else Ioo seam 1) →
      ∃ d, HasDerivAt f d t ∧ weight * d ≤ price side) :
    weight * (f 1 - f 0) ≤ seam * price true + (1 - seam) * price false := by
  have piece {a b cost : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (hcap : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ weight * d ≤ cost) :
      weight * (f b - f a) ≤ (b - a) * cost := by
    obtain heq | hlt := eq_or_lt_of_le hab
    · simp [heq]
    have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun t ht ↦
      (hcap t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, slope⟩ := exists_deriv_eq_slope f hlt (hc.mono (Icc_subset_Icc ha hb)) hdiff
    obtain ⟨d, hder, hprice⟩ := hcap t ht
    rw [hder.deriv] at slope
    rw [← (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp slope, ← mul_assoc, mul_comm (b - a)]
    exact mul_le_mul_of_nonneg_right hprice (sub_nonneg.mpr hab)
  have left := piece le_rfl hs.1 hs.2 (hd true)
  have right := piece hs.1 hs.2 le_rfl (hd false)
  linarith only [left, right]

/-- A directional derivative enclosure gives a signed leg price even for a decreasing
or constant coordinate. The two pieces may use different enclosures. -/
theorem signed_coordinate_sub_le {n : ℕ} (field : ℝ^n → ℝ) (axis : Fin n)
    (start : ℝ^n) (stop weight seam : ℝ) (price : Bool → ℝ) (hs : seam ∈ Icc 0 1) :
    let step := stop - start axis
    let atTime := fun t : ℝ ↦ coordinateLine axis start (start axis + t * step)
    ContinuousOn (field ∘ atTime) (Icc 0 1) →
    (∀ (side : Bool) t, t ∈ (if side then Ioo 0 seam else Ioo seam 1) →
      DifferentiableAt ℝ field (atTime t) ∧
      weight * ((∂[axis] field) (atTime t) * step) ≤ price side) →
    weight * (field (coordinateLine axis start stop) - field start) ≤
      seam * price true + (1 - seam) * price false := by
  intro step atTime hc hd
  have bound := signed_sub_le_on_split (weight := weight) price hs hc (by
    intro side t ht
    obtain ⟨hfield, hprice⟩ := hd side t ht
    have hparam : HasDerivAt (fun u : ℝ ↦ start axis + u * step) step t := by
      simpa using ((hasDerivAt_id t).mul_const step).const_add (start axis)
    exact ⟨_, (hasDerivAt_comp_coordinateLine axis start _ hfield).comp t hparam, hprice⟩)
  simpa [atTime, step] using bound

end PDE
