module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# A fixed observation of a family near a simple zero

## Motivation
When does a common nonzero tangent force a positive observation uniform in the family?

## The idea
Choose one positive radius at which the absolute profile slope is above half its limit and
the error per unit radius is below one quarter. Subtraction leaves a fixed positive value.

## Main results
* `exists_uniform_abs_lower_of_tangent` (family): every collar contains a fixed observation.

## Relations
`Filter.Tendsto.abs` controls the slope. The application is a rescaled vorticity near the origin.

## What stays open
A bound for each member on its own collar does not give the uniform error used here.
-/

public section

open Filter Set
open scoped Topology

namespace PDE

/-- If a profile has a nonzero right tangent and a family differs from it by a uniformly
quadratic error, one point in every right collar gives a positive lower bound for every member.
The radius is chosen before the member of the family. -/
theorem exists_uniform_abs_lower_of_tangent {ι : Type*} {profile : ℝ → ℝ}
    {family : ι → ℝ → ℝ} {slope cost radius : ℝ} (hs : slope ≠ 0) (hr : 0 < radius)
    (tangent : Tendsto (fun r ↦ profile r / r) (𝓝[>] 0) (𝓝 slope))
    (error : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ idx, |family idx r - profile r| ≤ cost * r ^ 2) :
    ∃ r ∈ Ioo 0 radius, ∃ lower > 0, ∀ idx, lower ≤ |family idx r| := by
  have hs' := abs_pos.mpr hs
  have small : Tendsto (fun r : ℝ ↦ cost * r) (𝓝[>] 0) (𝓝 0) := by
    have continuous : ContinuousAt (fun r : ℝ ↦ cost * r) 0 :=
      continuousAt_const.mul continuousAt_id
    simpa only [mul_zero] using continuous.tendsto.mono_left
      (nhdsWithin_le_nhds (a := 0) (s := Ioi (0 : ℝ)))
  have points : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 radius ∧ |slope| / 2 < |profile r / r| ∧
      cost * r < |slope| / 4 ∧ ∀ idx, |family idx r - profile r| ≤ cost * r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr),
      tangent.abs.eventually_const_lt (show |slope| / 2 < |slope| by linarith),
      small.eventually_lt_const (show 0 < |slope| / 4 by linarith), error] with r hp hR hP hC hE
    exact ⟨⟨hp, hR⟩, hP, hC, hE⟩
  obtain ⟨r, hR, hP, hC, hE⟩ := points.exists
  refine ⟨r, hR, |slope| / 4 * r, mul_pos (by linarith) hR.1, fun idx ↦ ?_⟩
  rw [abs_div, abs_of_pos hR.1] at hP
  have large := (lt_div_iff₀ hR.1).1 hP
  have loss := mul_lt_mul_of_pos_right hC hR.1
  have triangle := abs_sub_le (profile r) (family idx r) 0
  rw [sub_zero, sub_zero, abs_sub_comm (profile r)] at triangle
  nlinarith [hE idx]

end PDE
