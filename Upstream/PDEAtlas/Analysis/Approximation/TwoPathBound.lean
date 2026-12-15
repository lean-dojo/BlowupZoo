module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.ENNReal.Inv

/-!
# Comparing direct and broken paths

## Motivation
Can a pairwise table charge less when a segment is split at a different point?

## The idea
Apply the same bound before and after each intermediate point and take the least of the costs.

## Main results
* `edist_le_twoPathBound` (all): the least cost of a direct path and two broken paths suffices.

* `min_broken_cost_eq_max_contrast` (all): the exact cheaper cost for one scalar field.
* `weighted_add_min_iSup_twoPathBound_le` (all): one uniform budget for both legs.

## Relations
The `edist_triangle` inequality also applies when the table values are infinite.

## What stays open
The bound does not assert that a path realizes the actual difference.
-/

@[expose] public section

namespace PDE.Analysis

open scoped ENNReal

/-- The least table cost of going directly or via either intermediate point. -/
noncomputable def twoPathBound {X : Type*} (B : X → X → ℝ≥0∞) (x z p q : X) : ℝ≥0∞ :=
  min (B x z) (min (B x p + B p z) (B x q + B q z))

/-- A common scaled distance table bounds the direct distance by the scaled least path cost. -/
theorem edist_le_twoPathBound {X Y : Type*} [PseudoEMetricSpace Y] {F : X → Y}
    {D : Set X} {B : X → X → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ D, ∀ b ∈ D, edist (F a) (F b) ≤ c * B a b)
    {x z p q : X} (hx : x ∈ D) (hz : z ∈ D) (hp : p ∈ D) (hq : q ∈ D) :
    edist (F x) (F z) ≤ c * twoPathBound B x z p q := by
  have leg m (hm : m ∈ D) := (edist_triangle (F x) (F m) (F z)).trans
    (add_le_add (h x hx m hm) (h m hm z hz))
  simp only [twoPathBound, mul_min_of_nonneg _ _ (show 0 ≤ c from zero_le), mul_add]
  exact le_min (h x hx z hz) (le_min (leg p hp) (leg q hq))

/-- Two legs of the same real-valued path are priced by its direct difference and its
second difference. Keeping the cheaper corner does not change the direct difference. -/
theorem min_broken_cost_eq_max_contrast {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (x z p q : 𝕜) :
    min (|x - p| + |p - z|) (|x - q| + |q - z|) =
      max |x - z| (min |x - 2 * p + z| |x - 2 * q + z|) := by
  have leg (m : 𝕜) : |x - m| + |m - z| = max |x - z| |x - 2 * m + z| := by
    simp only [abs_eq_max_neg, ← max_add_add_left, ← max_add_add_right]
    grind
  rw [leg p, leg q, max_min_distrib_left]

/-- A profile distance and a family of evolving edge prices fit one budget whenever the
two complete paths, including both costs on each leg, fit it at every time. -/
theorem weighted_add_min_iSup_twoPathBound_le {X Y ι : Type*} [Nonempty ι] [PseudoEMetricSpace Y]
    (profile : X → Y) (price : ι → X → X → ℝ≥0∞) (x z p q : X) (weight other cap : ℝ≥0∞)
    (hc : ∀ t, let leg := fun a b ↦ edist (profile a) (profile b) + price t a b
      weight * min (leg x p + leg p z) (leg x q + leg q z) ≤ cap) :
    weight * (edist (profile x) (profile z) +
        min other (⨆ t, twoPathBound (price t) x z p q)) ≤ cap := by
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (min_le_right ..))).trans ?_
  rw [ENNReal.add_iSup, ENNReal.mul_iSup]
  refine iSup_le fun t ↦ (mul_le_mul' le_rfl (le_min ?_ ?_)).trans (hc t)
  · exact (add_le_add (edist_triangle _ (profile p) _)
      ((min_le_right ..).trans (min_le_left ..))).trans_eq
      (add_add_add_comm ..)
  · exact (add_le_add (edist_triangle _ (profile q) _)
      ((min_le_right ..).trans (min_le_right ..))).trans_eq
      (add_add_add_comm ..)

end PDE.Analysis
