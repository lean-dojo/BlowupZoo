module

public import PDE.Analysis.Scalar.Inequalities.Basic
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rescaling a response with a fixed offset

## Motivation
How does a bound on the difference between a profile and a response change under rescaling?

## The idea
Separate the known difference from the untouched profile. If both response signs were checked,
their two inequalities instead bound the sum of the absolute values.

## Main results
* `abs_sub_mul_le_of_edge` (all): rescaling after one observation.
* `abs_sub_mul_le_of_symmetric_edges` (all): the sharper extrapolation after two observations.

* `weighted_fixed_add_scaled_le` (all): a common extended-real price for both charges.

## Relations
The assembled local residual uses both bounds in `profile_sub_scaled_residual_edge_bounds`.

## What stays open
Neither observation implies the one at the opposite sign.
-/

@[expose] public section

namespace PDE.Analysis

/-- Rescale an offset response using its observed distance from the fixed profile. -/
theorem abs_sub_mul_le_of_edge {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {profile response bound factor : 𝕜} (hf : 0 ≤ factor) (h : |profile - response| ≤ bound) :
    |profile - factor * response| ≤ factor * bound + |1 - factor| * |profile| := by
  calc |profile - factor * response|
      = |factor * (profile - response) + (1 - factor) * profile| := by congr 1; ring
    _ ≤ |factor * (profile - response)| + |(1 - factor) * profile| := abs_add_le ..
    _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_nonneg hf]; gcongr

/-- Checking the same response with both signs pays the profile only once under rescaling. -/
theorem abs_sub_mul_le_of_symmetric_edges {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {profile response bound factor : 𝕜} (hf : 0 ≤ factor)
    (hminus : |profile - response| ≤ bound) (hplus : |profile + response| ≤ bound) :
    |profile - factor * response| ≤ factor * bound - (factor - 1) * |profile| := by
  have hl : |profile| + |response| ≤ bound := by
    obtain ⟨hm, hp⟩ := abs_le.mp hminus
    obtain ⟨hs, ht⟩ := abs_le.mp hplus
    rcases le_total 0 profile with h | h <;> rcases le_total 0 response with k | k <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, k] <;> linarith
  calc |profile - factor * response| ≤ |profile| + |factor * response| := abs_sub _ _
    _ = |profile| + factor * |response| := by rw [abs_mul, abs_of_nonneg hf]
    _ ≤ factor * bound - (factor - 1) * |profile| := by linear_combination factor * hl

open scoped ENNReal

/-- A fixed absolute observation and a response bounded at scale `q ≥ 1` spend at most
`q` times their common normalized allowance. This includes zero weights and infinite prices. -/
theorem weighted_fixed_add_scaled_le {q w p v J : ℝ} {E : ℝ≥0∞} (hq : 1 ≤ q) (hw : 0 ≤ w)
    (he : ENNReal.ofReal |v| ≤ ENNReal.ofReal q * E)
    (hJ : ENNReal.ofReal w * (ENNReal.ofReal |p| + E) ≤ ENNReal.ofReal J) (hn : 0 ≤ J) :
    w * |p| + w * |v| ≤ q * J := by
  have hq0 := zero_le_one.trans hq
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq0 hn)).mp
  rw [← mul_add, ENNReal.ofReal_mul hw, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_mul hq0]
  calc _ ≤ ENNReal.ofReal w * (ENNReal.ofReal q * ENNReal.ofReal |p| + ENNReal.ofReal q * E) :=
          mul_le_mul' le_rfl (add_le_add ((one_mul _).symm.le.trans (mul_le_mul' hq1 le_rfl)) he)
       _ = ENNReal.ofReal q * (ENNReal.ofReal w * (ENNReal.ofReal |p| + E)) := by
          rw [← mul_add, mul_left_comm]
       _ ≤ _ := mul_le_mul' le_rfl hJ

end PDE.Analysis
