module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# A uniform circle mesh resolves a single harmonic

## Motivation
When does a discrete mean square bound the values between the sampling nodes?

## The idea
Double the phase in the squared cosine. The sum of the resulting harmonic vanishes exactly
when twice the positive frequency lies below the number of nodes.

## Main results
* `cos_sq_sum_uniform_nodes` (all): the sampled squared amplitude identity.
* `harmonic_abs_le_sample_price` (all): the sampled height bounds the full harmonic.

## Relations
Uses `Real.sin_mul_sum_cos`. The polar curvature calculation uses frequencies one and two.

## What stays open
Arbitrary sampled functions need not satisfy this estimate.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Approximation

open Finset Real

/-- Twice the discrete mean square of a resolved real harmonic gives its squared amplitude. -/
theorem cos_sq_sum_uniform_nodes (nodes freq : ℕ) (positiveFreq : 0 < freq)
    (resolved : 2 * freq < nodes) (phase amplitude : ℝ) :
    2 * ∑ idx ∈ range nodes, (amplitude * cos (2 * π * freq / nodes * idx + phase)) ^ 2 =
      nodes * amplitude ^ 2 := by
  have hn : (0 : ℝ) < nodes := by exact_mod_cast (by omega : 0 < nodes)
  have hf : (0 : ℝ) < freq := by exact_mod_cast positiveFreq
  have hr : 2 * (freq : ℝ) < nodes := by exact_mod_cast resolved
  let step := 2 * π * freq / nodes
  have hs : 0 < sin step := sin_pos_of_pos_of_lt_pi (by dsimp [step]; positivity) (by
    dsimp [step]; apply (div_lt_iff₀ hn).2; nlinarith [mul_lt_mul_of_pos_left hr pi_pos])
  have hh : (nodes : ℝ) * (2 * step) / 2 = (2 * freq : ℕ) * π := by
    dsimp [step]; push_cast; field_simp
  have hz := sin_mul_sum_cos nodes (2 * step) (2 * phase)
  rw [hh, sin_nat_mul_pi, zero_mul, show 2 * step / 2 = step by ring] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left hs.ne'
  change 2 * ∑ idx ∈ range nodes, (amplitude * cos (step * idx + phase)) ^ 2 = _
  calc
    _ = amplitude ^ 2 * ∑ idx ∈ range nodes, (1 + cos (2 * step * idx + 2 * phase)) := by
      rw [mul_sum, mul_sum]; apply sum_congr rfl; intro idx _
      rw [show 2 * step * idx + 2 * phase = 2 * (step * idx + phase) by ring, cos_two_mul]; ring
    _ = _ := by rw [sum_add_distrib, hz', add_zero]; simp [mul_comm]

/-- The sampled curvature price bounds each value, even between successive nodes. -/
theorem harmonic_abs_le_sample_price (nodes freq : ℕ) (positiveFreq : 0 < freq)
    (resolved : 2 * freq < nodes) {degree : ℝ} (hd : 1 ≤ degree) (phase amplitude angle : ℝ) :
    |amplitude * cos angle| ≤ √(2 * degree * (∑ idx ∈ range nodes,
      (amplitude * cos (2 * π * freq / nodes * idx + phase)) ^ 2) / nodes) := by
  have hn : (0 : ℝ) < nodes := by exact_mod_cast (by omega : 0 < nodes)
  calc
    _ = |amplitude| * |cos angle| := abs_mul ..
    _ ≤ |amplitude| := mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    _ ≤ _ := by
      apply Real.abs_le_sqrt
      rw [mul_comm 2 degree, mul_assoc, cos_sq_sum_uniform_nodes nodes freq positiveFreq resolved]
      apply (le_div_iff₀ hn).2
      nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg hn.le (sq_nonneg amplitude))]

end PDE.Analysis.Approximation
