/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Definitions
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PDE.Common.Euclidean

/-!
# Rapid decay of compact smooth data

A smooth, compactly supported, divergence-free field satisfies the rapid-decay condition
`InitialVelocityConditionDecay` of the comparator challenge statement. Each derivative is continuous
with compact support, hence bounded, and vanishes outside a ball, so every weighted bound
`(1+|x|)^K ‖Dᵐ u₀(x)‖ ≤ C` holds. This connects the compactly supported limiting datum of the
construction to the hypotheses of the challenge statement.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Euler


/-- A smooth compactly supported divergence-free field satisfies the challenge's rapid-decay
initial condition. -/
theorem initialVelocityConditionDecay_of_compact
    (u₀ : ℝ^3 → ℝ^3) (hs : ContDiff ℝ ∞ u₀) (hc : HasCompactSupport u₀)
    (hd : ∀ x, divergence u₀ x = 0) : InitialVelocityConditionDecay u₀ := by
  refine ⟨⟨hd, hs⟩, ?_⟩
  intro m K
  let g : ℝ^3 → ℝ := fun x ↦ (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ m u₀ x‖
  have hpos (x : ℝ^3) : 0 < 1 + ‖x‖ := by positivity
  have hg : Continuous g :=
    ((continuous_const.add continuous_norm).rpow_const
      (fun x ↦ Or.inl (hpos x).ne')).mul
      ((hs.continuous_iteratedFDeriv (by simp)).norm)
  have hgc : HasCompactSupport g := (hc.iteratedFDeriv m).norm.mul_left
  obtain ⟨x₀, hx₀⟩ := hg.exists_forall_ge_of_hasCompactSupport hgc
  refine ⟨g x₀, fun x ↦ (le_div_iff₀ (Real.rpow_pos_of_pos (hpos x) K)).mpr ?_⟩
  simpa only [g, mul_comm] using hx₀ x

end Euler
