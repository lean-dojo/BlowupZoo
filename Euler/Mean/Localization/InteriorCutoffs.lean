/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Harmonic.Energy.CutoffEnergy
import PDE.FDeriv.PartialDeriv.Norm

/-!
# Nested interior cutoffs

The Caccioppoli argument on the unit ball uses three fixed smooth bumps: the inner one equal to
one on `B_{1/2}` with support `B̄_{5/8}`, the middle one with support `B̄_{13/16}`, and the
outer one with support `B̄_{15/16}`. Each equals one on the support of the previous one. Their
derivative bounds are finite numbers fixed once, independent of the harmonic function. The bound
on pure second partial derivatives is LeanPDE's
`norm_iteratedPartialDeriv_le_norm_iteratedFDeriv`.

## Main definitions

* `derivativeBound`: a fixed bound on the `n`-th derivative of a cutoff.
* `innerCutoff`: the inner cutoff; `middleCutoff` and `outerCutoff` likewise.

## Main results

* `middle_one_on_inner_support`: each cutoff equals one on the support of the previous one.
* `outer_support_unitBall`: all three are supported in the open unit ball.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace PDE
open scoped ContDiff Gradient

/-- A smooth compactly supported function has bounded `n`th derivative. -/
private theorem derivative_bound_exists (f : ℝ^3 → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
  (hc.iteratedFDeriv n).exists_bound_of_continuous (hs.continuous_iteratedFDeriv (by simp))

/-- A chosen bound on the `n`th derivative of a smooth compactly supported function. -/
def derivativeBound (f : ℝ^3 → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) : ℝ :=
  max 1 (Classical.choose (derivative_bound_exists f hc hs n))

/-- The `n`th derivative is bounded by `derivativeBound`. -/
private theorem norm_iteratedFDeriv_le_derivativeBound (f : ℝ^3 → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ derivativeBound f hc hs n :=
  (Classical.choose_spec (derivative_bound_exists f hc hs n) x).trans (le_max_right _ _)

/-- The gradient is bounded by the first derivative bound. -/
theorem norm_gradient_le_derivativeBound (f : ℝ^3 → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (x : ℝ^3) : ‖∇ f x‖ ≤ derivativeBound f hc hs 1 := by
  have hn : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := (toDual ℝ ℝ^3).symm.norm_map _
  rw [hn, ← norm_iteratedFDeriv_one]
  exact norm_iteratedFDeriv_le_derivativeBound f hc hs 1 x

/-- Pure second partial derivatives are bounded by the second derivative bound. -/
theorem abs_secondPartial_le_derivativeBound (f : ℝ^3 → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (i : Fin 3) (x : ℝ^3) :
    |∂[i] ∂[i] f x| ≤ derivativeBound f hc hs 2 :=
  (norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [i, i] (hs.contDiffAt.of_le (by simp))).trans
    (norm_iteratedFDeriv_le_derivativeBound f hc hs 2 x)

/-- The inner bump, with radii `1/2` and `5/8`. -/
def innerBump : ContDiffBump (0 : ℝ^3) := ⟨1/2, 5/8, by norm_num, by norm_num⟩
/-- The middle bump, with radii `3/4` and `13/16`. -/
def middleBump : ContDiffBump (0 : ℝ^3) := ⟨3/4, 13/16, by norm_num, by norm_num⟩
/-- The outer bump, with radii `7/8` and `15/16`. -/
def outerBump : ContDiffBump (0 : ℝ^3) := ⟨7/8, 15/16, by norm_num, by norm_num⟩

/-- The inner cutoff function. -/
def innerCutoff : ℝ^3 → ℝ := innerBump
/-- The middle cutoff function. -/
def middleCutoff : ℝ^3 → ℝ := middleBump
/-- The outer cutoff function. -/
def outerCutoff : ℝ^3 → ℝ := outerBump

/-- The inner cutoff is smooth. -/
theorem contDiff_innerCutoff : ContDiff ℝ ∞ innerCutoff := innerBump.contDiff
/-- The middle cutoff is smooth. -/
theorem contDiff_middleCutoff : ContDiff ℝ ∞ middleCutoff := middleBump.contDiff
/-- The outer cutoff is smooth. -/
theorem contDiff_outerCutoff : ContDiff ℝ ∞ outerCutoff := outerBump.contDiff
/-- The inner cutoff has compact support. -/
theorem inner_compact : HasCompactSupport innerCutoff := innerBump.hasCompactSupport
/-- The middle cutoff has compact support. -/
theorem middle_compact : HasCompactSupport middleCutoff := middleBump.hasCompactSupport
/-- The outer cutoff has compact support. -/
theorem outer_compact : HasCompactSupport outerCutoff := outerBump.hasCompactSupport

/-- The inner cutoff has support `B̄_{5/8}`. -/
private theorem inner_support : tsupport innerCutoff = Metric.closedBall 0 (5/8 : ℝ) :=
  innerBump.tsupport_eq
/-- The middle cutoff has support `B̄_{13/16}`. -/
private theorem middle_support : tsupport middleCutoff = Metric.closedBall 0 (13/16 : ℝ) :=
  middleBump.tsupport_eq
/-- The outer cutoff has support `B̄_{15/16}`. -/
private theorem outer_support : tsupport outerCutoff = Metric.closedBall 0 (15/16 : ℝ) :=
  outerBump.tsupport_eq

/-- The inner cutoff takes values in `[-1, 1]`. -/
theorem abs_inner_le_one (x : ℝ^3) : |innerCutoff x| ≤ 1 := by
  change |innerBump x| ≤ 1
  rw [abs_of_nonneg innerBump.nonneg]
  exact innerBump.le_one

/-- The inner cutoff equals one on `B̄_{1/2}`. -/
theorem inner_one_on_halfBall {x : ℝ^3} (hx : x ∈ Metric.closedBall 0 (1 / 2 : ℝ)) :
    innerCutoff x = 1 := innerBump.one_of_mem_closedBall hx

/-- The middle cutoff equals one on the support of the inner cutoff. -/
theorem middle_one_on_inner_support {x : ℝ^3} (hx : x ∈ tsupport innerCutoff) :
    middleCutoff x = 1 := by
  rw [inner_support] at hx
  exact middleBump.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by norm_num [middleBump]) hx)

/-- The outer cutoff equals one on the support of the middle cutoff. -/
theorem outer_one_on_middle_support {x : ℝ^3} (hx : x ∈ tsupport middleCutoff) :
    outerCutoff x = 1 := by
  rw [middle_support] at hx
  exact outerBump.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by norm_num [outerBump]) hx)

/-- The outer cutoff equals one on the support of the inner cutoff. -/
theorem outer_one_on_inner_support {x : ℝ^3} (hx : x ∈ tsupport innerCutoff) :
    outerCutoff x = 1 := by
  rw [inner_support] at hx
  exact outerBump.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by norm_num [outerBump]) hx)

/-- The outer cutoff is supported in the open unit ball. -/
theorem outer_support_unitBall : tsupport outerCutoff ⊆ Metric.ball 0 (1 : ℝ) := by
  rw [outer_support]
  exact Metric.closedBall_subset_ball (by norm_num)

/-- The middle cutoff is supported in the open unit ball. -/
theorem middle_support_unitBall : tsupport middleCutoff ⊆ Metric.ball 0 (1 : ℝ) := by
  rw [middle_support]
  exact Metric.closedBall_subset_ball (by norm_num)

end EulerMeanHarmonic
