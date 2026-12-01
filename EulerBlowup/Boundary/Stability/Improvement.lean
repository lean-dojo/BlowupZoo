/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Persistence

/-!
# The margins of the bootstrap assumptions

## Motivation

Assumption 2 of the Euler bootstrap says that the flow points outward on the circle
`|x| = ν/2`. By how much does it point outward once the velocity grows sublinearly? (step 4 of
the Euler outline, the improvement of the assumption on the outflow; questions `bb-steps` and
`bb-euler`)

## The idea

Two elementary consequences of the sublinear growth (6.115) of the velocity, Part I, Section 6.5:

* on the circle `|x| = ν/2` the flow points outward with a margin,
  `(c̄_l x + u) · x ≥ c̄_l |x|² - |u| |x| ≥ c̄_l ν² / 8` once `A ν^(1 - δ_u) ≤ c̄_l ν / 4`, which
  improves Assumption 2;
* the support size bounds the support (`IsRescaledSolutionOn.eq_zero_of_supportSize_lt_norm`,
  `IsRescaledSolutionOn.eq_zero_of_scale_mul_lt` in `SupportTransport.lean`), so Assumption 1'
  gives the a priori support radius `4⁻⁶ / C_l` of the support control.

## Main results

* `SplitHistory.le_outflow`: `(c x + u) · x ≥ c ν² / 8` on the circle `|x| = ν/2` of the closed
  upper half-plane (all split histories and times at which `c_l = c` and the velocity is at
  most `A (1 + |x|)^(1 - δ_u)` on the circle, with `ν ≥ 2` and `A ν^(1 - δ_u) ≤ c ν / 4`).
* `supportSize_zero_le`: the support size at time zero is at most the support size at every
  time (all fields and scales).

## Relations

`SplitHistory.outflow` is defined in `Persistence.lean`, where Assumption 2 is restated as its
positivity (`SplitHistory.isOutgoing_iff`). `exists_isGlobalWallSolution` (`Closing.lean`) uses
`SplitHistory.le_outflow` for the margin `c̄_l ν²/8` in the persistence of Assumption 2, and
`supportSize_zero_le` to keep `S(t) ≥ ν`. The second item of the idea is proved in
`SupportTransport.lean` and used in `Continuity.lean`.

## What stays open

The growth bound of the velocity on the circle is a hypothesis of `SplitHistory.le_outflow`;
`exists_velocityGrowth` (`SublinearVelocity.lean`) proves it. The inequality
`A ν^(1 - δ_u) ≤ c ν / 4` is a condition on `ν`, chosen in `exists_closing_parameters`
(`Closing.lean`).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- The support size at time zero is at most the support size at later times. -/
theorem supportSize_zero_le (sol : VorticityStreamFields) (scale : ℝ → ℝ) (t : ℝ) :
    supportSize sol 2 scale 0 ≤ supportSize sol 2 scale t := by
  unfold supportSize
  exact max_le_max (max_le (le_max_right _ _) (le_max_right _ _)) le_rfl

/-- On a circle in the closed upper half-plane, `‖x‖² = x₀² + x₁²`. -/
private theorem norm_sq_eq (x : ℝ^2) : ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq]

/-- `|u₀ x₀ + u₁ x₁| ≤ ‖u‖ ‖x‖`. -/
private theorem abs_dot_le (u x : ℝ^2) : |u 0 * x 0 + u 1 * x 1| ≤ ‖u‖ * ‖x‖ := by
  have h := abs_real_inner_le_norm u x
  have he : inner ℝ u x = u 0 * x 0 + u 1 * x 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rwa [he] at h

/-- **The outward margin on the circle `|x| = ν/2`** (Part I, Section 6.5): if `c_l = c`,
`ν ≥ 2`, `A ν^(1 - δ_u) ≤ c ν / 4` and the velocity grows at most like
`A (1 + |x|)^(1 - δ_u)` on the circle, then `(c x + u) · x ≥ c ν² / 8` there. This improves
Assumption 2 from positivity to a margin, which the continuity argument of the closing needs.
Proof: `(c x + u) · x = c |x|² + u · x`, `|u · x| ≤ |u| |x|` and `|u| ≤ A ν^(1 - δ_u) ≤ c ν / 4`
since `1 + |x| ≤ ν`. -/
theorem SplitHistory.le_outflow {S : SplitHistory} {c A δu ν t : ℝ} (hcl : S.cl t = c)
    (hA : 0 ≤ A) (hν : 2 ≤ ν) (hδu : δu ≤ 1) (hAν : A * ν ^ (1 - δu) ≤ c * ν / 4)
    (hg : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 → ‖S.velocity t x‖ ≤ A * (1 + ‖x‖) ^ (1 - δu))
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxν : ‖x‖ = ν / 2) : c * ν ^ 2 / 8 ≤ S.outflow t x := by
  set u := S.velocity t x with hu
  have hout : S.outflow t x = c * ‖x‖ ^ 2 + (u 0 * x 0 + u 1 * x 1) := by
    rw [norm_sq_eq]
    simp only [SplitHistory.outflow, hcl, hu, SplitHistory.velocity]
    ring
  have hgx := hg x hx hxν
  have hpow : (1 + ‖x‖) ^ (1 - δu) ≤ ν ^ (1 - δu) :=
    Real.rpow_le_rpow (by positivity) (by rw [hxν]; linarith) (by linarith)
  have hgx' : ‖u‖ ≤ c * ν / 4 :=
    hgx.trans ((mul_le_mul_of_nonneg_left hpow hA).trans hAν)
  have hdot := abs_dot_le u x
  rw [hout, hxν]
  rw [hxν] at hdot
  have : -(‖u‖ * (ν / 2)) ≤ u 0 * x 0 + u 1 * x 1 := by
    have := neg_abs_le (u 0 * x 0 + u 1 * x 1)
    linarith
  nlinarith [norm_nonneg u]

end Euler.BoundaryBlowup
