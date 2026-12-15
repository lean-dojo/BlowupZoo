/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import PDE.Fluid.HalfPlaneSystem.Law
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The forcing coefficient of the wall

## Motivation

The general local theory of the half-plane system takes a forcing coefficient that is smooth
with bounded derivatives on the whole plane. The coefficient `r⁻⁴` of the Euler equations near
the wall is singular on the axis. Which coefficient does the local theory near the wall use?
(step 1 of the Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

In the inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder with
a solid wall, the swirl supplies a source for the vorticity; it is not an external force. In wall
coordinates `(x, y) = (z, 1 - r)` this source is `r⁻⁴ ∂ₓθ`. The coefficient `r⁻⁴` is singular
on the axis `y = 1`; the local theory only uses it near the support of the data. The forcing
coefficient of the wall is

```text
wallCoefficient = 1 + χ (r⁻⁴ - 1),
```

with `χ` a smooth bump equal to one on the closed disc of radius `1/2` and vanishing outside the
disc of radius `3/4`, where `r ≥ 1/4`. It equals `r⁻⁴` on the closed disc of radius `1/2`, and
it is smooth with bounded derivatives of every order, since the correction `χ (r⁻⁴ - 1)` is
smooth with compact support.

## Main results

* `wallCoefficient`: the forcing coefficient (definition), built from the bump
  `coefficientCutoffBump` and the correction `wallCoefficientCorrection`.
* `wallCoefficient_eq`: it is `r⁻⁴` at **all** points of the closed disc of radius `1/2`.
* `wallCoefficientBound`: bounds of its derivatives of every order (definition by choice; the
  numbers are not computed).
* `isForcingCoefficient_wallCoefficient`: the coefficient satisfies
  `HalfPlaneSystem.IsForcingCoefficient` with these bounds (**one example** of a forcing
  coefficient, the one of the cylinder).

## Relations

`HalfPlaneSystem.IsForcingCoefficient` is defined in `Law.lean` of the folder
`PDE/Fluid/HalfPlaneSystem`. The bounds of the derivatives of the correction come from the
compact support.

The local theory near the wall is the half-plane system with the velocity law `wallLaw` and
this coefficient: `WellPosedness.lean`, `WellPosednessSolution.lean`,
`WellPosednessUniqueness.lean`, `WellPosednessContinuation.lean` and
`WellPosednessSymmetry.lean` use it, with `wallCoefficient_eq` to return to the coefficient
`r⁻⁴` where the solution is supported. `Normalization/OriginJets.lean`,
`Stability/StateEvolution.lean` and `Stability/OriginJetEvolution.lean` use the same facts for
the jets at the origin.

## What stays open

The bounds `wallCoefficientBound k` are not computed. Outside the disc of radius `1/2` the
coefficient is not `r⁻⁴`; the solutions of the local theory are supported inside that disc.
-/

@[expose] public noncomputable section

open Set Filter Metric
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- The bump function of the coefficient: one on the closed disc of radius `1/2`, zero outside the
disc of radius `3/4`. -/
def coefficientCutoffBump : ContDiffBump (0 : ℝ^2) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The correction `χ (r⁻⁴ - 1)` of the forcing coefficient. -/
def wallCoefficientCorrection (x : ℝ^2) : ℝ :=
  coefficientCutoffBump x * ((radius 1 x)⁻¹ ^ 4 - 1)

/-- **The forcing coefficient of the wall**: `1 + χ (r⁻⁴ - 1)`. -/
def wallCoefficient (x : ℝ^2) : ℝ :=
  1 + wallCoefficientCorrection x

/-- The correction vanishes outside the disc of radius `3/4`. -/
theorem wallCoefficientCorrection_eq_zero {x : ℝ^2} (hx : 3 / 4 ≤ ‖x‖) :
    wallCoefficientCorrection x = 0 := by
  rw [wallCoefficientCorrection,
    coefficientCutoffBump.zero_of_le_dist (by simpa [coefficientCutoffBump] using hx), zero_mul]

/-- The correction is smooth. -/
theorem contDiff_wallCoefficientCorrection :
    ContDiff ℝ (⊤ : ℕ∞) wallCoefficientCorrection := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (x 1) 1 with hx | hx
  · have hr : ContDiffAt ℝ (⊤ : ℕ∞) (radius 1) x :=
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiff_piLp_apply (p := 2)).contDiffAt))
    have hr0 : radius 1 x ≠ 0 := by
      rw [radius]
      linarith
    exact coefficientCutoffBump.contDiffAt.mul (((hr.inv hr0).pow 4).sub contDiffAt_const)
  · have hnorm : 3 / 4 < ‖x‖ := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hnorm)
      fun y hy ↦ wallCoefficientCorrection_eq_zero (le_of_lt hy))

/-- The correction has compact support. -/
theorem hasCompactSupport_wallCoefficientCorrection :
    HasCompactSupport wallCoefficientCorrection :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) (3 / 4)) fun x hx ↦
    wallCoefficientCorrection_eq_zero (le_of_lt (by simpa using hx))

/-- The bounds of the derivatives of the correction. -/
theorem exists_norm_iteratedFDeriv_wallCoefficientCorrection_le (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i ≤ k, ∀ x : ℝ^2, ‖iteratedFDeriv ℝ i wallCoefficientCorrection x‖ ≤ c :=
  hasCompactSupport_wallCoefficientCorrection.exists_bound_iteratedFDeriv
    contDiff_wallCoefficientCorrection k

/-- The bounds `1 + c_k` of the derivatives of order `k` of the forcing coefficient. -/
def wallCoefficientBound (k : ℕ) : ℝ :=
  1 + (exists_norm_iteratedFDeriv_wallCoefficientCorrection_le k).choose

/-- **The forcing coefficient of the wall is `r⁻⁴`** on the closed disc of radius `1/2`. -/
theorem wallCoefficient_eq {x : ℝ^2} (hx : ‖x‖ ≤ 1 / 2) :
    wallCoefficient x = 1 / radius 1 x ^ 4 := by
  rw [wallCoefficient, wallCoefficientCorrection,
    coefficientCutoffBump.one_of_mem_closedBall (by simpa [coefficientCutoffBump] using hx),
    one_mul, add_sub_cancel, inv_pow, one_div]

/-- **The forcing coefficient of the wall is smooth with bounded derivatives.** This is the
hypothesis on the coefficient in the local theory of the half-plane system. Proof: the
coefficient is one plus a smooth function with compact support, whose derivatives of every
order are bounded. -/
theorem isForcingCoefficient_wallCoefficient :
    HalfPlaneSystem.IsForcingCoefficient wallCoefficient wallCoefficientBound where
  contDiff := contDiff_const.add contDiff_wallCoefficientCorrection
  norm_iteratedFDeriv_le k x := by
    obtain ⟨-, hc⟩ := (exists_norm_iteratedFDeriv_wallCoefficientCorrection_le k).choose_spec
    have hsplit : wallCoefficient = (fun _ ↦ (1 : ℝ)) + wallCoefficientCorrection := rfl
    rw [hsplit, iteratedFDeriv_add_apply contDiffAt_const
      (contDiff_wallCoefficientCorrection.of_le (by exact_mod_cast le_top)).contDiffAt,
      wallCoefficientBound]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hc k le_rfl x))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero]
      exact zero_le_one

end Euler.BoundaryBlowup
