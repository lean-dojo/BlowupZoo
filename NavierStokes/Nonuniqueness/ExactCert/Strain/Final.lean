/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Rows
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Outer
public import NavierStokes.Nonuniqueness.Exact.Compensation.Fluid
import FloatLib.Tactic.Interval

/-!
# The bound (4.71) outside the ball, for the November data

## Motivation

Does the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) hold outside the ball
of radius `32`, where `Q` vanishes, for the profile of the November data, with no hypothesis?

## The idea

Yes. The kernel has run the tests of the 1,411 rows of the mesh (`Strain.rowTest_all`), and
`Strain.outer_of_rowTests` turns them into the bound `-0.178 |w|²` of the form of the frame
matrix of `∇Ū` for `β ≥ 869 π / 2820` (`Strain.outer_lower`). The row `869` is not outside the
ball:
`869 π / 2820 ≤ arctan (32 / 22)`. So the bound holds for `r = 22 tan β ≥ 32`, with room
against `-η₁ = -0.1909`.

## Main results

* `November.Strain.outer_lower` (one example, the November profile):
  `-0.178 |w|² ≤ ∑ wᵢ wⱼ Gᵢⱼ(β, θ)` for `β ∈ [869 π / 2820, π/2]`, `θ ∈ [0, π/2]` and every `w`.
  No hypothesis.
* `November.strain_compensation_outer` (one example, the November profile): the outer hypothesis of
  `November.strain_compensation_of_beta`, `-η₁ |w|² ≤ ∑ wᵢ wⱼ Gᵢⱼ(β, θ)` for
  `β ∈ [arctan(32/22), π/2]`, `θ ∈ [0, π/2]` and every `w`. No hypothesis.
* `November.strain_compensation_of_inner` (one example, the November data): (4.71) from its bound
  inside the ball alone. Conditional: the bound inside the ball is a hypothesis.

## Relations

`Strain.rowTest_all` (`Strain/Rows.lean`), `Strain.outer_of_rowTests`
(`Strain/Outer.lean`), `November.strain_compensation_of_beta` (`Exact/Compensation/Fluid.lean`). The
statement `StrainCompensation` is that of `Ball/NovemberSetting.lean`.

## What stays open

Nothing for (4.71). The bound inside the ball, the hypothesis of
`November.strain_compensation_of_inner`, is needed only for `β ≤ 869 π / 2820`
(`November.strain_compensation_of_inner_rows`, `Exact/Compensation/FluidRows.lean`), and
`November.Strain.inner_lower`
(`Strain/InnerFinal.lean`) proves it. `November.strain_compensation` is `StrainCompensation` without
hypotheses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile Set Finset

/-- The row `869` of the mesh is not outside the ball of radius `32`:
`869 π / 2820 ≤ arctan (32 / 22)`. -/
theorem Strain.firstOuterRow_le : 869 * Strain.meshStep ≤ Real.arctan (32 / 22) := by
  unfold Strain.meshStep
  push_cast
  interval

/-- **The form of the frame matrix of the velocity derivative from the row `869` outward, for
the November profile.** For `β ∈ [869 π / 2820, π/2]`, `θ ∈ [0, π/2]` and every `w` the form is
at least `-0.178 |w|²`. No hypothesis: the kernel has run the tests of all rows
(`Strain.rowTest_all`), and `Strain.outer_of_rowTests` turns them into the bound. -/
theorem Strain.outer_lower :
    ∀ β ∈ Icc (869 * Strain.meshStep) (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2),
      ∀ w : Fin 3 → ℝ, -(178 / 1000) * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        (profile.gradientTrig i j).eval β θ :=
  Strain.outer_of_rowTests Strain.rowTest_all

/-- **The bound of (4.71) outside the ball, for the November profile** (Hou, Wang and Yang,
arXiv:2509.25116v3, p. 42, with `Q = 0` for `r ≥ 32`). For `β ∈ [arctan(32/22), π/2]`, which is
`r = 22 tan β ≥ 32`, for `θ ∈ [0, π/2]` and every `w`, the form of the frame matrix of the
velocity derivative of the profile is at least `-η₁ |w|²`. It is the outer hypothesis of
`strain_compensation_of_beta`, with no hypothesis left: `Strain.outer_lower` gives `-0.178 |w|²`
from the row `869` outward. -/
theorem strain_compensation_outer :
    ∀ β ∈ Icc (Real.arctan (32 / 22)) (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2),
      ∀ w : Fin 3 → ℝ, -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        (profile.gradientTrig i j).eval β θ := by
  intro β hβ θ hθ w
  have key := Strain.outer_lower β ⟨Strain.firstOuterRow_le.trans hβ.1, hβ.2⟩ θ hθ w
  have hS : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hη : -eta1 ≤ -(178 / 1000 : ℝ) := by
    unfold eta1
    norm_num
  exact (mul_le_mul_of_nonneg_right hη hS).trans key

/-- **(4.71) for the November data from its bound inside the ball.** Conditional: if
`-η₁ |w|² ≤ wᵀ (G(β, θ) + Q) w` for `β ∈ (0, arctan(32/22)]`, `θ ∈ [0, π/2]` and every `w`, with
the expansion of `Q` at `t = (11 π / 32) tan β`, then (4.71) holds at every point `x ≠ 0`
(`StrainCompensation`). The bound outside the ball is `strain_compensation_outer`. -/
theorem strain_compensation_of_inner
    (hin : ∀ β ∈ Ioc 0 (Real.arctan (32 / 22)), ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((profile.gradientTrig i j).eval β θ +
          compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ i
              j)) : StrainCompensation :=
  strain_compensation_of_beta hin strain_compensation_outer

end NavierStokes.Nonuniqueness.Exact.November
