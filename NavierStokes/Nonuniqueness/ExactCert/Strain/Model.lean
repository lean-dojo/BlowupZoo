/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth
import FloatLib.Tactic.Interval

/-!
# The fourth derivatives of the frame matrix of `∇Ū` on the plane

## Motivation

The model of the symmetric part of the frame matrix of `∇Ū` on a cell of the mesh, for the
bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) inside the ball, is exact up to
the fourth derivatives `∂β⁴`, `∂θ⁴` and `∂β² ∂θ²` of the six entries. How large are they?

## The idea

The closure of Section 7.3 at order four, and its mixed form: the centred differences at all
nodes of the quarter period bound the derivative on the plane, divided by one minus a factor
that holds the degrees `1404` and `704` of the tables and the step `π / 2820`. The factors are
about `0.790`, `0.485` and `0.638`. The differences at the nodes come from the tests of the
fourth differences of the stored rows.

## Main results

* `closureFourthBeta_lt`, `closureFourthTheta_lt`, `closureMixed_lt` (numbers): the three
  factors are below `1`.
* `abs_dβ_four_le`, `abs_dθ_four_le`, `abs_dθ_dθ_dβ_dβ_le` (one example, the November profile):
  the three fourth derivatives of the six entries at every point. Conditional: the tests
  `rowTest j` and `fourthTest j` of all rows are hypotheses.

## Relations

`TrigPoly2.abs_eval_iterate_dβ_le_div_of_quadrant_differences`, its twin in `θ` and
`TrigPoly2.abs_eval_dθ_dθ_dβ_dβ_le_div_of_quadrant_differences` (staged for PDEAtlas), with the
bounds at the nodes `abs_centralDiff_four_beta_le`, `abs_centralDiff_four_theta_le`,
`abs_centralDiff_mixed_le` of `Strain/Fourth.lean` and the parities of the entries.
`Strain/Inner.lean` uses the three bounds for the model of a cell.

## What stays open

Nothing here beyond the two hypotheses, which `rowTest_all` and `fourthTest_all` discharge.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile PDE.Analysis PDE.Analysis.TrigPoly2
  PDE.Analysis.Approximation

/-- The factor of the closure of Section 7.3 for the fourth derivative in `β`:
`(7/24) (1404 h)² + (704 h)² / 8` with `h = π / 2820`, about `0.790`. -/
noncomputable def closureFourthBeta : ℝ :=
  (((4 : ℕ) : ℝ) + 3) / 24 * (((2 * 700 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 +
    (((2 * 350 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 / 8

/-- The factor of the closure of Section 7.3 for the fourth derivative in `θ`:
`(7/24) (704 h)² + (1404 h)² / 8` with `h = π / 2820`, about `0.485`. -/
noncomputable def closureFourthTheta : ℝ :=
  (((4 : ℕ) : ℝ) + 3) / 24 * (((2 * 350 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 +
    (((2 * 700 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 / 8

/-- The factor of the closure for the mixed derivative `∂θ² ∂β²`:
`(5/24) (704 h)² + (1404 h)² / 8 + (1404 h)² / 12` with `h = π / 2820`, about `0.638`. -/
noncomputable def closureMixed : ℝ :=
  5 / 24 * (((2 * 350 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 +
    (((2 * 700 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 / 8 +
    (((2 * 700 + 4 : ℕ) : ℝ) * (Real.pi / 2 / (1410 : ℕ))) ^ 2 / 12

/-- The factor of the closure at order four in `β` is below `1`. -/
theorem closureFourthBeta_lt : closureFourthBeta < 1 := by
  unfold closureFourthBeta
  push_cast
  interval

/-- The factor of the closure at order four in `θ` is below `1`. -/
theorem closureFourthTheta_lt : closureFourthTheta < 1 := by
  unfold closureFourthTheta
  push_cast
  interval

/-- The factor of the mixed closure is below `1`. -/
theorem closureMixed_lt : closureMixed < 1 := by
  unfold closureMixed
  push_cast
  interval

/-- **The fourth derivative in `β` of every entry on the plane** (Section 7.3 at order four).
If the tests of all rows pass, `|∂β⁴ Sₑ| ≤ fourthBeta e / (1 - closureFourthBeta)` at every
point. -/
theorem abs_dβ_four_le (h : ∀ j ≤ 1410, rowTest j = true)
    (h4 : ∀ j ≤ 1410, fourthTest j = true) (e : Fin 6) (β θ : ℝ) :
    |(dβ^[4] (entryTable e)).eval β θ| ≤ fourthBeta e / (1 - closureFourthBeta) :=
  abs_eval_iterate_dβ_le_div_of_quadrant_differences (entryTable e) 4
    (profile.symGradientTrig_parityAtβ_zero e) (profile.symGradientTrig_parityAtβ_pi_div_two e)
    (profile.symGradientTrig_parityAtθ_zero e) (profile.symGradientTrig_parityAtθ_pi_div_two e)
    (Nβ := 1410) (Nθ := 1410) (by norm_num) (by norm_num)
    (fun _ hi _ hj ↦ abs_centralDiff_four_beta_le h h4 e hi hj) closureFourthBeta_lt β θ

/-- **The fourth derivative in `θ` of every entry on the plane** (Section 7.3 at order four).
If the tests of all rows pass, `|∂θ⁴ Sₑ| ≤ fourthTheta e / (1 - closureFourthTheta)` at every
point. -/
theorem abs_dθ_four_le (h : ∀ j ≤ 1410, rowTest j = true)
    (h4 : ∀ j ≤ 1410, fourthTest j = true) (e : Fin 6) (β θ : ℝ) :
    |(dθ^[4] (entryTable e)).eval β θ| ≤ fourthTheta e / (1 - closureFourthTheta) :=
  abs_eval_iterate_dθ_le_div_of_quadrant_differences (entryTable e) 4
    (profile.symGradientTrig_parityAtβ_zero e) (profile.symGradientTrig_parityAtβ_pi_div_two e)
    (profile.symGradientTrig_parityAtθ_zero e) (profile.symGradientTrig_parityAtθ_pi_div_two e)
    (Nβ := 1410) (Nθ := 1410) (by norm_num) (by norm_num)
    (fun _ hi _ hj ↦ abs_centralDiff_four_theta_le h h4 e hi hj) closureFourthTheta_lt β θ

/-- **The mixed derivative `∂θ² ∂β²` of every entry on the plane.** If the tests of all rows
pass, `|∂θ² ∂β² Sₑ| ≤ mixed e / (1 - closureMixed)` at every point. -/
theorem abs_dθ_dθ_dβ_dβ_le (h : ∀ j ≤ 1410, rowTest j = true)
    (h4 : ∀ j ≤ 1410, fourthTest j = true) (e : Fin 6) (β θ : ℝ) :
    |(dθ (dθ (dβ (dβ (entryTable e))))).eval β θ| ≤ mixed e / (1 - closureMixed) :=
  abs_eval_dθ_dθ_dβ_dβ_le_div_of_quadrant_differences (entryTable e)
    (profile.symGradientTrig_parityAtβ_zero e) (profile.symGradientTrig_parityAtβ_pi_div_two e)
    (profile.symGradientTrig_parityAtθ_zero e) (profile.symGradientTrig_parityAtθ_pi_div_two e)
    (Nβ := 1410) (Nθ := 1410) (by norm_num) (by norm_num)
    (fun _ hi _ hj ↦ abs_centralDiff_mixed_le h h4 e hi hj) closureMixed_lt β θ

end NavierStokes.Nonuniqueness.Exact.November.Strain
