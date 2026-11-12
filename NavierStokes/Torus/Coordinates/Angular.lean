/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Axis.Regularity.CylindricalResidual
import Core.Integration.ParameterIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angular coordinates on spacetime

The angularly averaged balances of Proposition 8.1 use a fixed angular coordinate. Spacetime points
carry cylindrical coordinates `(r, θ, z)` after the time, and the angular average is an integral
over one period of `θ`.

## Main definitions

* `period`: the angular period `2π`.

## Main results

* `period_pos`, `period_ne_zero`: the period is positive and nonzero.
-/

namespace NavierStokes.MeanResidual

noncomputable section

open ProblemStatement Set Filter MeasureTheory
open AxisymmetricFields (projection)
open AxisymmetricResidual (pack pack_zero pack_one pack_two)
open scoped ContDiff Topology Interval

/-- The angular period `2π`. -/
noncomputable def period : ℝ := 2 * Real.pi

/-- The period is positive. -/
theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos
/-- The period is nonzero. -/
theorem period_ne_zero : period ≠ 0 := ne_of_gt period_pos

end

end NavierStokes.MeanResidual
