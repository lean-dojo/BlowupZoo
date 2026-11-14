/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Analysis.Smooth.Limit
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Bilinear products of cylinder paths

A fixed bounded bilinear map `B` of ℝ³ acts on continuous L² paths with smooth orbits, as the sum
over coordinates of scalar products `B(eᵢ, pᵢ q)`. The result has a smooth orbit and the pointwise
representative `B(p, q)`.

## Main definitions

* `component`: the `i`-th coordinate functional on ℝ³

## Main results

* `component_norm`: coordinate functionals have norm at most one
* `sum_components`: a vector is the sum of its coordinates times the basis vectors

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit
open scoped ContDiff

/-- The `i`-th coordinate functional on ℝ³. -/
@[expose] def component (i : Fin 3) : ℝ^3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Coordinate functionals have norm at most one. -/
theorem component_norm (i : Fin 3) : ‖component i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖u i‖ ≤ (1 : ℝ)*‖u‖
  simpa only [one_mul] using PiLp.norm_apply_le u i

/-- A vector is the sum of its coordinates times the basis vectors. -/
theorem sum_components (u : ℝ^3) : (∑ i : Fin 3, component i u • basisVector i) = u := by
  ext i
  simp [component, basisVector, Pi.single_apply, mul_ite]

end Euler.CylinderPathProduct
