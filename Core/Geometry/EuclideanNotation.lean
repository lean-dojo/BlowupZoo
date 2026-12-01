/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Notation for real Euclidean spaces

We define the scoped notation `ℝⁿ` for `EuclideanSpace ℝ (Fin n)`, available with
`open scoped Core`, and the coordinate plane `NavierStokes.Plane` of the Navier–Stokes charts.
-/

public section

namespace Core

/-- Real Euclidean space, with the dimension written as a superscript. -/
scoped macro:max "ℝ" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

end Core

namespace NavierStokes

/-- The real coordinate plane `ℝ × ℝ` of the Navier-Stokes charts, with the sup norm. -/
abbrev Plane := ℝ × ℝ

end NavierStokes
