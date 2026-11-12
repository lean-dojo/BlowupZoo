/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.ProblemStatement
import PDE.Analysis.Distribution.Schwartz.Density
import PDE.Common.Euclidean

/-!
# Continuous identities from compactly supported Schwartz tests

Compactly supported Schwartz functions are dense in the Schwartz topology, which is LeanPDE's
`SchwartzMap.dense_hasCompactSupport`. So a continuous functional that vanishes on compact
tests vanishes.

## Main results

* `continuous_zero_of_compactSupport`: a continuous functional vanishing on compact tests
  vanishes.
-/

namespace NavierStokesR3.SchwartzCompactApproximation

open ProblemStatement

/-- A continuous functional vanishing on compact tests vanishes on every Schwartz test. -/
theorem continuous_zero_of_compactSupport (F : SchwartzMap ℝ^3 ℂ → ℂ)
    (hF : Continuous F)
    (hzero : ∀ ψ : SchwartzMap ℝ^3 ℂ, HasCompactSupport (ψ : ℝ^3 → ℂ) → F ψ = 0)
    (ψ : SchwartzMap ℝ^3 ℂ) : F ψ = 0 :=
  congrFun (hF.ext_on SchwartzMap.dense_hasCompactSupport continuous_const hzero) ψ

end NavierStokesR3.SchwartzCompactApproximation
