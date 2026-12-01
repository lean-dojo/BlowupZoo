/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fourier test expressions used in pressure recovery

The double Riesz transforms `RᵢRⱼ` of pressure recovery act on a complex Schwartz function through
the Fourier symbol `-ξᵢξⱼ/|ξ|²`, and we define the expressions built on them. `rieszTest i j ψ` is
the inverse Fourier transform of the symbol `rieszSymbol` times `ψ̂`, `pressurePair` is the pairing
`∫ g · RᵢRⱼψ`, and `fourierHNormSq s ψ` is the squared Sobolev norm `∫ (1 + |ξ|²)^s |ψ̂(ξ)|²`. There
are only definitions here. `NavierStokes.R3.Riesz.TestOperators` and
`NavierStokes.R3.Pressure.Recovery.Tests.Functionals` are two of the 22 modules that use them.
-/


noncomputable section

open MeasureTheory

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- Complex Schwartz test functions on `ℝ³`. -/
abbrev ComplexTest := SchwartzMap ℝ^3 ℂ

/-- Complex square integrable functions on `ℝ³`. -/
abbrev ComplexL2 := Lp ℂ 2 (volume : Measure ℝ^3)

/-- The symbol `-ξᵢξⱼ/|ξ|²` of the double Riesz transform `RᵢRⱼ`. -/
def rieszSymbol (i j : Fin 3) (ξ : ℝ^3) : ℝ :=
  -(ξ i * ξ j) / ‖ξ‖ ^ 2

/-- The double Riesz transform of a test function, defined through its Fourier transform. -/
def rieszTest (i j : Fin 3) (ψ : ComplexTest) : ℝ^3 → ℂ :=
  FourierTransform.fourierInv (fun ξ : ℝ^3 ↦
    (rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ)

/-- The pairing `∫ g · RᵢRⱼψ` of a function with the double Riesz transform of a test. -/
def pressurePair (i j : Fin 3) (g : ℝ^3 → ℝ) (ψ : ComplexTest) : ℂ :=
  ∫ x : ℝ^3, (g x : ℂ) * rieszTest i j ψ x

/-- The squared Sobolev norm `∫ (1 + |ξ|²)^s |ψ̂(ξ)|²`. -/
def fourierHNormSq (s : ℕ) (ψ : ComplexTest) : ℝ :=
  ∫ ξ : ℝ^3, (1 + ‖ξ‖ ^ 2) ^ s * ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2

end NavierStokesR3.Comparison
