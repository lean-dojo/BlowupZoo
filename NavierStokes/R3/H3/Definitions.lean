/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Periodic.Sobolev
import NavierStokes.R3.ProblemStatement
import CAS.CEGA

/-!
# Derivative H³ norms on Euclidean three-space

All integrals use Lebesgue measure on the whole of `ℝ³`.
The positive multiplicities of the eight mixed derivatives agree with the
existing periodic derivative norm and define an equivalent H³ norm.

## Main definitions

* `squareEnergy`: the squared `L²` norm over `ℝ³`.
* `mixedEnergy`: the energy of the eight mixed derivatives.
* `derivativeH3Energy`: the energy of all ordered derivatives through order three.
* `HasFiniteH3`: square integrability of the field and all those derivatives.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

/-- The squared `L²` norm `∫ ‖f‖²` over `ℝ³`. -/
def squareEnergy (f : ℝ^3 → ℝ^3) : ℝ := ∫ x, ‖f x‖ ^ 2

/-- The sum of the squared `L²` norms of the eight mixed derivatives `∂^α f`, `α ∈ {0,1}³`. -/
def mixedEnergy (f : ℝ^3 → ℝ^3) : ℝ :=
  squareEnergy f +
  squareEnergy (∂[0] f) +
  squareEnergy (∂[1] f) +
  squareEnergy (∂[2] f) +
  squareEnergy (∂[1] ∂[0] f) +
  squareEnergy (∂[2] ∂[0] f) +
  squareEnergy (∂[2] ∂[1] f) +
  squareEnergy (∂[2] ∂[1] ∂[0] f)

/-- Every ordered coordinate derivative of order at most three is included. -/
def derivativeH3Energy (f : ℝ^3 → ℝ^3) : ℝ :=
  mixedEnergy f +
    (∑ i : Fin 3, ∑ j : Fin 3,
      squareEnergy (∂[i] ∂[j] f)) +
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      squareEnergy (∂[i] ∂[j] ∂[k] f))

/-- Square integrability of the field and every ordered coordinate derivative through order
three. -/
def HasFiniteH3 (f : ℝ^3 → ℝ^3) : Prop :=
  Integrable (fun x ↦ ‖f x‖ ^ 2) ∧
    (∀ i, Integrable (fun x ↦ ‖∂[i] f x‖ ^ 2)) ∧
    (∀ i j, Integrable (fun x ↦ ‖∂[i] ∂[j] f x‖ ^ 2)) ∧
    (∀ i j k, Integrable
      (fun x ↦ ‖∂[i] ∂[j] ∂[k] f x‖ ^ 2))

/-- The squared `L²` norm is nonnegative. -/
private theorem squareEnergy_nonneg (f : ℝ^3 → ℝ^3) : 0 ≤ squareEnergy f :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

/-- The mixed energy is at most the derivative `H³` energy. -/
theorem mixedEnergy_le_derivativeH3Energy (f : ℝ^3 → ℝ^3) :
    mixedEnergy f ≤ derivativeH3Energy f := by
  have h2 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      squareEnergy (∂[i] ∂[j] f) := by cas
  have h3 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      squareEnergy (∂[i] ∂[j] ∂[k] f) := by
    exact Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg
      (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ squareEnergy_nonneg _)))
  unfold derivativeH3Energy
  linarith

end NavierStokesR3.H3Embedding
