/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Derivative.Bundling
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Multilinear fields into L²

A square-integrable field of `n`-linear maps defines a bounded `n`-linear map into L² by pointwise
evaluation. This identifies the `n`-th Fréchet derivative of an L²-valued map with an L² tensor
field.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpDerivative

open MeasureTheory Filter

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X) (n : ℕ)

/-- Pointwise evaluation of an L² field of `n`-linear maps, as a bounded map into multilinear
maps with values in L². -/
@[expose] def multilinearBundling : Lp (P [×n]→L[ℝ] V) 2 μ →L[ℝ] (P [×n]→L[ℝ] Lp V 2 μ) := by
  let ev : P [×n]→L[ℝ] ((P [×n]→L[ℝ] V) →L[ℝ] V) :=
    (ContinuousLinearMap.id ℝ (P [×n]→L[ℝ] V)).flipMultilinear
  let lift : ((P [×n]→L[ℝ] V) →L[ℝ] V) →L[ℝ]
      (Lp (P [×n]→L[ℝ] V) 2 μ →L[ℝ] Lp V 2 μ) :=
    ContinuousLinearMap.compLpL₂ (𝕜 := ℝ) (E := P [×n]→L[ℝ] V) (F := V)
      (G := (P [×n]→L[ℝ] V) →L[ℝ] V) 2 μ
      (ContinuousLinearMap.id ℝ ((P [×n]→L[ℝ] V) →L[ℝ] V))
  exact (lift.compContinuousMultilinearMap ev).flipLinear

/-- The bundled map evaluates pointwise almost everywhere. -/
theorem multilinearBundling_ae (D : Lp (P [×n]→L[ℝ] V) 2 μ) (v : Fin n → P) :
    multilinearBundling (P := P) (V := V) μ n D v =ᵐ[μ] fun x ↦ D x v := by
  let L : (P [×n]→L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (P [×n]→L[ℝ] V)).flipMultilinear v
  exact ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
    (E := P [×n]→L[ℝ] V) (F := V) (σ := RingHom.id ℝ) L D

end Euler.LpDerivative
