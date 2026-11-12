/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Hilbert.Coercive.Projection
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.LinearAlgebra.Trace
import PDE.Analysis.Normed.PiLp.CoordinateProjection
import Mathlib.MeasureTheory.Measure.Real

/-!
# Smooth solenoidal limits of series

A series `Σ fₙ` of smooth divergence-free fields on `R³` with a common compact support and summable
bounds `‖Dᵏ fₙ‖ ≤ v(k, n)` at every order converges uniformly to a smooth, compactly supported,
divergence-free, finite-energy field. Every derivative commutes with the sum. This builds the
initial velocity as a sum of packets. The divergence is defined as the trace of the derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace EulerSmoothLimit

open Filter MeasureTheory
open scoped Topology ContDiff ENNReal

/-- The physical three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The `i`-th standard basis vector of `Space`. -/
@[expose] def basisVector (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- Standard basis vectors have norm one. -/
@[simp] theorem norm_basisVector (i : Fin 3) : ‖basisVector i‖ = 1 := by
  simp [basisVector]

/-- A coordinate projection has norm at most one: LeanPDE's `PiLp.norm_proj_le` on `Space`. -/
theorem norm_proj_le (i : Fin 3) : ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖ ≤ 1 :=
  PiLp.norm_proj_le i

/-- The trace of a continuous linear map, written in the standard Euclidean coordinates. -/
@[expose] noncomputable def coordinateTrace : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single i 1))

/-- The coordinate formula is exactly the basis-independent linear-algebraic trace. -/
theorem coordinateTrace_eq_linearTrace (A : Space →L[ℝ] Space) :
    coordinateTrace A = LinearMap.trace ℝ Space A.toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [coordinateTrace, Matrix.trace, LinearMap.toMatrix_apply]

/-- Classical divergence, defined canonically as the trace of the Fréchet derivative. -/
@[expose] noncomputable def divergence (f : Space → Space) (x : Space) : ℝ :=
  LinearMap.trace ℝ Space (fderiv ℝ f x).toLinearMap

/-- The divergence is the sum of the diagonal partial derivatives. -/
theorem divergence_eq_coordinate_sum (f : Space → Space) (x : Space) :
    divergence f x = ∑ i : Fin 3, (fderiv ℝ f x (EuclideanSpace.single i 1)) i := by
  rw [divergence, ← coordinateTrace_eq_linearTrace]
  simp [coordinateTrace]

/-- The divergence is the trace of the derivative. -/
theorem divergence_eq_trace (f : Space → Space) (x : Space) :
    divergence f x = LinearMap.trace ℝ Space (fderiv ℝ f x).toLinearMap :=
  by rfl

end EulerSmoothLimit

end

end
