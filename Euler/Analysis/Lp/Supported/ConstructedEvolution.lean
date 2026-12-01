/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Supported.Evolution
public import Euler.Analysis.Linear.Fundamental.Path

/-!
# Constructed spatial L² evolution from the coefficient field alone

The bounded-field Banach algebra supplies fundamental fields by the
proved Picard construction. Their multiplication operators give an
evolution on supported spatial L². The localized H3 estimate is imposed only
on this homogeneous propagator and is then inherited with constant
one by the spatial L² evolution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpSupportedConstructedEvolution

open Set MeasureTheory ContinuousLinearMap Euler.VolterraConvolution Euler.LpSupportedMultiplier
  Euler.LinearFundamentalExistence
open scoped BoundedContinuousFunction

variable {α V : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private local instance : NormedRing (V →L[ℝ] V) := inferInstance
private local instance : NormedAlgebra ℝ (V →L[ℝ] V) := inferInstance
private local instance : NormedRing (Field (α := α) (V := V)) := inferInstance
private local instance : NormedAlgebra ℝ (Field (α := α) (V := V)) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T, Field (α := α) (V := V)))

omit [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] in
/-- The constructed fields satisfy the pointwise homogeneous ODE. -/
theorem fundamental_pointwise_derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : α) :
    letI : NormedRing (V →L[ℝ] V) := inferInstance
    letI : NormedAlgebra ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedRing (Field (α := α) (V := V)) := inferInstance
    letI : NormedAlgebra ℝ (Field (α := α) (V := V)) := inferInstance
    HasDerivWithinAt
      (fun s ↦ extendPath (Y := Field (α := α) (V := V)) T hT (fundamentalPath T hT B).forward s x)
      ((extendPath (Y := Field (α := α) (V := V)) T hT B t x).comp
        (extendPath (Y := Field (α := α) (V := V)) T hT (fundamentalPath T hT B).forward t x))
      (Icc (0 : ℝ) T) t := by
  let ev : Field (α := α) (V := V) →L[ℝ] (V →L[ℝ] V) := BoundedContinuousFunction.evalCLM ℝ x
  have hd := (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := Field (α := α) (V := V)) (F := V →L[ℝ] V) ev).comp_hasDerivWithinAt t
      ((fundamentalPath T hT B).derivative ⟨t, ht⟩)
  simp only [extendPath, projIcc_of_mem hT ht]
  convert hd using 1
  all_goals rfl

end Euler.LpSupportedConstructedEvolution
