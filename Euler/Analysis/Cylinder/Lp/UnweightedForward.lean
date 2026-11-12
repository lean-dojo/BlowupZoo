/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Regular.Forward

/-! # Smooth translation orbits of unnormalized forward solutions

The unnormalized forward solution with smooth translated data and forcing has a smooth mixed
translation orbit in all covering parameters. This is qualitative and needs neither a propagator
bound nor smoothness of the time weight.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRegularForward

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderCoefficients Euler.MeanCoefficients Euler.LinearDuhamel
  Euler.ContinuousTimeWeight
open scoped ContDiff BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (T : ℝ) (hT : 0 ≤ T) (S : Set ℝ^3) (hS : MeasurableSet S) (hSc : IsCompact S)
  (B : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (f : C(Icc (0 : ℝ) T, Supported period V S hS)) (a₀ : Supported period V S hS)

include hSc hB in
/-- The unnormalized solution is smooth in all covering parameters. The statement is qualitative and
needs no propagator bound or smoothness of the time weight. -/
theorem unweighted_solution_contDiff
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a (a₀ : CylinderL2 period V))) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS
      ((constructedEvolution period S hS T hT B).solution f a₀))) := by
  let g : C(Icc (0 : ℝ) T,ℝ) := 1
  have hg : ∀ t, 0 < g t := fun _ ↦ zero_lt_one
  have hw : weight g f = f := by
    apply ContinuousMap.ext
    intro t
    change (1 : ℝ) • f t = f t
    exact one_smul ℝ (f t)
  have he : (constructedEvolution period S hS T hT B).weightedSolution g hg f a₀ =
      (constructedEvolution period S hS T hT B).solution f a₀ := by
    change normalize g hg ((constructedEvolution period S hS T hT B).solution (weight g f) a₀) = _
    rw [hw]
    apply ContinuousMap.ext
    intro t
    change (1 : ℝ)⁻¹ • ((constructedEvolution period S hS T hT B).solution f a₀ t) =
      (constructedEvolution period S hS T hT B).solution f a₀ t
    rw [inv_one,one_smul]
  have h := source_solution_contDiff period T hT univ MeasurableSet.univ B hB
    S hS hSc isOpen_univ (subset_univ S) g hg f a₀ hf ha₀
  rwa [he] at h

end Euler.LpCylinderRegularForward
