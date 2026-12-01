/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Angle.Average.Basic
public import Euler.Analysis.Cylinder.Lp.Coefficients.CoefficientTime
import Euler.Analysis.Linear.Duhamel.Naturality
import Euler.Analysis.Linear.Duhamel.Operator

/-!
# Zero angular mean of the supported Duhamel solution

The supported average commutes with angle-independent operators, so the supported forward evolution
commutes with averaging of its forcing and initial data. By uniqueness of the forward ODE, mean-zero
data give a mean-zero solution.

## Main definitions

* `supportedPathAverage`: the supported average acting pointwise on continuous paths

## Main results

* `supportedAverage_operator`: the supported average commutes with angle-independent operators
* `solution_average`: averaging the forced solution equals solving with averaged data

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderAngleAverage

open Set MeasureTheory ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.LpCylinderRectangular Euler.LpCylinderCoefficients Euler.LinearDuhamel
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

section Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (S : Set ℝ^3) (hS : MeasurableSet S)

/-- The supported average commutes with angle-independent operators. -/
private theorem supportedAverage_operator (A : ℝ^3 →ᵇ E →L[ℝ] F) (u : Supported P E S hS) :
    supportedAverage P S hS (supportedOperatorMap P S hS A u) =
      supportedOperatorMap P S hS A (supportedAverage P S hS u) := by
  apply Subtype.ext
  exact average_fullOperator P A (u : CylinderL2 P E)

end Coefficients

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set ℝ^3) (hS : MeasurableSet S)

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported P V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported P V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,Supported P V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,Supported P V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup (C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS)) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS)) :=
  inferInstance

/-- The supported average acting pointwise on continuous paths. -/
def supportedPathAverage : C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS) :=
  (supportedAverage P S hS).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise formula for the supported path average. -/
@[simp] theorem supportedPathAverage_apply (p : C(K, Supported P V S hS)) (t : K) :
    supportedPathAverage P S hS p t = supportedAverage P S hS (p t) := by rfl

end Paths

section Evolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (B : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V))
  (U : Evolution T hT (liftedOperatorPath P S hS T B))

/-- Averaging the forced solution equals solving with averaged data. -/
private theorem solution_average (f : C(Icc (0 : ℝ) T, Supported P V S hS))
    (a₀ : Supported P V S hS) :
    supportedPathAverage P S hS (U.solution f a₀) =
      U.solution (supportedPathAverage P S hS f) (supportedAverage P S hS a₀) := by
  apply (U.solution_map U (supportedAverage P S hS) _ f a₀).symm
  intro t u
  change liftedOperator P S hS (B t) (supportedAverage P S hS u) =
    supportedAverage P S hS (liftedOperator P S hS (B t) u)
  rw [← supportedOperator_eq_square]
  exact (supportedAverage_operator P S hS (B t) u).symm

/-- Mean-zero data give a mean-zero solution, by uniqueness for the forward ODE. -/
private theorem solution_average_zero (f : C(Icc (0 : ℝ) T, Supported P V S hS))
    (a₀ : Supported P V S hS)
    (hf : ∀ t, supportedAverage P S hS (f t) = 0)
    (ha₀ : supportedAverage P S hS a₀ = 0) (t : Icc (0 : ℝ) T) :
    supportedAverage P S hS (U.solution f a₀ t) = 0 := by
  have hfp : supportedPathAverage P S hS f = 0 := by
    apply ContinuousMap.ext
    exact hf
  have he := solution_average P S hS T hT B U f a₀
  have hz : U.solution 0 0 = 0 := by
    rw [U.solution_eq_operators, map_zero, map_zero, add_zero]
  rw [hfp, ha₀, hz] at he
  exact congrArg (fun p : C(Icc (0 : ℝ) T,Supported P V S hS) ↦ p t) he

/-- The same theorem in the ordinary cylinder L² space used by the classical representatives. -/
theorem solution_full_average_zero (f : C(Icc (0 : ℝ) T, Supported P V S hS))
    (a₀ : Supported P V S hS)
    (hf : ∀ t, average P (f t : CylinderL2 P V) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P V) = 0) (t : Icc (0 : ℝ) T) :
    average P (U.solution f a₀ t : CylinderL2 P V) = 0 := by
  have hs := solution_average_zero P S hS T hT B U f a₀
    (fun s ↦ Subtype.ext (hf s)) (Subtype.ext ha₀) t
  exact congrArg (fun u : Supported P V S hS ↦ (u : CylinderL2 P V)) hs

end Evolution
end Euler.CylinderAngleAverage
