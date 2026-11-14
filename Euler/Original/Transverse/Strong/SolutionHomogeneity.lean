/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Dirichlet.Data
public import Euler.Transverse.Source.Cylinder.Equation

/-!
# Homogeneity of the history and forward paths

The cylinder Dirichlet paths and the forward transverse paths on supported cylinder L² are
linear in the forcing and the initial data: scaling the data by `a` scales each path by `a`.

## Main results

* `Euler.CylinderDirichlet.Coefficients.continuousVelocity_smul`, `accelerationPath_smul`,
  `physicalVelocity_smul`, `physicalDerivative_smul`: homogeneity of the Dirichlet paths.
* `Euler.SourceCylinderEquation.coordinates_smul`, `velocity_smul`, `velocityDerivative_smul`:
  homogeneity of the forward coordinates `a`, velocity `A = Q a` and its derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set ContinuousLinearMap Euler.TimeLp Euler.LpCylinderTranslation Euler.TransverseGramInverse

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E) (a : ℝ) (f : C(Icc (0 : ℝ) T, CylinderL2 P E))

/-- The continuous velocity path is homogeneous in the forcing. -/
private theorem continuousVelocity_smul :
    D.velocityPath P (pathLp T D.time_pos.le (a • f)) =
      a • D.velocityPath P (pathLp T D.time_pos.le f) := by
  change D.velocityPath P (pathLpOperator T D.time_pos.le (a • f)) =
    a • D.velocityPath P (pathLpOperator T D.time_pos.le f)
  rw [map_smul, map_smul]

/-- The acceleration path is homogeneous in the forcing. -/
private theorem accelerationPath_smul :
    D.accelerationPath P (a • f) = a • D.accelerationPath P f := by
  apply ContinuousMap.ext
  intro t
  change gramInverse (D.frame P t) D.lower D.lower_pos (D.frame_lower P t)
    ((D.frame P t).adjoint ((a • f) t-(2 : ℝ) • D.frameDerivative P t
      (D.velocityPath P (pathLp T D.time_pos.le (a • f)) t))) =
    a • gramInverse (D.frame P t) D.lower D.lower_pos (D.frame_lower P t)
      ((D.frame P t).adjoint (f t-(2 : ℝ) • D.frameDerivative P t
        (D.velocityPath P (pathLp T D.time_pos.le f) t)))
  rw [D.continuousVelocity_smul P a f]
  simp only [ContinuousMap.smul_apply,map_smul]
  rw [smul_comm (2 : ℝ) a,← smul_sub,map_smul,map_smul]

/-- The physical velocity is homogeneous in the forcing. -/
theorem physicalVelocity_smul : D.physicalVelocity P (a • f) = a • D.physicalVelocity P f := by
  apply ContinuousMap.ext
  intro t
  change D.frame P t (D.velocityPath P (pathLp T D.time_pos.le (a • f)) t) =
    a • D.frame P t (D.velocityPath P (pathLp T D.time_pos.le f) t)
  rw [D.continuousVelocity_smul P a f,ContinuousMap.smul_apply,map_smul]

/-- The physical derivative is homogeneous in the forcing. -/
theorem physicalDerivative_smul : D.physicalDerivative P (a • f) = a •
    D.physicalDerivative P f := by
  apply ContinuousMap.ext
  intro t
  change D.frameDerivative P t (D.velocityPath P (pathLp T D.time_pos.le (a • f)) t)+
    D.frame P t (D.accelerationPath P (a • f) t) =
    a • (D.frameDerivative P t (D.velocityPath P (pathLp T D.time_pos.le f) t)+
      D.frame P t (D.accelerationPath P f t))
  rw [D.continuousVelocity_smul P a f,D.accelerationPath_smul P a f]
  simp only [ContinuousMap.smul_apply,map_smul,smul_add]

end Euler.CylinderDirichlet.Coefficients

namespace Euler.SourceCylinderEquation

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.SourceCylinderForcing Euler.LinearDuhamel
open scoped BoundedContinuousFunction

/-- The Duhamel solution is homogeneous in the forcing and the initial data. -/
private theorem solution_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T, X →L[ℝ] X)}
    (W : Evolution T hT B) (a : ℝ) (f : C(Icc (0 : ℝ) T, X)) (a₀ : X) :
    W.solution (a • f) (a • a₀) = a • W.solution f a₀ := by
  simp only [Evolution.solution_eq_operators, map_smul, smul_add]

variable (P : ℝ) [Fact (0 < P)] {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (a : ℝ) (f : C(Icc (0 : ℝ) T, Supported P E S hS)) (a₀ : Supported P U S hS)

/-- The forward coordinates are homogeneous in the forcing and the initial data. -/
private theorem coordinates_smul :
    coordinates P S hS T hT Q Q₁ c hc hQ (a • f) (a • a₀) =
      a • coordinates P S hS T hT Q Q₁ c hc hQ f a₀ := by
  unfold coordinates projectedForcing
  rw [map_smul]
  exact solution_smul (X := Supported P U S hS) _ a _ a₀

/-- The velocity `A = Q a` is homogeneous in the forcing and the initial data. -/
theorem velocity_smul :
    velocity P S hS T hT Q Q₁ c hc hQ (a • f) (a • a₀) =
      a • velocity P S hS T hT Q Q₁ c hc hQ f a₀ := by
  unfold velocity physicalVelocity
  rw [coordinates_smul,map_smul]

/-- The velocity derivative is homogeneous in the forcing and the initial data. -/
theorem velocityDerivative_smul :
    velocityDerivative P S hS T hT Q Q₁ c hc hQ (a • f) (a • a₀) =
      a • velocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ := by
  unfold velocityDerivative coordinateDerivative projectedForcing
  rw [coordinates_smul]
  simp only [map_smul,smul_add,map_add]

end Euler.SourceCylinderEquation
