/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Lp.OperatorField.Algebra

public import Euler.Original.Analysis.Cylinder.Dirichlet.Symmetry.Naturality
public import Euler.Analysis.Cylinder.Angle.Average.Basic
import Euler.Analysis.Time.Lp.Linearity
public import Euler.Analysis.Bounded.Field.Calculus

/-!
# Zero angular mean of the history solution

Angle-independent coefficients commute with the cylinder angular average and with its adjoint. The
constructed inverse and its continuous velocity therefore commute with averaging, and forcing with
zero angular mean gives fields with zero angular mean (§3.4 of the paper). No pointwise mean
condition is assumed on the solution.

## Main results

* `fullOperatorMap_adjoint`: the adjoint of an angle-independent multiplier is the multiplier of the
  adjoint field
* `average_fullOperator_back`: angle-independent multipliers commute with the adjoint of the angular
  average
* `Euler.CylinderDirichlet.Coefficients.velocityPath_average`: the velocity of averaged forcing is
  the average of the velocity
* `Euler.CylinderDirichlet.Coefficients.physicalVelocity_average`: the physical velocity of averaged
  forcing is the average of the physical velocity

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.CylinderAngleAverage Euler.BoundedFieldCalculus
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The adjoint of an angle-independent multiplier is the multiplier of the adjoint field. -/
theorem fullOperatorMap_adjoint (Q : ℝ^3 →ᵇ U →L[ℝ] E) :
    (fullOperatorMap P Q).adjoint = fullOperatorMap P (adjointMap Q) := by
  change (Euler.LpOperatorField.full (liftMeasure P) (fieldLift P Q)).adjoint = _
  rw [Euler.LpOperatorField.full_adjoint]
  rfl

/-- Angle-independent multipliers commute with the adjoint of the angular average. -/
private theorem average_fullOperator_back (Q : ℝ^3 →ᵇ U →L[ℝ] E) (u : CylinderL2 P U) :
    fullOperatorMap P Q ((average P).adjoint u) =
      (average P).adjoint (fullOperatorMap P Q u) := by
  have hc (v : CylinderL2 P E) :
      average P ((fullOperatorMap P Q).adjoint v) =
        (fullOperatorMap P Q).adjoint (average P v) := by
    rw [fullOperatorMap_adjoint]
    exact average_fullOperator P (adjointMap Q) v
  apply ext_inner_right ℝ
  intro v
  calc
    ⟪fullOperatorMap P Q ((average P).adjoint u),v⟫_ℝ =
        ⟪(average P).adjoint u,(fullOperatorMap P Q).adjoint v⟫_ℝ :=
      (adjoint_inner_right (fullOperatorMap P Q) _ _).symm
    _ = ⟪u,average P ((fullOperatorMap P Q).adjoint v)⟫_ℝ := adjoint_inner_left _ _ _
    _ = ⟪u,(fullOperatorMap P Q).adjoint (average P v)⟫_ℝ := congrArg (inner ℝ u) (hc v)
    _ = ⟪fullOperatorMap P Q u,average P v⟫_ℝ := adjoint_inner_right _ _ _
    _ = ⟪(average P).adjoint (fullOperatorMap P Q u),v⟫_ℝ := (adjoint_inner_left _ _ _).symm

end Euler.LpCylinderRectangular

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.CylinderAngleAverage Euler.TimeLp Euler.TimeLpBoundedMap

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

/-- The velocity of averaged forcing is the average of the velocity. -/
private theorem velocityPath_average (f : TimeLp T (CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.velocityPath P (timeLift T (average P) f) t = average P (D.velocityPath P f t) :=
  D.velocityPath_intertwines P D (average P) (average P)
    (fun t u ↦ (average_fullOperator P (D.Q t) u).symm)
    (fun t u ↦ (average_fullOperator P (D.Q₁ t) u).symm)
    (fun t u ↦ average_fullOperator_back P (D.Q t) u)
    (fun t u ↦ average_fullOperator_back P (D.Q₁ t) u)
    (fun t u ↦ (average_fullOperator P (D.H t) u).symm) f t

/-- The physical velocity of averaged forcing is the average of the physical velocity. -/
private theorem physicalVelocity_average (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (t : Icc (0 : ℝ) T) :
    D.physicalVelocity P (pathAverage P f) t = average P (D.physicalVelocity P f t) :=
  D.physicalVelocity_intertwines P D (average P) (average P)
    (fun t u ↦ (average_fullOperator P (D.Q t) u).symm)
    (fun t u ↦ (average_fullOperator P (D.Q₁ t) u).symm)
    (fun t u ↦ average_fullOperator_back P (D.Q t) u)
    (fun t u ↦ average_fullOperator_back P (D.Q₁ t) u)
    (fun t u ↦ (average_fullOperator P (D.H t) u).symm) f t

/-- Zero forcing gives zero physical velocity. -/
private theorem physicalVelocity_zero (t : Icc (0 : ℝ) T) : D.physicalVelocity P 0 t = 0 := by
  have hz : pathLp T D.time_pos.le (0 : C(Icc (0 : ℝ) T,CylinderL2 P E)) = 0 :=
    map_zero (pathLpOperator T D.time_pos.le)
  change D.frame P t (D.velocityPath P (pathLp T D.time_pos.le 0) t) = 0
  rw [hz]
  simp only [map_zero,ContinuousMap.zero_apply]

variable (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (hf : ∀ t, average P (f t) = 0)

omit [CompleteSpace E] in
include hf in
/-- A forcing path with zero angular mean averages to zero. -/
private theorem averagedPath_zero : pathAverage P f = 0 := by
  apply ContinuousMap.ext
  intro t
  exact hf t

include hf in
/-- Mean-zero forcing gives a mean-zero velocity. -/
theorem velocityPath_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.velocityPath P (pathLp T D.time_pos.le f) t) = 0 := by
  have hz : timeLift T (average P) (pathLp T D.time_pos.le f) = 0 := by
    rw [← pathLp_timeLift]
    change pathLp T D.time_pos.le (pathAverage P f) = 0
    rw [averagedPath_zero P f hf]
    exact map_zero (pathLpOperator T D.time_pos.le)
  have h := D.velocityPath_average P (pathLp T D.time_pos.le f) t
  rw [hz,map_zero,ContinuousMap.zero_apply] at h
  exact h.symm

include hf in
/-- Mean-zero forcing gives a mean-zero physical velocity. -/
theorem physicalVelocity_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.physicalVelocity P f t) = 0 := by
  rw [← D.physicalVelocity_average P f t,averagedPath_zero P f hf,D.physicalVelocity_zero P t]

end Euler.CylinderDirichlet.Coefficients
