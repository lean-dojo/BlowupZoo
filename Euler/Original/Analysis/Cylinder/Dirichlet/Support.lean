/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Lp.OperatorField.Algebra

public import Euler.Original.Analysis.Cylinder.Dirichlet.Symmetry.Naturality

/-!
# Spatial support of the history inverse

Multiplication by the indicator of `S × T` is a self-adjoint projection commuting with the
angle-independent coefficients. Hence the history inverse maps forcing supported in `S × T` to
velocities, accelerations and physical fields supported there, as in §3.4 of the paper.

## Main definitions

* `spatialCutoff`: multiplication by the indicator of the cylinder over `S`

## Main results

* `spatialCutoff_fix`: a field is supported in `S × T` exactly when the cutoff fixes it
* `spatialCutoff_adjoint`: the cutoff is self-adjoint
* `spatialCutoff_path_fix`: the cutoff fixes a path of supported fields
* `Euler.LpCylinderRectangular.fullOperator_cutoff`: every rectangular coefficient multiplier
  commutes with spatial cutoff
* `Euler.LpCylinderRectangular.fullOperator_cutoff_back`: the cutoff adjoint commutes with
  angle-independent multipliers
* `Euler.LpCylinderRectangular.fullOperator_supported`: spatial support is preserved without
  assumptions on the coefficient's support
* `Euler.CylinderDirichlet.Coefficients.velocityPath_supported`: supported forcing gives a supported
  velocity
* `Euler.CylinderDirichlet.Coefficients.physicalVelocity_supported`: supported forcing gives a
  supported physical velocity

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.LpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpSupportedSubspace
  Euler.LpCylinderPaths

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set ℝ^3) (hS : MeasurableSet S)

/-- Multiplication by the indicator of the cylinder over `S`. -/
def spatialCutoff : CylinderL2 P V →L[ℝ] CylinderL2 P V :=
  cutoffOperator (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)

/-- A field is supported in `S × T` exactly when the cutoff fixes it. -/
private theorem spatialCutoff_fix (u : CylinderL2 P V) :
    u ∈ Supported P V S hS ↔ spatialCutoff P S hS u = u :=
  (mem_supportedSpace_iff (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS) u).trans
      eq_comm

/-- The cutoff is self-adjoint. -/
private theorem spatialCutoff_adjoint [CompleteSpace V] :
    (spatialCutoff (V := V) P S hS).adjoint = spatialCutoff P S hS :=
  cutoffOperator_adjoint (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
/-- The cutoff fixes a path of supported fields. -/
private theorem spatialCutoff_path_fix (f : C(K, CylinderL2 P V))
    (hf : ∀ t, f t ∈ Supported P V S hS) :
    (spatialCutoff P S hS).compLeftContinuous ℝ K f = f := by
  apply ContinuousMap.ext
  intro t
  exact (spatialCutoff_fix P S hS (f t)).1 (hf t)

end Euler.LpCylinderTranslation

namespace Euler.LpCylinderRectangular

open Set MeasureTheory Euler.LiftedGradientSpace Euler.LpCylinderTranslation Euler.LpCylinderPaths
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : Set ℝ^3) (hS : MeasurableSet S) (Q : ℝ^3 →ᵇ U →L[ℝ] E)

/-- Every rectangular coefficient multiplier commutes with spatial cutoff. -/
private theorem fullOperator_cutoff (u : CylinderL2 P U) :
    fullOperatorMap P Q (spatialCutoff P S hS u) =
      spatialCutoff P S hS (fullOperatorMap P Q u) :=
  Euler.LpOperatorField.full_cutoff (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (fieldLift P Q) u

/-- The cutoff adjoint commutes with angle-independent multipliers. -/
private theorem fullOperator_cutoff_back [CompleteSpace U] [CompleteSpace E] (u : CylinderL2 P U) :
    fullOperatorMap P Q ((spatialCutoff P S hS).adjoint u) =
      (spatialCutoff P S hS).adjoint (fullOperatorMap P Q u) := by
  rw [spatialCutoff_adjoint,spatialCutoff_adjoint]
  exact fullOperator_cutoff P S hS Q u

/-- Spatial support is preserved without assumptions on the coefficient's support. -/
theorem fullOperator_supported (u : CylinderL2 P U) (hu : u ∈ Supported P U S hS) :
    fullOperatorMap P Q u ∈ Supported P E S hS := by
  apply (spatialCutoff_fix P S hS _).2
  rw [← fullOperator_cutoff P S hS Q,(spatialCutoff_fix P S hS u).1 hu]

end Euler.LpCylinderRectangular

namespace Euler.CylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.LpCylinderPaths
  Euler.LpSupportedSubspace Euler.TimeLp

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E) (S : Set ℝ^3) (hS : MeasurableSet S)

variable (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
  (hf : ∀ t, f t ∈ Supported P E S hS)

include hf in
/-- Supported forcing gives a supported velocity. -/
theorem velocityPath_supported (t : Icc (0 : ℝ) T) :
    D.velocityPath P (pathLp T D.time_pos.le f) t ∈ Supported P U S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.continuousVelocity_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (fun t ↦ fullOperator_cutoff P S hS (D.Q t))
    (fun t ↦ fullOperator_cutoff P S hS (D.Q₁ t))
    (fun t ↦ fullOperator_cutoff_back P S hS (D.Q t))
    (fun t ↦ fullOperator_cutoff_back P S hS (D.Q₁ t))
    (fun t ↦ fullOperator_cutoff P S hS (D.H t)) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

include hf in
/-- Supported forcing gives a supported physical velocity. -/
theorem physicalVelocity_supported (t : Icc (0 : ℝ) T) :
    D.physicalVelocity P f t ∈ Supported P E S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.physicalVelocity_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (fun t ↦ fullOperator_cutoff P S hS (D.Q t))
    (fun t ↦ fullOperator_cutoff P S hS (D.Q₁ t))
    (fun t ↦ fullOperator_cutoff_back P S hS (D.Q t))
    (fun t ↦ fullOperator_cutoff_back P S hS (D.Q₁ t))
    (fun t ↦ fullOperator_cutoff P S hS (D.H t)) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

end Euler.CylinderDirichlet.Coefficients
