/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.Matrix
public import PDE.CoordinateSystems.Spherical.Inverse
public import NavierStokes.Nonuniqueness.Profile.CompensationRegularity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The Cartesian compensation operator

The source matrix acts in the radial, polar, and azimuthal orthonormal
frame. Conjugation produces its Cartesian operator field. Total angular
coordinates give a measurable field even at the origin and symmetry axis.
Absolute coefficient summation proves a global operator bound, and the
radius-32 cutoff gives compact support. These facts do not certify the
small compensation inequality against the fluid gradient.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory
open PDE.CoordinateSystems.Spherical
open scoped BigOperators ENNReal RealInnerProductSpace

/-- The compensation candidate as an operator on Cartesian velocity vectors. -/
def CompensationCoefficients.cartesianOperator {M L : ℕ} (Q : CompensationCoefficients M L)
    (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  matrixInFrame (polarAngle x) (azimuthalAngle x)
    (Q.sphericalMatrix ‖x‖ (polarAngle x))

/-- Symmetry of the stored matrix makes the Cartesian operator self-adjoint everywhere. -/
theorem CompensationCoefficients.isSelfAdjoint_cartesianOperator {M L : ℕ}
    (Q : CompensationCoefficients M L) (x : ℝ^3) :
    IsSelfAdjoint (Q.cartesianOperator x) :=
  isSelfAdjoint_matrixInFrame _ _ (Q.isSymm_sphericalMatrix _ _)

/-- The Cartesian operator is exactly zero at and beyond the source cutoff. -/
theorem CompensationCoefficients.cartesianOperator_eq_zero_of_le {M L : ℕ}
    (Q : CompensationCoefficients M L) {x : ℝ^3} (hx : 32 ≤ ‖x‖) :
    Q.cartesianOperator x = 0 := by
  simp only [cartesianOperator, Q.sphericalMatrix_eq_zero_of_le hx, matrixInFrame, map_zero]

/-- The nine-entry absolute coefficient budget, counting both off-diagonal occurrences. -/
def CompensationCoefficients.operatorBudget {M L : ℕ} (Q : CompensationCoefficients M L) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, symmetricMatrixFromSix Q.entryBudget i j

/-- The operator budget is nonnegative. -/
theorem CompensationCoefficients.operatorBudget_nonneg {M L : ℕ}
    (Q : CompensationCoefficients M L) : 0 ≤ Q.operatorBudget := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  fin_cases i <;> fin_cases j <;> exact Q.entryBudget_nonneg _

/-- The coefficient budget bounds the continuum Cartesian operator at every point. -/
theorem CompensationCoefficients.norm_cartesianOperator_le {M L : ℕ}
    (Q : CompensationCoefficients M L) (x : ℝ^3) :
    ‖Q.cartesianOperator x‖ ≤ Q.operatorBudget := by
  refine (norm_matrixInFrame_le_sum _ _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  apply Finset.sum_le_sum
  intro j _
  fin_cases i <;> fin_cases j <;> exact Q.abs_sphericalEntry_le _ _ _

/-- Continuity in the spectral variables and measurability of the chart give measurability. -/
theorem CompensationCoefficients.measurable_cartesianOperator {M L : ℕ}
    (Q : CompensationCoefficients M L) : Measurable Q.cartesianOperator := by
  have hangle : Measurable (fun x : ℝ^3 ↦
      (polarAngle x, azimuthalAngle x)) :=
    measurable_polarAngle.prodMk measurable_azimuthalAngle
  have hmatrix : Measurable (fun x : ℝ^3 ↦
      Q.sphericalMatrix ‖x‖ (polarAngle x)) :=
    Q.continuous_sphericalMatrix.measurable.comp
      (measurable_norm.prodMk measurable_polarAngle)
  have hframe : Measurable (fun p : (ℝ × ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦
      matrixInFrame p.1.1 p.1.2 p.2) := continuous_matrixInFrame.measurable
  unfold cartesianOperator
  apply Measurable.comp (g := fun p : (ℝ × ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦
    matrixInFrame p.1.1 p.1.2 p.2) (f := fun x : ℝ^3 ↦
      ((polarAngle x, azimuthalAngle x),
        Q.sphericalMatrix ‖x‖ (polarAngle x)))
  · exact hframe
  · exact hangle.prodMk hmatrix

/-- The actual operator field has the whole-space `L∞` regularity required by energy estimates. -/
theorem CompensationCoefficients.memLp_top_cartesianOperator {M L : ℕ}
    (Q : CompensationCoefficients M L) : MemLp Q.cartesianOperator ∞ volume := by
  exact memLp_top_of_bound Q.measurable_cartesianOperator.aestronglyMeasurable Q.operatorBudget
    (Filter.Eventually.of_forall Q.norm_cartesianOperator_le)

/-- Compact support upgrades boundedness to every whole-space `Lᵖ` exponent. -/
theorem CompensationCoefficients.memLp_cartesianOperator {M L : ℕ}
    (Q : CompensationCoefficients M L) (p : ℝ≥0∞) : MemLp Q.cartesianOperator p volume := by
  have hsupport : ∀ x : ℝ^3, x ∉ Metric.closedBall (0 : ℝ^3) 32 →
      Q.cartesianOperator x = 0 := by
    intro x hx
    apply Q.cartesianOperator_eq_zero_of_le
    exact (not_le.mp (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).le
  have hfinite : volume (Metric.closedBall (0 : ℝ^3) 32) ≠ ∞ :=
    (isCompact_closedBall (0 : ℝ^3) 32).measure_lt_top.ne
  exact MemLp.mono_exponent_of_measure_support_ne_top
    (f := Q.cartesianOperator) (μ := volume) (p := p) (q := ∞)
    (s := Metric.closedBall (0 : ℝ^3) 32) Q.memLp_top_cartesianOperator
      hsupport hfinite le_top

/-- A Cartesian scalar matrix entry of the operator, with row and column in source order. -/
def CompensationCoefficients.cartesianEntry {M L : ℕ} (Q : CompensationCoefficients M L)
    (i j : Fin 3) (x : ℝ^3) : ℝ :=
  Q.cartesianOperator x (EuclideanSpace.single j 1) i

/-- Every Cartesian scalar entry belongs to every whole-space `Lᵖ` space. -/
theorem CompensationCoefficients.memLp_cartesianEntry {M L : ℕ}
    (Q : CompensationCoefficients M L) (p : ℝ≥0∞) (i j : Fin 3) :
    MemLp (Q.cartesianEntry i j) p volume := by
  exact (Q.memLp_cartesianOperator p).continuousLinearMap_comp
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (ℝ^3) (EuclideanSpace.single j 1)))

/-- A certified component quadratic-form bound transfers to the Cartesian compensation. -/
theorem CompensationCoefficients.inner_cartesianOperator_le_of_quadFormLE {M L : ℕ}
    (Q : CompensationCoefficients M L) {x : ℝ^3} {μ : ℝ}
    (hQ : CAS.Analysis.Matrix.QuadFormLE
      (Q.sphericalMatrix ‖x‖ (polarAngle x)) μ) (v : ℝ^3) :
    ⟪Q.cartesianOperator x v, v⟫ ≤ μ * ‖v‖ ^ 2 :=
  inner_matrixInFrame_le_of_quadFormLE _ _ hQ v

end NavierStokes.SpectralProfile
