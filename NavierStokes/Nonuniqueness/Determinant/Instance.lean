/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddFields
public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions
public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import NavierStokes.Nonuniqueness.Profile.CartesianCompensation

/-!
# The compensated approximate eigenfunctions

The dual fields of the determinant route are `κ_i 1_{B(0,32)} Q ψ̄_i` with the Lebesgue-normalized
approximate eigenfunctions `ψ̄_i = oddApproximateEigenfunction i` (they carry `(4π)^{-1/2}`) and
the weights `κ_i = μ_i^{-1/2}` of the capture eigenvalues (`Eigenvalue.oddDualField`). The
compensated functions are `compensatedOddEigenfunction Q i = Q ψ̄_i`. The functions `ψ̄_i` are
continuous, and `Q` maps a continuous field to a field that is square integrable on every ball, so
every `Q ψ̄_i` is square integrable on `B(0, 32)`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Determinant

open NavierStokes.Selfsimilar FiniteRank Ball PDE.Fluid.Stokes.Ball

/-- The compensated approximate eigenfunctions `Q ψ̄_i`. -/
def compensatedOddEigenfunction {M L : ℕ} (Q : SpectralProfile.CompensationCoefficients M L)
    (i : Fin 25) :
    ℝ^3 → ℝ^3 :=
  fun x ↦ Q.cartesianOperator x (oddApproximateEigenfunction i x)

/-- The approximate odd eigenfunctions are continuous. -/
theorem continuous_oddApproximateEigenfunction (j : Fin 25) :
    Continuous (oddApproximateEigenfunction j) := by
  unfold oddApproximateEigenfunction oddBasisCombination
  refine continuous_finsetSum _ fun i _ ↦ ?_
  beta_reduce
  exact (show Continuous (oddBasisFunction i (oddRoot i)) from
    continuous_besselBasis _ _ _ _).const_smul
      (eigenvectorNormalization * oddEigenvectors i j : ℝ)

/-- A compensated continuous field is square integrable on a ball. -/
theorem memLp_ball_cartesianOperator {M L : ℕ} (Q : SpectralProfile.CompensationCoefficients M L)
    {u : ℝ^3 → ℝ^3} (hu : Continuous u) (R : ℝ) :
    MemLp (fun x ↦ Q.cartesianOperator x (u x)) 2
      (volume.restrict (Metric.ball (0 : ℝ^3) R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hu.continuousOn
  have happly : Measurable fun x ↦ Q.cartesianOperator x (u x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (Q.measurable_cartesianOperator.prodMk hu.measurable)
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ^3) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine MemLp.of_bound happly.aestronglyMeasurable (Q.operatorBudget * C) ?_
  refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦ ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Q.norm_cartesianOperator_le x)
    (hC x (Metric.ball_subset_closedBall hx)) (norm_nonneg _) Q.operatorBudget_nonneg)

/-- The compensated approximate eigenfunctions are square integrable on the ball. -/
theorem memLp_compensatedOddEigenfunction {M L : ℕ}
    (Q : SpectralProfile.CompensationCoefficients M L)
    (i : Fin 25) :
    MemLp (compensatedOddEigenfunction Q i) 2 (volume.restrict (Metric.ball (0 : ℝ^3) 32)) :=
  memLp_ball_cartesianOperator Q (continuous_oddApproximateEigenfunction i) 32

end NavierStokes.Nonuniqueness.Determinant
