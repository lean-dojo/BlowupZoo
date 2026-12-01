/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.DeterminantCertificates
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramFrozen
public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The intermediate fields of the residual split

The intermediate fields of the PSD split of `Determinant.residual_le_split_trace` are
`P_j = σ_j T_j`, `T_j` the table field of the frozen table `frozenP j` (`oddFrozenTable`,
`oddIntermediate`), square integrable (`memLp_oddFrozenTable`, `memLp_oddIntermediate`). The Gram
matrix of the strong residuals less them is `σ_a σ_b` times the frozen residual Gram
(`integral_inner_determinantResidual_sub`), and for the weights `σ = κ` the Gram matrix of the dual
fields less them splits into `κ_a κ_b` times the ball integral of `⟪Q ψ̄_a - T_a, Q ψ̄_b - T_b⟫`
and the exterior integral of `⟪T_a, T_b⟫` (`integral_inner_oddDualField_sub_intermediate`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar

set_option linter.missingDocs true

/-- The table field of the frozen table of the odd field `j`. -/
def oddFrozenTable (j : Fin 25) : ℝ^3 → ℝ^3 :=
  Determinant.oddTableField 22 (Determinant.frozenP j)

/-- The frozen table field is `-(4π)^(-1/2)` times the table field of the stored table. -/
theorem oddFrozenTable_eq (j : Fin 25) :
    oddFrozenTable j = (-Ball.eigenvectorNormalization) •
      Determinant.oddTableField 22 (fun k ↦ Determinant.storedP Determinant.residualKernel j k) :=
  Determinant.oddTableField_smul 22 _ _

/-- The frozen table fields are square integrable. -/
theorem memLp_oddFrozenTable (j : Fin 25) : MemLp (oddFrozenTable j) 2 volume := by
  rw [oddFrozenTable_eq]
  exact (Determinant.memLp_two_oddTableField (by norm_num)
    (Determinant.oddVelocityParity_storedP Determinant.residualKernel j)).const_smul _

/-- The intermediate fields `P_j = σ_j T_j` of the PSD split. -/
def oddIntermediate (σ : Fin 25 → ℝ) (j : Fin 25) : ℝ^3 → ℝ^3 :=
  fun x ↦ σ j • oddFrozenTable j x

/-- The intermediate fields are square integrable. -/
theorem memLp_oddIntermediate (σ : Fin 25 → ℝ) (j : Fin 25) :
    MemLp (oddIntermediate σ j) 2 volume :=
  (memLp_oddFrozenTable j).const_smul (σ j)

variable (σ : Fin 25 → ℝ)

/-- The strong residuals less the intermediate fields: `σ_a σ_b` times the frozen residual
Gram. -/
theorem integral_inner_determinantResidual_sub (a b : Fin 25) :
    ∫ x, ⟪determinantResidual frozenOddFields σ (-1) a x - oddIntermediate σ a x,
        determinantResidual frozenOddFields σ (-1) b x - oddIntermediate σ b x⟫ =
      σ a * σ b * ∫ x, ⟪(frozenOddFields a).linearizedPressureResidual refinedCandidate 0 (-1) x -
          Determinant.oddTableField 22 (Determinant.frozenP a) x,
        (frozenOddFields b).linearizedPressureResidual refinedCandidate 0 (-1) x -
          Determinant.oddTableField 22 (Determinant.frozenP b) x⟫ := by
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [determinantResidual, Determinant.strongResidual, oddIntermediate, oddFrozenTable,
    frozenCandidate_eq, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **The dual fields less the intermediate fields**, for the weights `σ = κ`: the ball
integral of `⟪Q ψ̄_a - T_a, Q ψ̄_b - T_b⟫` and the exterior integral of `⟪T_a, T_b⟫`. -/
theorem integral_inner_oddDualField_sub_intermediate (a b : Fin 25) :
    ∫ x, ⟪oddDualField a x - oddIntermediate oddDualWeight a x,
        oddDualField b x - oddIntermediate oddDualWeight b x⟫ =
      oddDualWeight a * oddDualWeight b *
        ((∫ x in Metric.ball (0 : ℝ^3) 32,
            ⟪Determinant.compensatedOddEigenfunction publishedCompensation a x - oddFrozenTable a x,
              Determinant.compensatedOddEigenfunction publishedCompensation b x -
                  oddFrozenTable b x⟫) +
          ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ⟪oddFrozenTable a x, oddFrozenTable b x⟫) := by
  have hint : Integrable (fun x ↦ ⟪oddDualField a x - oddIntermediate oddDualWeight a x,
      oddDualField b x - oddIntermediate oddDualWeight b x⟫) volume :=
    integrable_inner_of_memLp_two ((memLp_oddDualField a).sub (memLp_oddIntermediate _ a))
      ((memLp_oddDualField b).sub (memLp_oddIntermediate _ b))
  have hB : MeasurableSet (Metric.ball (0 : ℝ^3) 32) := Metric.isOpen_ball.measurableSet
  rw [← integral_add_compl hB hint, mul_add, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun hB fun x hx ↦ ?_
    simp only [oddDualField, Determinant.ballDual, Set.indicator_of_mem hx, oddIntermediate,
      ← smul_sub, real_inner_smul_left, real_inner_smul_right]
    ring
  · refine setIntegral_congr_fun hB.compl fun x hx ↦ ?_
    simp only [oddDualField, Determinant.ballDual, Set.indicator_of_notMem hx, smul_zero,
      oddIntermediate, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, real_inner_smul_right]
    ring

end NavierStokes.Nonuniqueness.Eigenvalue
