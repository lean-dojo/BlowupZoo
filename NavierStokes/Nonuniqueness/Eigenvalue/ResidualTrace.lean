/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.CoordinateField
public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualTraceCheck
public import NavierStokes.Nonuniqueness.Determinant.ReductionTrace
public import NavierStokes.Nonuniqueness.Determinant.OddExteriorBound

/-!
# The energies of the residual split of the frozen odd fields

The energy of the dual field `g_a` less the intermediate field `κ_a T_a` is `κ_a²` times the ball
energy of `Q ψ̄_a - T_a` plus the exterior energy of `T_a`
(`integral_norm_oddDualField_sub_intermediate`), so bounds `T₂ a` of the ball energies with
`∑_a κ̂_a² T₂ a ≤ 3.9 · 10^-6` bound the summed energies (`res_hB`). The split matrix is the dyadic
matrix `resR / 2^63` (`res_split_eq`), with its sandwich certificate (`res_hcert`) and the bound of
the residual (`res_hδ`). The residual field of the frozen fields is
`Eigenvalue.frozen_residual_field_of_ball` (`Eigenvalue/FrozenResidual`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The energy of the dual field less the intermediate field: `κ_a²` times the ball energy of
`Q ψ̄_a - T_a` and the exterior energy of `T_a`. -/
theorem integral_norm_oddDualField_sub_intermediate (a : Fin 25) :
    ∫ x, ‖oddDualField a x - oddIntermediate oddDualWeight a x‖ ^ 2 =
      oddDualWeight a ^ 2 * ((∫ x in Metric.ball (0 : ℝ^3) 32,
          ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
              oddFrozenTable a x‖ ^ 2) +
        ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖oddFrozenTable a x‖ ^ 2) := by
  have h := integral_inner_oddDualField_sub_intermediate a a
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h, sq]

/-- **The summed energies of the dual fields less the intermediate fields.** -/
theorem res_hB {T₂ : Fin 25 → ℝ}
    (h₂ : ∀ a, ∫ x in Metric.ball (0 : ℝ^3) 32,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
          oddFrozenTable a x‖ ^ 2 ≤ T₂ a)
    (hT₂ : ∑ a, (ampKHi a a : ℝ) * T₂ a ≤ 39 / 10 ^ 7) :
    ∑ j, ∫ x, ‖oddDualField j x - oddIntermediate oddDualWeight j x‖ ^ 2 ≤
      (resBetaNum : ℝ) / 2 ^ 60 := by
  have hterm : ∀ j, ∫ x, ‖oddDualField j x - oddIntermediate oddDualWeight j x‖ ^ 2 ≤
      (ampKHi j j : ℝ) * T₂ j + (ampKHi j j : ℝ) * oddExteriorMax := by
    intro j
    rw [integral_norm_oddDualField_sub_intermediate]
    have hk : oddDualWeight j ^ 2 ≤ ((ampKHi j j : ℚ) : ℝ) := by
      rw [sq]
      exact (le_abs_self _).trans (oddDualWeight_mul_le j j)
    have hb0 : 0 ≤ ∫ x in Metric.ball (0 : ℝ^3) 32,
        ‖Determinant.compensatedOddEigenfunction publishedCompensation j x -
            oddFrozenTable j x‖ ^ 2 :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have he0 : 0 ≤ ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖oddFrozenTable j x‖ ^ 2 :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl fun _ _ ↦ sq_nonneg _
    have he : ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖oddFrozenTable j x‖ ^ 2 ≤ oddExteriorMax :=
      (integral_compl_ball_frozenP_le j).trans (oddExteriorBound_le j)
    have hK0 : (0 : ℝ) ≤ ((ampKHi j j : ℚ) : ℝ) := le_trans (sq_nonneg _) hk
    calc oddDualWeight j ^ 2 * ((∫ x in Metric.ball (0 : ℝ^3) 32,
          ‖Determinant.compensatedOddEigenfunction publishedCompensation j x -
              oddFrozenTable j x‖ ^ 2) +
          ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖oddFrozenTable j x‖ ^ 2)
        ≤ ((ampKHi j j : ℚ) : ℝ) * ((∫ x in Metric.ball (0 : ℝ^3) 32,
          ‖Determinant.compensatedOddEigenfunction publishedCompensation j x -
              oddFrozenTable j x‖ ^ 2) +
          ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖oddFrozenTable j x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hb0 he0)
      _ ≤ ((ampKHi j j : ℚ) : ℝ) * (T₂ j + oddExteriorMax) :=
          mul_le_mul_of_nonneg_left (add_le_add (h₂ j) he) hK0
      _ = _ := by ring
  have hK : ∑ a : Fin 25, ((ampKHi a a : ℚ) : ℝ) ≤ 26 := by
    have h := of_decide_eq_true resKSumOk_eq
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hX : (0 : ℝ) ≤ oddExteriorMax := by unfold oddExteriorMax; norm_num
  calc ∑ j, ∫ x, ‖oddDualField j x - oddIntermediate oddDualWeight j x‖ ^ 2
      ≤ ∑ j, ((ampKHi j j : ℝ) * T₂ j + (ampKHi j j : ℝ) * oddExteriorMax) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j, (ampKHi j j : ℝ) * T₂ j) + (∑ j, ((ampKHi j j : ℚ) : ℝ)) * oddExteriorMax := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ 39 / 10 ^ 7 + 26 * oddExteriorMax :=
        add_le_add hT₂ (mul_le_mul_of_nonneg_right hK hX)
    _ ≤ (resBetaNum : ℝ) / 2 ^ 60 := by
        unfold oddExteriorMax resBetaNum
        norm_num

/-- The split matrix of the certificate as the dyadic matrix `resR / 2^63`. -/
theorem res_split_eq :
    ((1 + (8 : ℝ)) • (dyadicMatrix resA 60 + (((25 : ℕ) : ℝ) * ((resEpsA : ℝ) + 1 / 2 ^ 50)) • 1) +
      ((1 + 1 / (8 : ℝ)) * ((resBetaNum : ℝ) / 2 ^ 60)) • 1 : Matrix (Fin 25) (Fin 25) ℝ) =
      dyadicMatrix resR 63 := by
  ext i j
  simp only [dyadicMatrix, resR, shiftDiagNumerator, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, resEpsA]
  split_ifs <;> push_cast <;> ring

/-- **The certificate of the split.** -/
theorem res_hcert (v : Fin 25 → ℝ) :
    0 ≤ ∑ i, ∑ j,
      (((resG : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ)) *
        ((1 + (8 : ℝ)) • (dyadicMatrix resA 60 +
          (((25 : ℕ) : ℝ) * ((resEpsA : ℝ) + 1 / 2 ^ 50)) • 1) +
          ((1 + 1 / (8 : ℝ)) * ((resBetaNum : ℝ) / 2 ^ 60)) • 1 :
            Matrix (Fin 25) (Fin 25) ℝ) i j -
        (Frozen.energyWeight : ℝ)⁻¹ *
          (((1 + (8 : ℝ)) • (dyadicMatrix resA 60 +
            (((25 : ℕ) : ℝ) * ((resEpsA : ℝ) + 1 / 2 ^ 50)) • 1) +
            ((1 + 1 / (8 : ℝ)) * ((resBetaNum : ℝ) / 2 ^ 60)) • 1 :
              Matrix (Fin 25) (Fin 25) ℝ) *
          (dyadicMatrix ampQ 30 + (((25 : ℕ) : ℝ) * ((ampEQ : ℝ) / 2 ^ 30)) • 1) *
          ((1 + (8 : ℝ)) • (dyadicMatrix resA 60 +
            (((25 : ℕ) : ℝ) * ((resEpsA : ℝ) + 1 / 2 ^ 50)) • 1) +
            ((1 + 1 / (8 : ℝ)) * ((resBetaNum : ℝ) / 2 ^ 60)) • 1) :
              Matrix (Fin 25) (Fin 25) ℝ) i j) * v i * v j := by
  have hc : (0 : ℝ) < (Frozen.energyWeight : ℝ) := by unfold Frozen.energyWeight; norm_num
  have hs := quadForm_sandwich_nonneg_of_sandwichCheck res_sandwich_check v
  rw [res_split_eq, ← dyadicMatrix_shiftDiagNumerator]
  set B := dyadicMatrix resR 63
  set A := dyadicMatrix (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) 30
  have heq : ∑ i, ∑ j, (((resG : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ)) * B i j -
      (Frozen.energyWeight : ℝ)⁻¹ * (B * A * B) i j) * v i * v j =
      (Frozen.energyWeight : ℝ)⁻¹ *
        ∑ i, ∑ j, (((resG : ℝ) / 2 ^ 40) * B i j - (B * A * B) i j) * v i * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr hc.le) hs

/-- The residual bound `√(g / c²) ≤ 1/100` of the split certificate. -/
theorem res_hδ :
    √((resG : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) * (Frozen.energyWeight : ℝ)⁻¹) ≤
      (Frozen.detResidualMax : ℝ) := by
  have e : ((Frozen.detResidualMax : ℚ) : ℝ) = √((1 / 100) ^ 2) := by
    rw [Real.sqrt_sq (by norm_num)]
    unfold Frozen.detResidualMax
    norm_num
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  unfold Frozen.energyWeight resG
  norm_num

end NavierStokes.Nonuniqueness.Eigenvalue
