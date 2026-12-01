/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.CoordinateField
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossGram
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCrossTotal
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.DetData
public import PDE.Numerics.Certificates.DeterminantSign

/-!
# The sign of the determinant of the upper family

The ball cross integrals `∫_{B(0,32)} ⟪Q ψ̄_i, F_j⟫` of the frozen fields `F_j` of the upper
family are within `Ball.velCrossRadius` of the centres `detLc = -512 velCrossCenterNum / 2^60`
(`velCross_hL`: `Ball.abs_integral_ball_velCross_sub_le_center` with the velocity data
`isVelData`, the flags and the total of the nodes of the rule and the bound
`velCrossTotal_bound`). The numerators `X₀` of `-(1 + Λ⁰)` pass the determinant check
(`det_sign_check`, `f = 3e-12`, `p = 4.170294`, `ε = 0.002509`) and fit the
centres over the ranges `[4 ampKLo, 4 ampKHi]` of the weights `4 κ_i κ_j` (`detFitOk_eq`), so
**`det_pos`**. Written by `Computation/Shifted/det-modules.py`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Eigenvalue
open NavierStokes.Nonuniqueness.Ball (velCrossRadius velCrossCenterNum)
open scoped RealInnerProductSpace

/-- The rational parts of the weighted pair sums of the family are at most `2^180`. -/
theorem velCrossTotal_bound : ∀ k < 625, |signedSlot 256 (2 * k) velCrossTotalLit| ≤ 2 ^ 180 := by
  decide +kernel

/-- The centres of the ball cross integrals `∫_{B(0,32)} ⟪Q ψ̄_i, F_j⟫`. -/
def detLc (i j : Fin 25) : ℚ := -512 * ((velCrossCenterNum velCrossTotalLit i j : ℚ) / 2 ^ 60)

/-- **The enclosures of the ball cross integrals.** -/
theorem velCross_hL (i j : Fin 25) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (family.frozenField j).cartesianVelocity x⟫) - (detLc i j : ℝ)| ≤
      (velCrossRadius : ℝ) := by
  have h := Ball.abs_integral_ball_velCross_sub_le_center isVelData velCrossFlags velCrossTotal
    velCrossTotal_bound i j.isLt
  have e : family.frozenField j = (-Ball.eigenvectorNormalization) • family.fieldN j := by
    rw [TableFamily.fieldN_eq _ j.isLt]
    rfl
  have hc : (detLc i j : ℝ) = -512 * ((velCrossCenterNum velCrossTotalLit i j : ℝ) / 2 ^ 60) := by
    unfold detLc
    push_cast
    ring
  rw [e, hc]
  exact h

/-- The fit radius `ε` of the determinant check. -/
def detEps : ℚ := (2509 / 1000000)

/-- The determinant certificate. -/
theorem det_sign_check :
    detSignCheck detX0 detL detU detP 40 50 50 (3 / 1000000000000) (2085147 / 500000)
      detEps = true := by
  cega [fast]

/-- The fit of `X₀` over the range of the products of the weights. -/
theorem detFitOk_eq : ballFitOk (fun i j ↦ -detX0 i j) 40 detLc 4 velCrossRadius detEps = true := by
  cega [fast]

/-- The fit of the determinant check to the cross enclosures. -/
theorem det_hfit (i j : Fin 25) :
    max |((4 * ampKLo i j : ℚ) : ℝ) * (detLc i j : ℝ) - (-((detX0 i j : ℝ) / 2 ^ 40) -
        (if i = j then 1 else 0))| |((4 * ampKHi i j : ℚ) : ℝ) * (detLc i j : ℝ) -
          (-((detX0 i j : ℝ) / 2 ^ 40) - (if i = j then 1 else 0))| +
      ((4 * ampKHi i j : ℚ) : ℝ) * (velCrossRadius : ℝ) ≤ (detEps : ℝ) := by
  have e : ((-detX0 i j : ℤ) : ℝ) / 2 ^ 40 = -((detX0 i j : ℝ) / 2 ^ 40) := by
    push_cast
    ring
  rw [← e]
  exact ballFitOk_spec detFitOk_eq i j

/-- **The determinant at the upper endpoint is positive**: `det (1 + Λ) > 0` for the frozen fields
of the upper family with the weights `4 κ_j`. -/
theorem det_pos :
    0 < (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField
      memLp_oddDualField (determinantField family.frozenField family.frozenField_scale_eq
        fun j ↦ 4 * oddDualWeight j)).det :=
  det_pos_of_ball family.frozenField family.frozenField_scale_eq (c := 4) (by norm_num)
    (fun j ↦ by norm_num) det_sign_check velCross_hL det_hfit

end NavierStokes.Nonuniqueness.Shifted.Upper
