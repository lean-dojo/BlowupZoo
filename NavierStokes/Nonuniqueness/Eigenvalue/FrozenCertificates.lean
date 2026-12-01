/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.FrozenInstance
public import NavierStokes.Nonuniqueness.Eigenvalue.DetNegCheck
public import NavierStokes.Nonuniqueness.Determinant.VelBallRule
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableResidual
public import NavierStokes.Nonuniqueness.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.VelData

/-!
# The eigenvalue certificates of the frozen odd fields

* `velCross_hL`: the ball cross integrals `∫_{B(0,32)} ⟪Q ψ̄_i, F_j⟫` are within
  `Ball.velCrossRadius = 10^-7 + 3 · 10^-4 + 1.9 · 10^-9` of `Lc = -512 velCrossCenterNum / 2^60`
  (`Ball.abs_integral_ball_velCross_sub_le_center` for the stored odd fields in the residual
  kernel, `Shifted.Zero.isVelData`, with the flags and the total of the nodes of the rule,
  `Ball.velCrossFlags`, `Ball.velCrossTotal`, and the bound `velCrossTotal_bound` of its rational
  parts);
* `det_hfit`: the fit of the determinant check `det_sign_check` to these enclosures
  (`detFitOk_eq`);
* **`frozenEigenvalueCertificates`**: the instance `EigenvalueCertificates frozenOddFields
  oddDualWeight`, from the split of the exact correction (`exists_isExactCorrectionSplit`), the
  odd node values of the ball energies (`Ball.oddTab_hy`, `Ball.oddTab_hsum`) and the
  determinant certificate.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Ball Real Finset

/-- The rational parts of the weighted pair sums of the stored odd fields are at most `2^180`. -/
theorem velCrossTotal_bound : ∀ k < 625, |signedSlot 256 (2 * k) velCrossTotalLit| ≤ 2 ^ 180 := by
  decide +kernel

/-- **The enclosures of the ball cross integrals.** -/
theorem velCross_hL (i j : Fin 25) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (frozenOddFields j).cartesianVelocity x⟫) - (detLc i j : ℝ)| ≤ (velCrossRadius : ℝ) := by
  have h := abs_integral_ball_velCross_sub_le_center Shifted.Zero.isVelData velCrossFlags
    velCrossTotal velCrossTotal_bound i j.isLt
  have e : frozenOddFields j = (-eigenvectorNormalization) • Shifted.Zero.family.fieldN j := by
    rw [Shifted.Zero.family.fieldN_eq j.isLt]
    rfl
  have hc : (detLc i j : ℝ) = -512 * ((velCrossCenterNum velCrossTotalLit i j : ℝ) / 2 ^ 60) := by
    unfold detLc
    push_cast
    ring
  rw [e, hc]
  exact h

/-- The fit of the determinant check to the cross enclosures. -/
theorem det_hfit (i j : Fin 25) :
    max |((ampKLo i j : ℚ) : ℝ) * (detLc i j : ℝ) - ((detX0 i j : ℝ) / 2 ^ 40 -
        (if i = j then 1 else 0))| |((ampKHi i j : ℚ) : ℝ) * (detLc i j : ℝ) -
          ((detX0 i j : ℝ) / 2 ^ 40 - (if i = j then 1 else 0))| +
      ((ampKHi i j : ℚ) : ℝ) * (velCrossRadius : ℝ) ≤ (detEps : ℝ) := by
  simpa only [one_mul] using ballFitOk_spec detFitOk_eq i j

/-- **The eigenvalue certificates of the frozen odd fields.** -/
instance frozenEigenvalueCertificates : EigenvalueCertificates frozenOddFields oddDualWeight :=
  frozenEigenvalueCertificates_of_ball exists_isExactCorrectionSplit
    (y := fun a ↦ oddTabY a a) (e := fun a ↦ oddTabE a a) (fun a ↦ oddTab_hy a) oddTab_hsum
    det_sign_check velCross_hL det_hfit

end NavierStokes.Nonuniqueness.Eigenvalue
