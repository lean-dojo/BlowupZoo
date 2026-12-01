/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Amplification
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Energy

/-!
# The amplification bound of the frozen odd fields

**`frozen_amplification`**: `‖h + Φ ℓ h‖ ≤ t_G ‖h‖`, `t_G = 1200`, for the determinant fields of
`frozenOddFields` with the dual weights `κ_j = μ_j^(-1/2)`, from the energy enclosure of the family
of the stored fields (`amp_hE`), the dual Gram enclosure `amp_hQ` and the sandwich certificate
`amp_tG_check`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- **The energy Gram node sums within their enclosure**, at `2^-30`. -/
theorem amp_hE (a b : Fin 25) :
    |oddDualWeight a * oddDualWeight b * (4 * Real.pi * frozenCandidate.scale ^ 3 *
      ((frozenOddFields a).gradientNodeSum (frozenOddFields b) 304 301 +
        Frozen.energyWeight * (frozenOddFields a).massNodeSum (frozenOddFields b) 304 301)) -
      dyadicMatrix ampE 30 a b| ≤ (ampEE : ℝ) / 2 ^ 30 := by
  have h := frozenEnergy_enclosure a b
  have e1 : frozenEnergyCenter a b = dyadicMatrix ampE 30 a b := by
    simp only [frozenEnergyCenter, energyCenterVal, dyadicMatrix, Matrix.of_apply, ampE]
    push_cast
    ring
  have e2 : (ampEE : ℝ) / 2 ^ 30 = 460 := by
    simp only [ampEE]
    push_cast
    ring
  rw [e1] at h
  rw [e2]
  exact h

/-- **The amplification field of the eigenvalue certificates.** -/
theorem frozen_amplification (h : oddTests.weighted Frozen.energyWeight) :
    ‖h + reconstruction (determinantField frozenOddFields frozenOddFields_scale_eq oddDualWeight)
      (oddCoordinates oddTests energyWeight_pos h)‖ ≤ Frozen.tGMax * ‖h‖ := by
  refine amplification_of_enclosures frozenOddFields frozenOddFields_scale_eq oddDualWeight
    (N := 304) (P := 301) (by norm_num) (by norm_num)
    (E₀ := dyadicMatrix ampE 30) (Q₀ := dyadicMatrix ampQ 30) (εE := (ampEE : ℝ) / 2 ^ 30)
    (εQ := (ampEQ : ℝ) / 2 ^ 30) (gE := (ampG : ℝ) / 2 ^ 30)
    (isSymm_dyadicMatrix ampE_symm 30) amp_hE amp_hQ (by simp only [ampG]; positivity)
    (cert_tG_of_sandwichCheck amp_tG_check) ?_ h
  have hsq : √((ampG : ℝ) / 2 ^ 30 * (Frozen.energyWeight : ℝ)⁻¹) ≤ 1199 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simp only [ampG, Frozen.energyWeight]; norm_num⟩
  have ht : (Frozen.tGMax : ℝ) = 1200 := by simp only [Frozen.tGMax]; norm_num
  rw [ht]
  linarith

end NavierStokes.Nonuniqueness.Eigenvalue
