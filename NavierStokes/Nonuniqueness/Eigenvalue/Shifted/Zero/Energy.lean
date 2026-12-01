/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyEnclosure
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family
public import NavierStokes.Nonuniqueness.Determinant.EnergyDataStored

/-!
# The energy enclosure of the frozen odd fields

The stored data rows of the energy kernel hold the data of the family of the stored odd fields
(`Shifted.Zero.isDataTable`), so the energy enclosure of a family, with the dual weights
`κ_j = μ_j^(-1/2)` between the bounds `1 / capSqrtHi j` and `1 / capSqrtLo j` (`dualWeight_mem`) and
the checked shards and entries of the route, puts the energy Gram values of the frozen odd fields
within `460` of the stored centers (**`Determinant.frozenEnergy_enclosure`**).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Zero

open CAS.Numerics FiniteRank Determinant

set_option linter.missingDocs true

/-- The dual weight `κ_j` lies between the reciprocals of rational bounds of `√μ_j`. -/
theorem dualWeight_mem {sLo sHi : ℚ} (hpos : 0 < sLo) (hposHi : 0 < sHi) {j : Fin 25}
    (hsq : sLo ^ 2 ≤ Ball.oddCaptureEigenvalueRat j ∧ Ball.oddCaptureEigenvalueRat j ≤ sHi ^ 2) :
    1 / (sHi : ℝ) ≤ Eigenvalue.oddDualWeight j ∧ Eigenvalue.oddDualWeight j ≤ 1 / (sLo : ℝ) := by
  have hl : (sLo : ℝ) ^ 2 ≤ Ball.oddCaptureEigenvalue j := by
    rw [Ball.oddCaptureEigenvalue]; exact_mod_cast hsq.1
  have hh : Ball.oddCaptureEigenvalue j ≤ (sHi : ℝ) ^ 2 := by
    rw [Ball.oddCaptureEigenvalue]; exact_mod_cast hsq.2
  have hp : (0 : ℝ) < sLo := by exact_mod_cast hpos
  have h1 : (sLo : ℝ) ≤ √(Ball.oddCaptureEigenvalue j) := Real.le_sqrt_of_sq_le hl
  have hph : (0 : ℝ) < sHi := by exact_mod_cast hposHi
  have h2 : √(Ball.oddCaptureEigenvalue j) ≤ sHi := by
    rw [show (sHi : ℝ) = √((sHi : ℝ) ^ 2) from (Real.sqrt_sq hph.le).symm]
    exact Real.sqrt_le_sqrt hh
  have h0 : 0 < √(Ball.oddCaptureEigenvalue j) := lt_of_lt_of_le hp h1
  unfold Eigenvalue.oddDualWeight
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le h0 h2, one_div_le_one_div_of_le hp h1⟩

end NavierStokes.Nonuniqueness.Shifted.Zero

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics FiniteRank

/-- **The energy enclosure of the frozen odd fields.** -/
theorem frozenEnergy_enclosure (a b : Fin 25) :
    |Eigenvalue.oddDualWeight a * Eigenvalue.oddDualWeight b *
        (4 * Real.pi * frozenCandidate.scale ^ 3 *
          ((frozenOddFields a).gradientNodeSum (frozenOddFields b) 304 301 +
            (Frozen.energyWeight : ℝ) *
              (frozenOddFields a).massNodeSum (frozenOddFields b) 304 301)) -
        frozenEnergyCenter a b| ≤ 460 := by
  have h := Shifted.frozenEnergy_enclosure_of Shifted.Zero.isDataTable
    (scale := energyShardScaleN) (lit := energyShardLitN) (fun j hj ↦ energyShard_check hj)
    (R := 2 ^ 344)
    (fun j hj ↦ by exact_mod_cast energyShardRadN_le j hj)
    (fun a ha ↦ ⟨(capSqrt_pos a ha).1, (capSqrt_pos a ha).2.1⟩)
    (fun j ↦ Shifted.Zero.dualWeight_mem (capSqrt_pos j j.isLt).1 (capSqrt_pos j j.isLt).2.1
      (capSqrt_check j))
    (fun a ha ↦ (capSqrt_pos a ha).2.2) (TOL := 2 ^ 374) (by exact_mod_cast shardTol_le)
    energyCenterVal_symm
    (fun a ha b hb hab ↦ by
      rw [gradTotal_eq_fast hb, massTotal_eq_fast hb]
      exact energyEntries_check ⟨a, ha⟩ b hb hab) a b
  rw [Shifted.Zero.family_frozenField] at h
  refine h.trans ?_
  have := storedNodeErr_le
  push_cast
  nlinarith

end NavierStokes.Nonuniqueness.Determinant
