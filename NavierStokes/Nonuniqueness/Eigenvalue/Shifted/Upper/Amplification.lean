/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyFrozen
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Amplification
public import CAS.Numerics.Json
public import CAS.Numerics.Tactic

/-!
# The amplification bound of the upper family

**`amplification`**: `‖h + Φ ℓ h‖ ≤ 3431 ‖h‖` for the determinant fields of the frozen fields of the
upper endpoint with the weights `4 κ_j`, the amplification hypothesis of
`Eigenvalue.exists_unstable_eigen_mem_Ioo_of_fields`. From the energy enclosure
`frozenEnergy_enclosure` (radius `7264`) and the sandwich certificate `g B - B A B ⪰ 0` with
`g = ampG / 2^30` (`amp_tG_check`, checked by `cega [fast]`), `1 + √(g / c) = 3430.18 ≤ 3431`. The
tables `B A`, `L`, `d` of the certificate are read from
`Computation/Shifted/Data/Upper/amplification-certificate.json`, written by
`Computation/Shifted/amplification-certificate.py`.
-/

@[expose] public noncomputable section

open PDE.Analysis.Operator

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Determinant Eigenvalue

/-- The table `BA` of the certificate data. -/
def ampBARows : Array (Array Int) :=
  json_data%
    (include_str "../../../Computation/Shifted/Data/Upper/amplification-certificate.json") "BAt"

/-- The product `B A` of the sandwich certificate. -/
def ampBA (i j : Fin 25) : ℤ := (ampBARows.getD i.val #[]).getD j.val 0

/-- The table `L` of the certificate data. -/
def ampLRows : Array (Array Int) :=
  json_data%
    (include_str "../../../Computation/Shifted/Data/Upper/amplification-certificate.json") "Lt"

/-- The `LDLᵀ` factor of the sandwich certificate. -/
def ampL (i j : Fin 25) : ℤ := (ampLRows.getD i.val #[]).getD j.val 0

/-- The weights `d` of the certificate data. -/
def ampDRow : Array Nat :=
  json_data%
    (include_str "../../../Computation/Shifted/Data/Upper/amplification-certificate.json") "dt"

/-- The diagonal of the `LDLᵀ` factor. -/
def ampD (i : Fin 25) : ℕ := ampDRow.getD i.val 0

/-- The numerator at `2^-30` of the constant `g` of the sandwich certificate. -/
def ampG : ℤ := 6224829111264351

/-- The amplification certificate. -/
theorem amp_tG_check : sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ))
    (shiftDiagNumerator (centerMatrix energyCenterLit) ((25 : ℕ) * (7264 * 2 ^ 30))) ampBA ampL
      ampD ampG 30 30 30 0 = true := by
  cega [fast]

/-- **The amplification bound of the upper family.** -/
theorem amplification (h : oddTests.weighted Frozen.energyWeight) :
    ‖h + reconstruction (determinantField family.frozenField family.frozenField_scale_eq
      fun j ↦ 4 * oddDualWeight j) (oddCoordinates oddTests energyWeight_pos h)‖ ≤ 3431 * ‖h‖ := by
  refine amplification_of_enclosure family frozenEnergy_enclosure (by norm_num [ampG])
    amp_tG_check ?_ h
  have hsq : √((ampG : ℝ) / 2 ^ 30 * (Frozen.energyWeight : ℝ)⁻¹) ≤ 3430 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simp only [ampG, Frozen.energyWeight]; norm_num⟩
  linarith

end NavierStokes.Nonuniqueness.Shifted.Upper
