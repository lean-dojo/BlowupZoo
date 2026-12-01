/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyShards
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyEnclosure
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.PackedJsonLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyShards -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.EnergyStoredEnclosure -- shake: keep

/-!
# The energy enclosure of the frozen fields of the lower family

The energy Gram values `σ_a σ_b 4π s³ (gradientNodeSum + c massNodeSum)` of the 25 frozen fields of
the lower endpoint (`family.frozenField`) with the weights `σ_j = 4 κ_j` (the fields are stored at a
quarter of their size, `κ_j = oddDualWeight j`; `N = 304` nodes in `β`, `P = 301` in `θ`) are within
`7264` of the dyadic centers `frozenEnergyCenter` at `2^-30` (**`frozenEnergy_enclosure`**). The
centers are stored in `Computation/Shifted/Data/Lower/energy-center.json`; the kernel compares them
with the checked node sums, read from their packed totals `energyTotalLit`, at both ends of the
bounds `weightLo`, `weightHi` of the weights and of `piLower`, `piUpper`. Written by
`Computation/Shifted/energy-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics FiniteRank Determinant

/-- The stored centers, pairs `a ≤ b` in turn. -/
def energyCenterLit : ℕ :=
  packed_int_literal% 56 325
    (include_str "../../../Computation/Shifted/Data/Lower/energy-center.json") "center"

/-- The rounding scales sum to at most `2^372`. -/
theorem scaleSum_le : scaleSum energyShardScaleN ≤ 2 ^ 372 := by
  decide +kernel

/-- The stored sums fit `2^11` slots of `48` bits. -/
theorem energyShardLitN_lt : ∀ j < 305, energyShardLitN j < 2 ^ (48 * 2 ^ 11) := by
  decide +kernel

/-- The packed totals of the stored values of all nodes. -/
def energyTotalLit : ℕ :=
  nat_literal% (totalPack energyShardScaleN energyShardLitN)

/-- The sum of the rounding scales of the stored values. -/
def energyScaleLit : ℕ :=
  nat_literal% (scaleSum energyShardScaleN)

/-- The stored totals are the totals of the stored values. -/
theorem energyTotalLit_eq : energyTotalLit = totalPack energyShardScaleN energyShardLitN ∧
    energyScaleLit = scaleSum energyShardScaleN := by
  decide +kernel

/-- The stored centers pass the entry check. -/
theorem energyEntries_check (a : Fin 25) : ∀ b < 25, (a : ℕ) ≤ b →
    energyEntryOk weightLo weightHi (1 / 1000000)
      (energyKernelValue (gradTotalOf energyTotalLit energyScaleLit a b)
        (massTotalOf energyTotalLit energyScaleLit a b)) (centerVal energyCenterLit a b) a b := by
  revert a
  cega [batch := 1]

/-- The centers of the energy Gram matrix of the frozen fields. -/
def frozenEnergyCenter : Matrix (Fin 25) (Fin 25) ℝ := fun a b ↦ (centerVal energyCenterLit a b : ℝ)

/-- **The energy enclosure of the frozen fields of the lower family.** -/
theorem frozenEnergy_enclosure (a b : Fin 25) :
    |4 * Eigenvalue.oddDualWeight a * (4 * Eigenvalue.oddDualWeight b) *
        (4 * Real.pi * frozenCandidate.scale ^ 3 *
          ((family.frozenField a).gradientNodeSum (family.frozenField b) 304 301 +
            (Frozen.energyWeight : ℝ) *
              (family.frozenField a).massNodeSum (family.frozenField b) 304 301)) -
        frozenEnergyCenter a b| ≤ 7264 :=
  frozenEnergy_enclosure_of_totals isDataTable (fun _ hj ↦ energyShard_check hj)
    energyShardRadN_le scaleSum_le energyShardLitN_lt energyTotalLit_eq.1
    energyTotalLit_eq.2 energyEntries_check a b

end NavierStokes.Nonuniqueness.Shifted.Lower
