/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyDataStored
public import NavierStokes.Nonuniqueness.Determinant.EnergyRowsStored
public import NavierStokes.Nonuniqueness.Determinant.EnergyTables
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable304
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral304
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Determinant.EnergyTables -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The energy kernel of the 25 stored odd fields

`storedEnergyKernel` runs the energy programs on the stored data rows, the stored angular rows
and the packed moments, at the `β` nodes `jπ/608`, `j ≤ 304`: data at `2^37` in slots of 128 bits,
rows at `2^64`, moments at `2^64` and Gram values in slots of 496 bits. It satisfies every slot
bound (`storedEnergyKernel_valid`, with `Dmax = 2^44`, `Kmax = 2^72`, `Nmax = 2^64`; the data
bounds from `Shifted.Zero.isDataTable`). The energy kernel of a family (`Shifted.energyKernel`) is
this kernel with the data rows of the family.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics NavierStokes.SpectralProfile

/-- The packed moments of the `601`-slot rows at `2^64`. -/
def energyMomentLiteral : ℕ := nat_literal% (packSlots 496 1201 (momentFormula 64 601))

/-- The stored energy moment literal is the exact width-496 packing of 1,201 formula coefficients at
precision 64. -/
theorem energyMomentLiteral_eq :
    energyMomentLiteral = packSlots 496 1201 (momentFormula 64 601) := by
  decide +kernel

/-- The energy kernel of the stored odd fields. -/
def storedEnergyKernel : EnergyKernel where
  N := 304
  lit := trigTableLiteral304
  F := 25
  M := 300
  L := 150
  w₁ := 128
  W := 496
  α := 2 ^ 72
  c := 2 ^ 205
  d := 2 ^ 279
  c0 := 2 ^ 64
  data := energyDataTable
  rows := energyRowTable
  moment := energyMomentLiteral

/-- The stored β-table for 304 intervals satisfies the `StoredTrig` contract at every table entry,
linking the literal to the checked trigonometric table. -/
theorem storedTrig304 : StoredTrig 304 trigTableLiteral304 := fun k ↦ by
  rw [← pairedWordEntry_trigTableWords304, trigTableWords304_eq]

private theorem modeVal_two {K : EnergyKernel} {tr : ℕ} (h : 2 ≤ tr) (j m : ℕ) :
    K.modeVal tr j m = K.modeVal 2 j m := by
  obtain ⟨n, rfl⟩ : ∃ n, tr = n + 2 := ⟨tr - 2, by omega⟩
  rfl

/-- All stored energy transforms through radial index 301 have magnitude at most `2^72`, at every
natural node index. Transform selectors above two use the same final transform. -/
theorem natAbs_modeVal_le (tr j : ℕ) {m : ℕ} (hm : m < 302) :
    (storedEnergyKernel.modeVal tr j m).natAbs ≤ 2 ^ 72 := by
  set K := storedEnergyKernel
  have key : ∀ tr' < 3, (K.modeVal tr' j m).natAbs ≤ 2 ^ 72 := fun tr' htr ↦ by
    have h := K.modeVal_sound (show 0 < 304 by norm_num) storedTrig304 htr j m
    have hT := abs_energyTransform_le tr' m (j * Real.pi / (2 * K.N))
    have hm' : (m : ℝ) ≤ 301 := by exact_mod_cast Nat.lt_succ_iff.mp hm
    have habs : |(K.modeVal tr' j m : ℝ)| ≤ 2 ^ 72 := by
      have h1 := abs_sub_abs_le_abs_sub (K.modeVal tr' j m : ℝ)
        (2 ^ 62 * energyTransform tr' m (j * Real.pi / (2 * K.N)))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)] at h1
      nlinarith
    have : ((K.modeVal tr' j m).natAbs : ℝ) ≤ 2 ^ 72 := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact habs
    exact_mod_cast this
  by_cases h : tr < 3
  · exact key tr h
  · rw [modeVal_two (by omega)]
    exact key 2 (by norm_num)

set_option exponentiation.threshold 600 in
/-- The concrete 25-field energy kernel satisfies all digit-fit, row-offset, moment-window and
Gram-product bounds with data cap `2^44`, angular cap `2^72` and moment cap `2^64`. -/
theorem storedEnergyKernel_valid : storedEnergyKernel.Valid (2 ^ 44) (2 ^ 72) (2 ^ 64) where
  hw₁ := by norm_num [storedEnergyKernel]
  hW := by norm_num [storedEnergyKernel]
  hL := by norm_num [storedEnergyKernel]
  data_lt := fun src m ↦ by
    rw [show storedEnergyKernel.w₁ * (storedEnergyKernel.F * storedEnergyKernel.L) =
      128 * (25 * 150) from rfl]
    exact Shifted.Zero.isDataTable.lt src m
  data_bound := fun src m _ hk ↦ Shifted.Zero.isDataTable.natAbs_signedSlot_le src m hk
  rows_lt := fun f l ↦ by
    rw [show storedEnergyKernel.W * storedEnergyKernel.q = 496 * (4 * 150 + 1) from rfl]
    exact energyRowTable_lt f l
  rows_bound := fun f l _ ht ↦ natAbs_signedSlot_energyRowTable_le f l ht
  mode_bound := fun tr j _ hm ↦ natAbs_modeVal_le tr j hm
  stage_fit := by norm_num [storedEnergyKernel]
  row_fit := by norm_num [storedEnergyKernel]
  offset := by norm_num [storedEnergyKernel]
  offset_le := by norm_num [storedEnergyKernel, slotBias_eq]
  moment_lt := by
    rw [show storedEnergyKernel.moment = energyMomentLiteral from rfl, energyMomentLiteral_eq,
      show storedEnergyKernel.W * (2 * storedEnergyKernel.q - 1) = 496 * 1201 from rfl]
    exact packSlots_lt fun r _ ↦ (momentFormula_le 64 601 r).trans_lt (by norm_num)
  moment_bound := fun r _ ↦ by
    rw [show storedEnergyKernel.moment = energyMomentLiteral from rfl, energyMomentLiteral_eq,
      show storedEnergyKernel.W = 496 from rfl,
      slot_packed_eq (fun r _ ↦ (momentFormula_le 64 601 r).trans_lt (by norm_num))]
    split_ifs
    · exact momentFormula_le 64 601 r
    · exact Nat.zero_le _
  window_fit := by norm_num [storedEnergyKernel, EnergyKernel.q]
  applied_offset := by norm_num [storedEnergyKernel, EnergyKernel.q]
  gram_fit := by norm_num [storedEnergyKernel, EnergyKernel.q]
  hc := by norm_num [storedEnergyKernel]
  hcd := by norm_num [storedEnergyKernel]

/-- The bound of the square sums of the rows at every node. -/
def energyShardR : ℕ := 2 ^ 342

/-- The stored values of the program group `g` at a node: the value of pair `i` in the signed slot
`4i + g` of 48 bits. -/
def energyStoredGroup (lit g : ℕ) : List ℤ :=
  (List.range 325).map fun i ↦ signedSlot 48 (4 * i + g) lit

end NavierStokes.Nonuniqueness.Determinant
