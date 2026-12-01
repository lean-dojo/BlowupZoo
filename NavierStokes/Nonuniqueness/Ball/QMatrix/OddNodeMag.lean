/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.NodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.SectorRows
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.NodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.SectorRows

/-!
# Magnitudes of the odd node values

`oddNodeMag a` bounds the rounded node values of the odd mode `a` (on the grid `2 ^ (-48)`)
at all `768` nodes and both components (`abs_oddNodeRowE_sub_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Row `r` of the odd node rows: component `r % 2`, node `r / 2 % 32` of panel `r / 64`. -/
def oddNodeRowAt (r : ℕ) : ℕ := oddNodeRowE (r % 2) (r / 64) (r / 2 % 32)

/-- The magnitude table of the odd node rows, computed during elaboration. -/
def oddNodeMagTable : ℕ := computed_nat% (nodeMagTable 1260 oddNodeRowAt 1536)

/-- The bound of the rounded node values of the odd mode `a`, in units of `2 ^ (-48)`. -/
def oddNodeMag (a : ℕ) : ℕ := slot 64 a oddNodeMagTable

/-- The offsets of the magnitude table, computed during elaboration. -/
def oddNodeMagOff : ℕ := computed_nat% (nodeMagOff 1260 oddNodeMag)

/-- The stored offset row is exactly the offset construction from the 1260 odd magnitude bounds, so
the packed comparison uses the intended bound for each mode. -/
theorem oddNodeMagOff_eq : oddNodeMagOff = nodeMagOff 1260 oddNodeMag := by
  cega [fast]

/-- All 1536 component/node rows of the odd sector pass `nodeMagCheck` against those offsets; row
`r` encodes component `r % 2`, panel `r / 64` and node `r / 2 % 32`. -/
theorem oddNodeMag_check : ∀ r : Fin 1536,
    nodeMagCheck 1260 oddNodeMagOff (oddNodeRowAt r) = true := by
  cega [fast, batch := 64]

/-- Every rounded node value of the odd mode `a` is at most `oddNodeMag a`. -/
theorem abs_oddNodeRowE_sub_le {c p i a : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32)
    (ha : a < 1260) : |(slot 210 a (oddNodeRowE c p i) : ℤ) - 2 ^ 61| ≤ (oddNodeMag a : ℤ) := by
  have hr : 64 * p + 2 * i + c < 1536 := by omega
  have h := oddNodeMag_check ⟨64 * p + 2 * i + c, hr⟩
  have e1 : (64 * p + 2 * i + c) % 2 = c := by omega
  have e2 : (64 * p + 2 * i + c) / 64 = p := by omega
  have e3 : (64 * p + 2 * i + c) / 2 % 32 = i := by omega
  simp only [oddNodeRowAt, e1, e2, e3] at h
  rw [oddNodeMagOff_eq] at h
  have hlt : oddNodeRowE c p i < 2 ^ (210 * 1260) := by
    rw [oddNodeRowE_eq hc hp hi]
    unfold nodeRowCert wideNodeRow
    split_ifs
    · exact packSlots_lt fun k _ ↦ lt_of_le_of_lt (Nat.sub_le _ _)
        ((slot_lt 80 k _).trans (by norm_num))
    · positivity
  exact abs_slot_sub_le_of_nodeMagCheck (oddNodeRowE_slot_lt c p i) hlt h ha

end NavierStokes.Nonuniqueness.Ball
