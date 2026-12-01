/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedData
public import NavierStokes.Nonuniqueness.Profile.ResidualProgram
public import NavierStokes.Nonuniqueness.Profile.PolarStencil
public import CAS.Numerics.Binary64Grid

/-!
# Data rows of the residual program from binary64 words

The residual program reads each coefficient array as packed rows of `150` signed slots of width
`224`, numerators over `2 ^ 120` (`rowArray`). A row of words gives such a row of numerators
rounded toward zero (`truncGridRow`), and `c` consecutive rows form one chunk
(`truncGridChunk`). The polar rows are the rounded polar overwrite of the radial rows, entry by
entry `round (-(3 x_m + m x_(m-1) - (m + 1) x_(m+1)) / (2 μ_l))` (`polarRoundRow`), which passes
the stencil check. A stored row passes `dataRowCheck` against its words when every slot is the
truncated numerator of its word and at most `2 ^ 125`; then the coefficients decoded from the
words are within `2 ^ -120` of the row and the rows are packed rows of the program
(`abs_publishedCoefficient_sub_rowArray_le`, `packedRows_of_guardRowCheck`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CompactifiedTrig

/-- The `150` words of a row as numerators on the grid `2 ^ -120`, rounded toward zero, in
biased slots of width `224`. -/
def truncGridRow (words : ℕ) : ℕ :=
  packSlots 224 150 fun l ↦ biasedGridWord 224 120 (slot 64 l words)

/-- The `c` rows `c k, …, c k + c - 1` of a row tree as one chunk of truncated rows. -/
def truncGridChunk {n : ℕ} (rows : Binary64WordTree n) (c k : ℕ) : ℕ :=
  packSlots (224 * 150) c fun r ↦ truncGridRow (rows.getNat (c * k + r))

/-- The polar row `m` from the radial rows `row` (with `M` rows): the polar overwrite rounded
to the nearest integer, in biased slots. The three radial rows are read once. -/
def polarRoundRow (M : ℕ) (row : ℕ → ℕ) (m : ℕ) : ℕ :=
  let r₀ := row (m - 1)
  let r₁ := row m
  let r₂ := row (m + 1)
  packSlots 224 150 fun l ↦
    let X : ℕ → ℕ → ℤ := fun i r ↦
      ((cond (Nat.blt i M) (slot 224 l r) (slotBias 224) : ℕ) : ℤ) - slotBias 224
    let μ : ℤ := (2 * l + 2) * (2 * l + 3)
    let N : ℤ := (m + 1) * X (m + 1) r₂ - 3 * X m r₁ - m * X (m - 1) r₀
    Int.toNat ((N + μ) / (2 * μ) + slotBias 224)

/-- The `c` polar rows `c k, …, c k + c - 1` as one chunk. -/
def polarRoundChunk (M : ℕ) (row : ℕ → ℕ) (c k : ℕ) : ℕ :=
  packSlots (224 * 150) c fun r ↦ polarRoundRow M row (c * k + r)

/-- The guard of a row: every one of its `150` signed slots is at most `2 ^ 125`. -/
def guardRowCheck (row : ℕ) : Bool :=
  natAll 150 fun l ↦ Nat.ble (slotAbs 224 l row) (2 ^ 125)

/-- The check of a stored data row against its row of words: truncated numerators and guard. -/
def dataRowCheck (row words : ℕ) : Bool :=
  gridRowTruncCheck 224 120 row words 150 && guardRowCheck row

/-- A passing guard bounds all 150 signed 224-bit row coefficients by `2^125` in magnitude. -/
theorem natAbs_le_of_guardRowCheck {row : ℕ} (h : guardRowCheck row = true) {l : ℕ}
    (hl : l < 150) : (signedSlot 224 l row).natAbs ≤ 2 ^ 125 := by
  have h2 : slotAbs 224 l row ≤ 2 ^ 125 := Nat.le_of_ble_eq_true (natAll_spec h hl)
  have h3 := cast_slotAbs 224 l row
  rw [Int.abs_eq_natAbs] at h3
  have h4 : slotAbs 224 l row = (signedSlot 224 l row).natAbs := by exact_mod_cast h3
  omega

/-- Rows of slots whose guard checks pass are packed rows of the program. -/
theorem packedRows_of_guardRowCheck {M' : ℕ} {row : ℕ → ℕ}
    (hlt : ∀ m, row m < 2 ^ (224 * 150)) (h : ∀ m < M', guardRowCheck (row m) = true) :
    PackedRows M' row :=
  ⟨fun m _ ↦ hlt m, fun m hm _ hl ↦ natAbs_le_of_guardRowCheck (h m hm) hl⟩

/-- The coefficients decoded from the words are within `2 ^ -120` of the checked rows. -/
theorem abs_publishedCoefficient_sub_rowArray_le {M : ℕ} {flat : Binary64WordTree (M * 150)}
    {rows : Binary64WordTree M}
    (hget : ∀ (m : Fin M) (l : Fin 150),
      flat.get ⟨150 * m.val + l.val, by have := m.isLt; have := l.isLt; omega⟩ =
        slot 64 l (rows.get m))
    {row : ℕ → ℕ} (h : ∀ m : Fin M, dataRowCheck (row m) (rows.getNat m) = true)
    (m : Fin M) (l : Fin 150) :
    |((publishedCoefficient flat m l : ℚ) : ℝ) - ((rowArray M row m l : ℚ) : ℝ)| ≤
      1 / 2 ^ 120 := by
  have hm := h m
  simp only [dataRowCheck, Bool.and_eq_true] at hm
  have hs := gridSlotTruncCheck_of_gridRowTruncCheck hm.1 l.isLt
  rw [Binary64WordTree.getNat_eq_get] at hs
  have key := abs_binary64DyadicValue_sub_signedSlot_le hs
  rw [cast_rowArray]
  change |((binary64DyadicValue (flat.get _) : ℚ) : ℝ) - _| ≤ _
  rw [hget m l]
  exact key

end NavierStokes.SpectralProfile
