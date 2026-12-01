/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S0H0
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S0H1
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S0H2
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S1H0
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S1H1
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S1H2
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S2H0
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S2H1
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S2H2
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S3H0
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S3H1
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S3H2
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S4H0
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S4H1
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S4H2
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S5H0
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S5H1
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S5H2

/-!
# The stored radial combinations of the compensation entries

`gNodeRowStored s p i` reads the row of the `150` radial combinations of entry `s` at node `i` of
panel `p` from the shard literals; it equals `gNodeRow s p i` (`gNodeRowStored_eq`) and every
slot lies below `2 ^ 64` (`gNodeRowStored_high`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The shard literal of entry `s` holding panels `8 h` to `8 h + 7`. -/
def gNodeShard (s : Fin 6) (h : ℕ) : ℕ :=
  if s.val = 0 then (if h = 0 then gNodeRowsS0H0 else if h = 1 then gNodeRowsS0H1
    else gNodeRowsS0H2) else
  if s.val = 1 then (if h = 0 then gNodeRowsS1H0 else if h = 1 then gNodeRowsS1H1
    else gNodeRowsS1H2) else
  if s.val = 2 then (if h = 0 then gNodeRowsS2H0 else if h = 1 then gNodeRowsS2H1
    else gNodeRowsS2H2) else
  if s.val = 3 then (if h = 0 then gNodeRowsS3H0 else if h = 1 then gNodeRowsS3H1
    else gNodeRowsS3H2) else
  if s.val = 4 then (if h = 0 then gNodeRowsS4H0 else if h = 1 then gNodeRowsS4H1
    else gNodeRowsS4H2) else
  (if h = 0 then gNodeRowsS5H0 else if h = 1 then gNodeRowsS5H1
    else gNodeRowsS5H2)

/-- The stored row of entry `s` at node `i` of panel `p`. -/
def gNodeRowStored (s : Fin 6) (p i : ℕ) : ℕ :=
  slot (136 * 150) (32 * (p % 8) + i) (gNodeShard s (p / 8))

/-- For each of the six entries at all 768 radial nodes, the stored row equals the rounded
compensation-combination program. -/
theorem gNodeRowStored_eq (s : Fin 6) {p i : ℕ} (hp : p < 24) (hi : i < 32) :
    gNodeRowStored s p i = gNodeRow s p i := by
  unfold gNodeRowStored gNodeShard
  rcases (show p / 8 = 0 ∨ p / 8 = 1 ∨ p / 8 = 2 by omega) with h0 | h0 | h0
  · have hh : p / 8 = 0 := by omega
    fin_cases s
    · simp only [↓reduceIte, hh]
      rw [gNodeRowsS0H0_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS1H0_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS2H0_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS3H0_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS4H0_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS5H0_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
  · have hh : p / 8 = 1 := by omega
    fin_cases s
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS0H1_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS1H1_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS2H1_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS3H1_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS4H1_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS5H1_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
  · have hh : p / 8 = 2 := by omega
    fin_cases s
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS0H2_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS1H2_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS2H2_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS3H2_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS4H2_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      rw [gNodeRowsS5H2_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]
      congr 1 <;> first | omega | (dsimp only; omega)

/-- Every stored compensation-combination row has zero bits in the guarded high part of its 150
slots. -/
theorem gNodeRowStored_high (s : Fin 6) {p i : ℕ} (hp : p < 24) (hi : i < 32) :
    Nat.land (gNodeRowStored s p i) gHighMask = 0 := by
  unfold gNodeRowStored gNodeShard
  rcases (show p / 8 = 0 ∨ p / 8 = 1 ∨ p / 8 = 2 by omega) with h0 | h0 | h0
  · have hh : p / 8 = 0 := by omega
    fin_cases s
    · simp only [↓reduceIte, hh]
      exact gNodeRowsS0H0_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS1H0_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS2H0_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS3H0_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS4H0_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS5H0_high ⟨32 * (p % 8) + i, by omega⟩
  · have hh : p / 8 = 1 := by omega
    fin_cases s
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS0H1_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS1H1_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS2H1_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS3H1_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS4H1_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS5H1_high ⟨32 * (p % 8) + i, by omega⟩
  · have hh : p / 8 = 2 := by omega
    fin_cases s
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS0H2_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS1H2_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS2H2_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS3H2_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS4H2_high ⟨32 * (p % 8) + i, by omega⟩
    · simp only [↓reduceIte, Nat.reduceEqDiff, hh]
      exact gNodeRowsS5H2_high ⟨32 * (p % 8) + i, by omega⟩

end NavierStokes.Nonuniqueness.Ball
