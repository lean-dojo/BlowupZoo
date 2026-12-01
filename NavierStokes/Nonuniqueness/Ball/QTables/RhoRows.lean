/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P0H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P0H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P1H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P1H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P2H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P2H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P3H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P3H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P4H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P4H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P5H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P5H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P6H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P6H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P7H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P7H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P8H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P8H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P9H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P9H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P10H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P10H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P11H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P11H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P12H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P12H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P13H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P13H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P14H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P14H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P15H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P15H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P16H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P16H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P17H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P17H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P18H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P18H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P19H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P19H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P20H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P20H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P21H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P21H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P22H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P22H1
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P23H0
public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P23H1

/-!
# The stored weighted radial modes of the compensation entries

`rhoRow t p i` reads the row of the `300` weighted radial modes of type `t` at node `i` of
panel `p` from the shard literals; `rhoRow_eq` identifies it with the packed `rhoWeighted`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The shard literal holding node `i` of panel `p`. -/
def rhoRowsShard (p i : ℕ) : ℕ :=
  if p = 0 then (if i < 16 then rhoRowsP0H0 else rhoRowsP0H1) else
  if p = 1 then (if i < 16 then rhoRowsP1H0 else rhoRowsP1H1) else
  if p = 2 then (if i < 16 then rhoRowsP2H0 else rhoRowsP2H1) else
  if p = 3 then (if i < 16 then rhoRowsP3H0 else rhoRowsP3H1) else
  if p = 4 then (if i < 16 then rhoRowsP4H0 else rhoRowsP4H1) else
  if p = 5 then (if i < 16 then rhoRowsP5H0 else rhoRowsP5H1) else
  if p = 6 then (if i < 16 then rhoRowsP6H0 else rhoRowsP6H1) else
  if p = 7 then (if i < 16 then rhoRowsP7H0 else rhoRowsP7H1) else
  if p = 8 then (if i < 16 then rhoRowsP8H0 else rhoRowsP8H1) else
  if p = 9 then (if i < 16 then rhoRowsP9H0 else rhoRowsP9H1) else
  if p = 10 then (if i < 16 then rhoRowsP10H0 else rhoRowsP10H1) else
  if p = 11 then (if i < 16 then rhoRowsP11H0 else rhoRowsP11H1) else
  if p = 12 then (if i < 16 then rhoRowsP12H0 else rhoRowsP12H1) else
  if p = 13 then (if i < 16 then rhoRowsP13H0 else rhoRowsP13H1) else
  if p = 14 then (if i < 16 then rhoRowsP14H0 else rhoRowsP14H1) else
  if p = 15 then (if i < 16 then rhoRowsP15H0 else rhoRowsP15H1) else
  if p = 16 then (if i < 16 then rhoRowsP16H0 else rhoRowsP16H1) else
  if p = 17 then (if i < 16 then rhoRowsP17H0 else rhoRowsP17H1) else
  if p = 18 then (if i < 16 then rhoRowsP18H0 else rhoRowsP18H1) else
  if p = 19 then (if i < 16 then rhoRowsP19H0 else rhoRowsP19H1) else
  if p = 20 then (if i < 16 then rhoRowsP20H0 else rhoRowsP20H1) else
  if p = 21 then (if i < 16 then rhoRowsP21H0 else rhoRowsP21H1) else
  if p = 22 then (if i < 16 then rhoRowsP22H0 else rhoRowsP22H1) else
  if i < 16 then rhoRowsP23H0 else rhoRowsP23H1

/-- The stored row of type `t` at node `i` of panel `p`. -/
def rhoRow (t p i : ℕ) : ℕ := slot (82 * 300) (2 * (i % 16) + t) (rhoRowsShard p i)

/-- At all 32 nodes of each of the 24 panels, the stored row encodes the 300 weighted radial-mode
integers in signed 82-bit slots. -/
theorem rhoRow_eq {t p i : ℕ} (ht : t < 2) (hp : p < 24) (hi : i < 32) :
    rhoRow t p i = packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted t m p i) := by
  unfold rhoRow rhoRowsShard
  rcases (show i < 16 ∨ 16 ≤ i by omega) with hi' | hi'
  · have hi : i < 16 := hi'
    rw [show i % 16 = i - 0 by omega]
    interval_cases p
    · simp only [↓reduceIte, hi]
      exact (rhoRowsP0H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP1H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP2H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP3H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP4H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP5H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP6H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP7H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP8H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP9H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP10H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP11H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP12H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP13H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP14H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP15H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP16H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP17H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP18H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP19H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP20H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP21H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP22H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi]
      exact (rhoRowsP23H0_spec ⟨2 * (i - 0) + t, by omega⟩).trans (by
        rw [show (2 * (i - 0) + t) % 2 = t by omega,
          show 0 + (2 * (i - 0) + t) / 2 = i by omega])
  · have hi2 : ¬ i < 16 := by omega
    rw [show i % 16 = i - 16 by omega]
    interval_cases p
    · simp only [↓reduceIte, hi2]
      exact (rhoRowsP0H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP1H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP2H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP3H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP4H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP5H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP6H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP7H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP8H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP9H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP10H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP11H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP12H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP13H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP14H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP15H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP16H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP17H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP18H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP19H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP20H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP21H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP22H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])
    · simp only [↓reduceIte, Nat.reduceEqDiff, hi2]
      exact (rhoRowsP23H1_spec ⟨2 * (i - 16) + t, by omega⟩).trans (by
        rw [show (2 * (i - 16) + t) % 2 = t by omega,
          show 16 + (2 * (i - 16) + t) / 2 = i by omega])

end NavierStokes.Nonuniqueness.Ball
