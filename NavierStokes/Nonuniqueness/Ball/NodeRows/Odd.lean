/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP0
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP1
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP2
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP3
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP4
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP5
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP6
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP7
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP8
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP9
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP10
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP11
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP12
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP13
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP14
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP15
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP16
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP17
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP18
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP19
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP20
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP21
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP22
public import NavierStokes.Nonuniqueness.Ball.NodeRows.OddP23

/-!
# The stored radial factors of the odd modes at the nodes

`oddNodeRow c p i` reads the widened row of component `c` at node `i` of panel `p` from the
shard literals; `oddNodeRow_eq` identifies it with `nodeRowCert` of `oddRadialNodeValue c p i`,
and `oddNodeRow_pos` shows that the guard of `nodeRowCert` passed.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The shard literal of panel `p`. -/
def oddNodeRowsPanel (p : ℕ) : ℕ :=
  if p = 0 then oddNodeRowsP0 else
  if p = 1 then oddNodeRowsP1 else
  if p = 2 then oddNodeRowsP2 else
  if p = 3 then oddNodeRowsP3 else
  if p = 4 then oddNodeRowsP4 else
  if p = 5 then oddNodeRowsP5 else
  if p = 6 then oddNodeRowsP6 else
  if p = 7 then oddNodeRowsP7 else
  if p = 8 then oddNodeRowsP8 else
  if p = 9 then oddNodeRowsP9 else
  if p = 10 then oddNodeRowsP10 else
  if p = 11 then oddNodeRowsP11 else
  if p = 12 then oddNodeRowsP12 else
  if p = 13 then oddNodeRowsP13 else
  if p = 14 then oddNodeRowsP14 else
  if p = 15 then oddNodeRowsP15 else
  if p = 16 then oddNodeRowsP16 else
  if p = 17 then oddNodeRowsP17 else
  if p = 18 then oddNodeRowsP18 else
  if p = 19 then oddNodeRowsP19 else
  if p = 20 then oddNodeRowsP20 else
  if p = 21 then oddNodeRowsP21 else
  if p = 22 then oddNodeRowsP22 else
  oddNodeRowsP23

/-- The stored widened row of component `c` at node `i` of panel `p`. -/
def oddNodeRow (c p i : ℕ) : ℕ := slot (210 * 1260) (2 * i + c) (oddNodeRowsPanel p)

/-- For both components at all 32 nodes of 24 panels, the stored odd row is the certified widening
of its 1260 signed 80-bit radial values to 210-bit slots with bias `2^61`, or zero if the guard
fails. -/
theorem oddNodeRow_eq {c p i : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32) :
    oddNodeRow c p i =
      nodeRowCert (oddRadialNodeValue c p i % 2 ^ (80 * 1260)) 1260 := by
  unfold oddNodeRow oddNodeRowsPanel
  interval_cases p
  · simp only [↓reduceIte]
    exact (oddNodeRowsP0_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP1_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP2_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP3_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP4_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP5_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP6_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP7_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP8_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP9_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP10_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP11_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP12_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP13_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP14_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP15_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP16_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP17_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP18_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP19_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP20_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP21_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP22_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP23_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])

/-- Every stored odd node row is nonzero, so its certified-widening guard passed. -/
theorem oddNodeRow_pos {c p i : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32) :
    0 < oddNodeRow c p i := by
  unfold oddNodeRow oddNodeRowsPanel
  interval_cases p
  · simp only [↓reduceIte]
    exact (oddNodeRowsP0_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP1_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP2_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP3_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP4_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP5_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP6_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP7_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP8_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP9_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP10_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP11_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP12_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP13_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP14_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP15_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP16_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP17_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP18_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP19_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP20_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP21_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP22_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (oddNodeRowsP23_pos ⟨2 * i + c, by omega⟩)

end NavierStokes.Nonuniqueness.Ball
