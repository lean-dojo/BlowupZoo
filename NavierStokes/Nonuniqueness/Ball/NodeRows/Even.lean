/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP0
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP1
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP2
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP3
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP4
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP5
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP6
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP7
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP8
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP9
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP10
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP11
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP12
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP13
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP14
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP15
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP16
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP17
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP18
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP19
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP20
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP21
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP22
public import NavierStokes.Nonuniqueness.Ball.NodeRows.EvenP23

/-!
# The stored radial factors of the even modes at the nodes

`evenNodeRow c p i` reads the widened row of component `c` at node `i` of panel `p` from the
shard literals; `evenNodeRow_eq` identifies it with `nodeRowCert` of `evenRadialNodeValue c p i`,
and `evenNodeRow_pos` shows that the guard of `nodeRowCert` passed.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The shard literal of panel `p`. -/
def evenNodeRowsPanel (p : ℕ) : ℕ :=
  if p = 0 then evenNodeRowsP0 else
  if p = 1 then evenNodeRowsP1 else
  if p = 2 then evenNodeRowsP2 else
  if p = 3 then evenNodeRowsP3 else
  if p = 4 then evenNodeRowsP4 else
  if p = 5 then evenNodeRowsP5 else
  if p = 6 then evenNodeRowsP6 else
  if p = 7 then evenNodeRowsP7 else
  if p = 8 then evenNodeRowsP8 else
  if p = 9 then evenNodeRowsP9 else
  if p = 10 then evenNodeRowsP10 else
  if p = 11 then evenNodeRowsP11 else
  if p = 12 then evenNodeRowsP12 else
  if p = 13 then evenNodeRowsP13 else
  if p = 14 then evenNodeRowsP14 else
  if p = 15 then evenNodeRowsP15 else
  if p = 16 then evenNodeRowsP16 else
  if p = 17 then evenNodeRowsP17 else
  if p = 18 then evenNodeRowsP18 else
  if p = 19 then evenNodeRowsP19 else
  if p = 20 then evenNodeRowsP20 else
  if p = 21 then evenNodeRowsP21 else
  if p = 22 then evenNodeRowsP22 else
  evenNodeRowsP23

/-- The stored widened row of component `c` at node `i` of panel `p`. -/
def evenNodeRow (c p i : ℕ) : ℕ := slot (210 * 1257) (2 * i + c) (evenNodeRowsPanel p)

/-- For both components at all 32 nodes of 24 panels, the stored even row is the certified widening
of its 1257 signed 80-bit radial values to 210-bit slots with bias `2^61`, or zero if the guard
fails. -/
theorem evenNodeRow_eq {c p i : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32) :
    evenNodeRow c p i =
      nodeRowCert (evenRadialNodeValue c p i % 2 ^ (80 * 1257)) 1257 := by
  unfold evenNodeRow evenNodeRowsPanel
  interval_cases p
  · simp only [↓reduceIte]
    exact (evenNodeRowsP0_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP1_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP2_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP3_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP4_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP5_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP6_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP7_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP8_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP9_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP10_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP11_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP12_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP13_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP14_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP15_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP16_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP17_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP18_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP19_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP20_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP21_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP22_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP23_spec ⟨2 * i + c, by omega⟩).trans (by
      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])

/-- Every stored even node row is nonzero, so its certified-widening guard passed. -/
theorem evenNodeRow_pos {c p i : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32) :
    0 < evenNodeRow c p i := by
  unfold evenNodeRow evenNodeRowsPanel
  interval_cases p
  · simp only [↓reduceIte]
    exact (evenNodeRowsP0_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP1_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP2_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP3_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP4_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP5_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP6_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP7_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP8_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP9_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP10_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP11_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP12_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP13_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP14_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP15_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP16_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP17_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP18_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP19_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP20_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP21_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP22_pos ⟨2 * i + c, by omega⟩)
  · simp only [↓reduceIte, Nat.reduceEqDiff]
    exact (evenNodeRowsP23_pos ⟨2 * i + c, by omega⟩)

end NavierStokes.Nonuniqueness.Ball
