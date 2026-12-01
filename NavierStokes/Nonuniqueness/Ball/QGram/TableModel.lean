/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeSound

/-!
# The coefficients of the table kernel

The rows of the table kernel (`NavierStokes.Nonuniqueness.Ball.QGram.TableKernel`) as functions of
their slots, from the coefficients `Qc` of the entry rows, `pc` of the frame components of a field
and `tc` of the table rows: `qPartCoeff` (the part of type `τ` of component `i` of `∑_I P_iI ψ_I`),
`wCoeff` (the rows `w`), `tgCoeff` (the moment-weighted rows), `tdCoeff` (the difference rows), and
the two parts of the pairing of two fields, `tablePairRat` on the grid `2 ^ (-104)` and
`tablePairPi` (multiplying `π / 2`) on the grid `2 ^ (-112)`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- The coefficients of the part of type `τ` of component `i` of `∑_I P_iI ψ_I` (`799` slots,
grid `2 ^ (-108)`). -/
def qPartCoeff (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (i : Fin 3) (τ : Bool) (x : ℕ) : ℤ :=
  ∑ I : Fin 3, if (entryIsSin (compensationSlot i I) != compIsSin I) = τ then
    zSign (entryIsSin (compensationSlot i I)) (compIsSin I) *
      zConv 601 199 (Qc (compensationSlot i I)) (pc I) x
  else 0

/-- The coefficients of the table row `(i, τ)` at the slots of the rows `w` (frequency `0` at
slot `399`). -/
def tableShift (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3) (τ : Bool) (x : ℕ) : ℤ :=
  if 99 ≤ x ∧ x < 700 then tc i τ (x - 99) else 0

/-- The coefficients of the row `w_{iτ}` (`799` slots, grid `2 ^ (-56)`). -/
def wCoeff (Qc : Fin 6 → ℕ → ℤ) (pc : Fin 3 → ℕ → ℤ) (tc : Fin 3 → Bool → ℕ → ℤ) (i : Fin 3)
    (τ : Bool) (x : ℕ) : ℤ :=
  if x < 799 then zShift 52 (qPartCoeff Qc pc i τ x - sqrtTwoPiFixed * tableShift tc i τ x)
  else 0

/-- The coefficients of the moment-weighted row of `w` (`799` slots, grid `2 ^ (-48)`). -/
def tgCoeff (w μc : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < 799 then zShift 56 (zConv 799 1597 w μc (798 + x)) else 0

/-- The coefficients of the difference row `w[x + 1] - w[x - 1]` (`799` slots). -/
def tdCoeff (w : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < 799 then w (x + 1) - (if x = 0 then 0 else w (x - 1)) else 0

/-- The rational part of the pairing of the rows `wa` of one field and `wb` of another
(grid `2 ^ (-104)`). -/
def tablePairRat (wa wb : Fin 3 → Bool → ℕ → ℤ) (μc : ℕ → ℤ) : ℤ :=
  ∑ i : Fin 3, ∑ x ∈ range 799, (wa i false x * tgCoeff (wb i false) μc (798 - x) -
    wa i true x * tgCoeff (wb i true) μc (798 - x))

/-- The part multiplying `π / 2` of the pairing of the rows `wa` and `wb` (grid
`2 ^ (-112)`). -/
def tablePairPi (wa wb : Fin 3 → Bool → ℕ → ℤ) : ℤ :=
  ∑ i : Fin 3, ∑ x ∈ range 799, (wa i false x * tdCoeff (wb i true) (798 - x) +
    wa i true x * tdCoeff (wb i false) (798 - x))

end NavierStokes.Nonuniqueness.Ball
