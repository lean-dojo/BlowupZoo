/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.Programs

/-!
# The programs of the node kernel for a list of fields with tables on the window `399`

## Motivation

The node kernel of the forcing rows (`Forcing.forcingNodeOut`) pairs the fields of a sector, each
against a table of `601` slots, the frequencies up to `300` in `θ`. The raw residual columns of
the odd family of Hou, Wang and Yang (arXiv:2509.25116v3, (4.78), p. 43) are `Q ψ̄_j` plus a
table whose rows in `θ` reach the frequency `1001`, and whose part above the frequency `300` is
too large to be dropped: in floating point it costs `1.2·10⁻⁵` in the matrix `G_BR`, against a
radius of `2·10⁻⁶`, while the part above `399` costs `3·10⁻¹⁰`. The matrix `G_BR` also pairs a
field with a table against a field without one, with the same modes. Which programs does the
kernel run when the table has the `799` slots of the rows that it pairs anyway, and when the
fields of a node are a list, in which a mode field may stand twice with two tables?

## The idea

The kernel forms, for every field, the six rows `w = u - c p` on the window `399`: `u` is the
product of the entry rows of `Q` (window `300`) with the frame components of the field (window
`99`), and `p` is the table. Level 8's program has `p` on the window `300` and moves it up by
`99` slots. Here `p` is a row of `799` slots and is subtracted as it is. Everything after the
rows `w` is level 8's and is used unchanged: the rows `U`, `V` of a field, the pairings of all
pairs of a list, the guards.

A field of the list is a pair of the index of a mode field of the sector and a table. So the
list may hold the 25 columns `Q ψ̄_j + T_j` and then some of the fields `Q ψ̄_i` once more, with
the zero table: the pairs of the output are then the Gram numbers of the columns and their
pairings with the fields `Q ψ̄_i`.

This module has the definitions that a certificate module evaluates, and nothing else, so that
a change in a proof about the programs does not make the kernel repeat a node.

## Main results

Definitions only (scope: all type assignments `isSin`, all sector data, all lists of fields,
all tables, all caps).

* `wideRow isSin q psi t i τ`, `wideRows isSin q psi t`: the rows `w` of a field against a table
  of `799` slots, and the six of them.
* `wideFieldOk psi t w μ`: the guards of the rows of a field.
* `wideNodeOut isSin D q μ row0 row1 fs ac gc wc`: the output of a node for the list `fs` of
  fields.

## Relations

`Forcing.forcingPart` (`Exact/Forcing/Programs.lean`); `Ball.Six`, `TableRows`, `sqrtTwoPiFixed`,
`gramPsiSums`, `psiRows`, `tri`, `uRow`, `tuRow`, `tvRow`, `tgRow`, `tablePairsPackedFrom`,
`entryL1Ok` (`Ball/QGram/Kernel.lean`, `TableKernel.lean`) and SymLean's signed packed rows.
`Forcing.forcingRow isSin q psi t` is `wideRow isSin q psi` at the table `t` moved up by `99`
slots, and `Forcing.forcingNodeOut` is the case of the list of all fields of the sector with
such tables, up to the guard of the table rows (`601` slots there, `799` here); neither link
is stated in Lean. The meaning of the output is in `NodeSound.lean`.

## What stays open

Nothing here: a definition proves nothing. That `Forcing.forcingNodeOut` is a case of
`wideNodeOut` is not proved.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- The row `w_{iτ} = u_{iτ} - c p_{iτ}` of a field against a table on the window `399`, rounded
from `2 ^ (-108)` to `2 ^ (-56)` (`799` slots): `u_{iτ}` is `forcingPart isSin q psi i τ`, `p` the
row `t.get i τ` of the table, `799` slots on the grid `2 ^ (-48)` with the frequency `0` at the
slot `399`, and `c = ⌊√(2π) 2 ^ 60⌋`. -/
def wideRow (isSin : Fin 6 → Bool) (q : Six) (psi : Fin 3 → ℤ) (t : TableRows) (i : Fin 3)
    (τ : Bool) : ℤ :=
  zRound 128 799 52
    (Int.sub (forcingPart isSin q psi i τ) (Int.mul sqrtTwoPiFixed (t.get i τ)))

/-- The six rows `w` of a field against a table on the window `399`, in the order
`(0, cos), (0, sin), (1, cos), …`. -/
def wideRows (isSin : Fin 6 → Bool) (q : Six) (psi : Fin 3 → ℤ) (t : TableRows) : Six :=
  ⟨wideRow isSin q psi t 0 false, wideRow isSin q psi t 0 true,
    wideRow isSin q psi t 1 false, wideRow isSin q psi t 1 true,
    wideRow isSin q psi t 2 false, wideRow isSin q psi t 2 true⟩

/-- The guards of the rows of a field against a table on the window `399`: the frame components
fit `58` bits, the `799` slots of the table rows `61`, the rows `w` `56` and the rows `g` `58`.
They are level 8's `tableFieldOk` with `799` slots of a table row in the place of `601`. -/
def wideFieldOk (psi : ℤ × ℤ × ℤ) (t : TableRows) (w : Six) (μ : ℤ) : Bool :=
  zGuard 128 199 58 psi.1 && zGuard 128 199 58 psi.2.1 && zGuard 128 199 58 psi.2.2 &&
    zGuard 128 799 61 t.r0c && zGuard 128 799 61 t.r0s && zGuard 128 799 61 t.r1c &&
    zGuard 128 799 61 t.r1s && zGuard 128 799 61 t.r2c && zGuard 128 799 61 t.r2s &&
    zGuard 128 799 56 w.r0 && zGuard 128 799 56 w.r1 && zGuard 128 799 56 w.r2 &&
    zGuard 128 799 56 w.r3 && zGuard 128 799 56 w.r4 && zGuard 128 799 56 w.r5 &&
    zGuard 128 799 58 (tgRow w.r0 μ) && zGuard 128 799 58 (tgRow w.r1 μ) &&
    zGuard 128 799 58 (tgRow w.r2 μ) && zGuard 128 799 58 (tgRow w.r3 μ) &&
    zGuard 128 799 58 (tgRow w.r4 μ) && zGuard 128 799 58 (tgRow w.r5 μ)

/-- **The output of the kernel at a node for a list of fields with tables on the window
`399`.** The field `k` of the list `fs` is the mode field `fs[k].1` of the sector `D` against
the table `fs[k].2`. The output holds the pairings `(rational part, part multiplying π / 2)` of
all pairs `a ≤ b` of the list, two slots of width `128` per pair, plus `2 ^ 127`, in the order
`(0, 0), (0, 1), …, (1, 1), …`; one slot above them is `1` if every guard passes. The guards are
those of `Forcing.forcingNodeOut`: the entry rows fit `56` bits, the group combinations `58`,
the rows of every field (`wideFieldOk`), and the sums of absolute values of the entry rows (cap
`gc`), of the frame components (cap `ac`) and of the rows `w` (cap `wc`). -/
def wideNodeOut (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (fs : List (ℕ × TableRows)) (ac gc wc : ℕ) : ℕ :=
  let sums := gramPsiSums D row0 row1
  let fields := fs.map fun f ↦
    let psi := psiRows D.F f.1 sums.1
    (psi, f.2, wideRows isSin q (tri psi) f.2)
  let rows := fields.map fun f ↦ (tuRow f.2.2, tvRow f.2.2 μ)
  let P := tablePairsPackedFrom rows (0, 0)
  let ok := zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 && sums.2 &&
    fields.all (fun f ↦ wideFieldOk f.1 f.2.1 f.2.2 μ) &&
    entryL1Ok q gc &&
    fields.all (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    rows.all (fun r ↦ Nat.ble (zAbsSum 128 4794 r.1) wc)
  Nat.add P.1 (Nat.shiftLeft (if ok then 1 else 0) (Nat.mul 128 P.2))

end NavierStokes.Nonuniqueness.Exact.OddBall
