/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel

/-!
# The programs of the forcing rows at a node

## Motivation

Level 8's table kernel forms the fields `Q ψ_a` at a node and pairs them against `sin θ`, but it
has the types (cosine or sine in `θ`) of the six entries of its own `Q` written into the code.
Which programs does the kernel run when the types are an argument, so that the same kernel serves
the `Q` of November 2026 of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

At a node every entry of `Q` is a two-sided row of coefficients in `θ` and so is every frame
component of a field `ψ_a`. Component `i` of `Q ψ_a` is the sum over `I` of the products of the
entry `(i, I)` with component `I` of the field. A product of a cosine or sine row with a cosine or
sine row is a cosine row or a sine row, and which one it is depends only on the two types. So
every component has a cosine part and a sine part, each a sum of the products of one type, with a
sign `-1` for a product of two sines. Level 8's program does this with the types of the March
`Q`. The programs here are the same four programs with the types as a function
`isSin : Fin 6 → Bool` of the stored entry, and nothing else changed: the rows minus a table, the
six rows of a field, and the output of a node with the pairings of all pairs of fields and the
flag of the guards.

This module has the definitions that a certificate module evaluates, and nothing else, so that a
change in a proof about the programs does not make the kernel repeat a check.

## Main results

Definitions only (scope: all type assignments `isSin`, all rows, tables, sector data and caps).

* `forcingPart isSin q psi i τ`: the part of type `τ` of component `i` of `∑_I P_iI ψ_I`.
* `forcingRow isSin q psi t i τ`, `forcingRows isSin q psi t`: the rows `w_{iτ}` of a field against
  a table, and the six of them.
* `forcingNodeOut isSin D q μ row0 row1 tab ac gc wc`: the output of a node.
* `forcingPart_entryIsSin`, `forcingRow_entryIsSin`, `forcingRows_entryIsSin`,
  `forcingNodeOut_entryIsSin`: for `isSin = entryIsSin` these are level 8's `qPart`, `wRow`,
  `wRows`, `tableNodeOut`.

## Relations

Everything else in the programs is level 8's and is used as it is: `Six`, `TableRows`,
`compIsSin`, `zSigned`, `sqrtTwoPiFixed`, `gramPsiSums`, `psiRows`, `tri`, `tuRow`, `tvRow`,
`tablePairsPackedFrom`, `tableFieldOk`, `entryL1Ok`, `uRow`
(`NavierStokes/Nonuniqueness/Ball/QGram/Kernel.lean`, `TableKernel.lean`) and SymLean's signed
packed rows. The coefficients of the rows are in `Forcing/Model.lean`, the proofs in
`Forcing/NodeSound.lean` and `Forcing/RowError.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- The part of type `τ` (`false` cosine, `true` sine) of component `i` of `∑_I P_iI ψ_I`, for
entry rows `P` of the types `isSin` (`isSin s` says that the stored entry `s` is a sine row):
`799` slots on the grid `2 ^ (-108)`. The product of the entry `(i, I)` with component `I` of the
field is kept when its type is `τ`, with the sign `-1` for two sines. -/
def forcingPart (isSin : Fin 6 → Bool) (q : Six) (psi : Fin 3 → ℤ) (i : Fin 3) (τ : Bool) : ℤ :=
  let term (I : Fin 3) : ℤ :=
    let s := compensationSlot i I
    if (isSin s != compIsSin I) = τ then
      zSigned (isSin s) (compIsSin I) (Int.mul (q.get s) (psi I))
    else 0
  Int.add (Int.add (term 0) (term 1)) (term 2)

/-- The row `w_{iτ} = u_{iτ} - c p_{iτ}` of a field against a table, rounded from `2 ^ (-108)`
to `2 ^ (-56)` (`799` slots): `u_{iτ}` is `forcingPart isSin q psi i τ`, `p` the table rows and
`c = ⌊√(2π) 2 ^ 60⌋`. -/
def forcingRow (isSin : Fin 6 → Bool) (q : Six) (psi : Fin 3 → ℤ) (t : TableRows) (i : Fin 3)
    (τ : Bool) : ℤ :=
  zRound 128 799 52
    (Int.sub (forcingPart isSin q psi i τ) (Int.mul sqrtTwoPiFixed (zUp 128 99 (t.get i τ))))

/-- The six rows `w` of a field, in the order `(0, cos), (0, sin), (1, cos), …`. -/
def forcingRows (isSin : Fin 6 → Bool) (q : Six) (psi : Fin 3 → ℤ) (t : TableRows) : Six :=
  ⟨forcingRow isSin q psi t 0 false, forcingRow isSin q psi t 0 true,
    forcingRow isSin q psi t 1 false, forcingRow isSin q psi t 1 true,
    forcingRow isSin q psi t 2 false, forcingRow isSin q psi t 2 true⟩

/-- The output of the kernel at a node for entry rows of the types `isSin`: the pairings
`(rational part, part multiplying π / 2)` of all pairs `a ≤ b` of the fields of `D` against the
tables `tab a`, two slots of width `128` per pair, plus `2 ^ 127`; one slot above them `1` if
every guard passes. The guards are level 8's: the entry rows fit `56` bits, the group
combinations `58`, the rows of every field (`tableFieldOk`), and the sums of absolute values of
the entry rows (`entryL1Ok`, cap `gc`), of the frame components (cap `ac`) and of the rows `w`
(`zAbsSum` of `tuRow`, cap `wc`). With zero tables the pairings are those of the fields `Q ψ_a`
themselves. -/
def forcingNodeOut (isSin : Fin 6 → Bool) (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ)
    (tab : ℕ → TableRows) (ac gc wc : ℕ) : ℕ :=
  let sums := gramPsiSums D row0 row1
  let fields := (List.range D.nFields).map fun a ↦
    let psi := psiRows D.F a sums.1
    let t := tab a
    (psi, t, forcingRows isSin q (tri psi) t)
  let rows := fields.map fun f ↦ (tuRow f.2.2, tvRow f.2.2 μ)
  let P := tablePairsPackedFrom rows (0, 0)
  let ok := zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 && sums.2 &&
    fields.all (fun f ↦ tableFieldOk f.1 f.2.1 f.2.2 μ) &&
    entryL1Ok q gc &&
    fields.all (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    rows.all (fun r ↦ Nat.ble (zAbsSum 128 4794 r.1) wc)
  Nat.add P.1 (Nat.shiftLeft (if ok then 1 else 0) (Nat.mul 128 P.2))

/-! ### Level 8 is the case of its own types -/

/-- Level 8's `qPart` is `forcingPart` for the types `entryIsSin` of the March `Q`. -/
theorem forcingPart_entryIsSin : forcingPart entryIsSin = qPart := rfl

/-- Level 8's `wRow` is `forcingRow` for the types `entryIsSin`. -/
theorem forcingRow_entryIsSin : forcingRow entryIsSin = wRow := rfl

/-- Level 8's `wRows` is `forcingRows` for the types `entryIsSin`. -/
theorem forcingRows_entryIsSin : forcingRows entryIsSin = wRows := rfl

/-- Level 8's `tableNodeOut` is `forcingNodeOut` for the types `entryIsSin`. -/
theorem forcingNodeOut_entryIsSin : forcingNodeOut entryIsSin = tableNodeOut := rfl

end NavierStokes.Nonuniqueness.Exact.Forcing
