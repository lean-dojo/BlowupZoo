/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.QMatrixCheck
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs

/-!
# The programs of the entry rows of a compensation matrix at a node

## Motivation

The fields `Q ψ` of Section 4.5.1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) are products
of the six entries of `Q` with the components of `ψ`. At a radius `ρ` each entry of `Q` is a
trigonometric sum in the polar angle. Which program gives the kernel the coefficients of that
sum, for any assignment of trigonometric families to the six entries?

## The idea

An entry is `∑ₘ ∑ₙ qₘₙ fₘ(t) gₙ(θ)` with `t = π ρ / 64`. At a node `ρ / 32 = u / v` the radial
functions `fₘ(t)` are `300` numbers, which level 8 computes for the two families `cos((2m+1) t)`
and `sin((2m+2) t)` from the powers of one rotation. The coefficient of `gₙ(θ)` is then the sum
`∑ₘ qₘₙ fₘ(t)`, and level 8 gets all `150` of them by one product of whole numbers: the radial
values packed in a row times the table packed in a matrix. The angular functions are sines or
cosines of the frequencies `2n + o` with `o = 0, 1, 2`, so the `150` coefficients are placed at
the slots `300 ± (2n + o)` of a two-sided row of `601` slots, with a minus sign on the negative
side for sines.

Level 8 writes the families of its March matrix into this program. Here they are arguments, and
nothing else changes. The table enters as a matrix literal, and the module has the finite test
that ties a literal to the exact coefficient rows of a table of binary64 words: every radial row
of the literal is the row of numerators rounded from the grid `2⁻¹²⁸` to `2⁻⁶⁴`.

## Main results

Definitions only (scope: all families, tables and nodes).

* `marchRadial`: the radial families of level 8's March matrix.
* `Forcing.twoSidedZ`, `Forcing.entryRows`: the six doubled two-sided rows of the entries at a
  node, for radial families `cos((2m+1) t)` or `sin((2m+2) t)` and any angular families.
* `Forcing.narrowRow`, `Forcing.matrixRowCheck`: the test of one radial row of a matrix literal
  against a coefficient row of `150` signed slots of `222` bits.
* `Forcing.matrixOfLit`: the signed matrix of a literal.
* `Forcing.entryColumn`, `Forcing.entryMatrix`, `Forcing.entryMatrixNat`: the matrix of a list
  of coefficient rows, for compiled code that proposes a literal. No proof uses them.

## Relations

`rhoPacked`, `gFromMatrix`, `Six` are level 8's
(`NavierStokes/Nonuniqueness/Ball/QGram/Kernel.lean`), and `entryRows` with the families
`marchRadial`, `marchAngular` is level 8's `gramQRows`.
`rowCheck`, `litRow`, `qEdgeOk` are level 8's (`Ball/QGram/QMatrixCheck.lean`).
`TrigFamily.isSin`, `TrigFamily.offset` and `wideRows` are those of
`Exact/Ball/Pairing/Programs.lean`.
The proofs are in `Exact/Forcing/EntryRows.lean`. The modules of the matrix literals
(`ExactCert/Forcing/EntryMatrices/`) and the node certificates of the forcing rows import this
module, so a change in a proof does not make the kernel repeat a check.

## What stays open

Nothing here: a definition proves nothing. The radial families `cos(2m t)` and `sin((2m+1) t)`
are not served: level 8's `rhoPacked` packs only the odd cosines and the even sines.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact

/-- The radial families of the March matrix of level 8, by entry `11, 12, 13, 22, 23, 33`:
`cos((2m+1) t)` for `11, 12, 22` and `sin((2m+2) t)` for `13, 23, 33`. -/
def marchRadial : Fin 6 → TrigFamily :=
  ![.cosOdd, .cosOdd, .sinEven, .cosOdd, .sinEven, .sinEven]

namespace Forcing

/-! ### The rows of the entries at a node -/

/-- The doubled two-sided row (`601` slots of width `128`) of an entry whose angular functions
have the kind `isSin` (sines or cosines) and the frequencies `2n + f0`, from the coefficients
`G` of its angular modes at the even slots and the reversed ones `R`: `G` moved up by `300 + f0`
slots plus (cosines) or minus (sines) `R` moved up by `2 - f0` slots. This is level 8's
`qTwoSidedZ` with the kind and the offset as arguments. -/
def twoSidedZ (isSin : Bool) (f0 : ℕ) (G R : ℤ) : ℤ :=
  if isSin then Int.sub (zUp 128 (300 + f0) G) (zUp 128 (2 - f0) R)
  else Int.add (zUp 128 (300 + f0) G) (zUp 128 (2 - f0) R)

/-- **The entry rows at a node.** The doubled two-sided rows of the six entries at
`t = u π / (2 v)`, on the grid `2 ^ (-52)`, for the radial families `rad` (`cos((2m+1) t)`, or
`sin((2m+2) t)` when the family is a sine family) and the angular families `ang`; `Q s rev` is
the coefficient matrix of entry `s` on the grid `2 ^ (-64)`, coefficient `(m, n)` at slot
`302 n + 300 - m` of width `128`, with `n` reversed when `rev`. This is level 8's `gramQRows`
with the families as arguments. -/
def entryRows (rad ang : Fin 6 → TrigFamily) (Q : Fin 6 → Bool → ℤ) (u v : ℕ) : Six :=
  let ρ := rhoPacked (trigPi v 72 u)
  let ρc := Int.sub (Int.ofNat ρ.1) (zBias 128 300)
  let ρs := Int.sub (Int.ofNat ρ.2) (zBias 128 300)
  let row (s : Fin 6) : ℤ :=
    twoSidedZ (ang s).isSin (ang s).offset.toNat
      (gFromMatrix (bif (rad s).isSin then ρs else ρc) (Q s false))
      (gFromMatrix (bif (rad s).isSin then ρs else ρc) (Q s true))
  ⟨row 0, row 1, row 2, row 3, row 4, row 5⟩

/-! ### The test of a matrix literal -/

/-- The `150` signed slots of `222` bits of a coefficient row (bias `2 ^ 221`) as signed slots
of `192` bits (bias `2 ^ 191`). The entries are kept when they are at most `2 ^ 128` in absolute
value. Level 8's row test reads slots of at most `192` bits. -/
def narrowRow (x : ℕ) : ℕ :=
  packSlots 192 150 fun k ↦
    Nat.sub (slot 222 k x) (Nat.sub (Nat.pow 2 221) (Nat.pow 2 191))

/-- The test of one radial row of a matrix literal: `E` holds the `150` slots `302 n + i` of
the literal, and `x` is the coefficient row of the same radial mode, `150` signed slots of `222`
bits on the grid `2 ^ (-128)`. Slot `n` of `E` is slot `n` of `x` (`149 - n` when `rev`) rounded
to the grid `2 ^ (-64)`, plus `2 ^ 127`. -/
def matrixRowCheck (rev : Bool) (x E : ℕ) : Bool :=
  rowCheck 192 rev (narrowRow x) E

/-- The signed coefficient matrix of a matrix literal: the literal minus the bias `2 ^ 127` in
each of its `45300` slots of width `128`. -/
def matrixOfLit (L : ℕ) : ℤ := Int.sub (Int.ofNat L) (zBias 128 45300)

/-! ### The matrix of a list of coefficient rows, for compiled code -/

/-- Column `n` of the rounded coefficients of a list of coefficient rows: coefficient `(m, n)`
at slot `300 - m` of width `128`, on the grid `2 ^ (-64)`. -/
def entryColumn (rows : List ℕ) (n : ℕ) : ℤ :=
  zSum 300 fun m ↦ zUp 128 (300 - m) (zShift 64 (signedSlot 222 n (rows.getD m 0)))

/-- The coefficient matrix of a list of coefficient rows: coefficient `(m, n)` at slot
`302 n + 300 - m` of width `128` (`n` reversed when `rev`). This is level 8's `qMatrix64` with
the rows as an argument. -/
def entryMatrix (rows : List ℕ) (rev : Bool) : ℤ :=
  zSum 150 fun n ↦ zUp 128 (302 * (if rev then 149 - n else n)) (entryColumn rows n)

/-- The matrix of a list of coefficient rows plus the bias, as a natural number. Compiled code
evaluates it once to propose a matrix literal; the literal is then tested by `qEdgeOk` and
`matrixRowCheck`, and nothing is proved about this definition. -/
def entryMatrixNat (rows : List ℕ) (rev : Bool) : ℕ :=
  Int.toNat (Int.add (entryMatrix rows rev) (zBias 128 45300))

end Forcing

end NavierStokes.Nonuniqueness.Exact
