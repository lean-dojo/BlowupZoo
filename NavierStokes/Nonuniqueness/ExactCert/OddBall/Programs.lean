/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.NodePrograms
public import NavierStokes.Nonuniqueness.Exact.OddBall.TableRowPrograms
public import NavierStokes.Nonuniqueness.Exact.Forcing.OddQPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.Records

/-!
# The programs of a node of the ball family of the odd residual columns

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the integrals over the
ball of radius `32` of the pairings of the 25 raw residual columns `E_j = Q ψ̄_j + T_j` with each
other and with the fields `Q ψ̄_i`. A rule sums the outputs of a node kernel over the nodes of
the radius. Which checks does the kernel run at one node `r = 32 u / v`, and in which pieces,
so that one check fits a few gigabytes of memory?

## The idea

The table rows of the columns come from the row program of the stored odd fields, which is the
costly part and whose memory grows with the number of fields in a record. So a node is checked
in six pieces. Five of them, one for the columns `5 g, …, 5 g + 4`, run the row program on a
record of five fields, run its own check, test the sums of the fifteen table rows, and compare
the rows, packed side by side, with a stored literal (`groupCheck`). The sixth reads the table
rows of all 25 columns from the five literals and runs the node kernel five times
(`outputCheck`): the block `g` has the 25 columns and the five fields `Q ψ̄_i`, `i = 5 g, …,
5 g + 4`, without tables, so its output has the pairs of 30 fields, and the five outputs side
by side are compared with a sixth literal.

The words of the node (the cosines and sines of the multiples of `β = arctan (16 u / (11 v))`)
are an argument `lit` of every program here: a node module stores them once.

The tables are those of the columns at the stored eigenvalue with the stored eigenfunction
`v_raw` in the place of the normalized one: the multiplier `μ_j` is the integer
`multiplierNumerator j` over `2^61`.

Near the origin the table part of a column is not small: its frame components grow like `1 / r`
(the residual tables do not vanish at `β = 0`), up to `45` at the first node of a rule with 64
panels, while the kernel keeps the rows of a field below `1/2`. So every program has a scale
`s`: the kernel runs on the fields divided by `2^s`, that is, on the entry rows of `Q` divided
by `2^s` and on tables with the weight shifted by `s` bits, and its pairings are `4^(-s)`
times those of the fields. With `s = 0` the programs are the plain ones.

The node theorem asks entry rows that are exactly symmetric or antisymmetric, and the kernel
does not test it. Rounding half up keeps a symmetric row symmetric but not an antisymmetric
one. So a row `x` is divided by `2^s` as the difference of `x` and `-x`, each rounded by
`s + 1` bits: slot by slot `⌊(c + 2^s) / 2^(s+1)⌋ - ⌊(-c + 2^s) / 2^(s+1)⌋`, an odd function of
`c` within one unit of `c / 2^s`. It keeps both symmetries. The rounding needs the slots of the
unscaled rows to be small, which the output check tests (`entryRowsOk`).

This module has the definitions that a certificate module evaluates, and nothing else.

## Main results

Definitions only (one example, the November data; all nodes `u / v` and all words `lit`).

* `multiplierNumerator j`: `2^61 μ_j`.
* `groupKernel lit g`, `velocityKernel lit`: the records of the row program for five columns
  and for the eigenfunction.
* `groupRow`, `groupTables`, `groupCheck`: the table rows of five columns divided by `2^s`,
  their packing and the check of a group.
* `scaledEntryRow`, `scaledEntryRows`: the entry rows of `Q` at a node divided by `2^s`, by a
  rounding that is odd in every slot; `entryRowsOk`: the slots of the unscaled rows fit 56 bits.
* `storedTable`, `nodeFields`, `blockOut`, `nodeOutputs`, `outputCheck`: the node kernel on the
  stored rows and its check.

## Relations

`OddBall.wideNodeOut` (`Exact/OddBall/NodePrograms.lean`), `OddBall.columnTable`,
`columnSumsOk`, `tableWeight` (`Exact/OddBall/TableRowPrograms.lean`);
`OddPrograms.inverseRowKernel`, `eigenRowKernel` (`ExactCert/OddPrograms/Records.lean`) with
`RowKernel.rowCheck` and `RowKernel.weightedVelocityCheck`; the sector data `oddPsiData`, the
entry rows `nodeEntryRows`, the types `entryKind` and the node rows `oddRadialValueAt` of the
family of the Gram matrix of the fields `q_j` (`Exact/Forcing/OddQPrograms.lean`), of which a
block without tables is the kernel `oddQNodeOut` with 30 fields in the place of 25.

## What stays open

Nothing here: a definition proves nothing. `multiplier_eq_multiplierNumerator_div`
(`ColumnEnclosures.lean`) proves that `multiplierNumerator j / 2^61` is the stored multiplier.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.November (entryKind oddPsiData nodeEntryRows)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- `2^61 μ_j` for the stored multiplier `μ_j` of the odd inverse field `j < 25`, an integer:
the binary64 numbers of the authors' files have at most 61 binary places. -/
def multiplierNumerator (j : ℕ) : ℤ :=
  List.getD [-41998267665723817984, 47153122578717065216, 8579098327823690752,
    -13146711017062342656, -9535517804086786048, 6983753950709042176, -5480547897222111232,
    3773882086205378560, -4038536421671703552, 3861840250024801792, -2048735553236243712,
    1924014218785208064, 1904366682009917184, -1493060207625802496, -1569168422677527040,
    -4868992095590417, 1759898897582684928, -467027648317353536, -910156421875435904,
    1053851200500439680, -222962727945795104, -1116658082435119616, -236331306860381248,
    -782089815395987584, -30470257858003656] j 0

/-- The record of the row program for the odd inverse fields `5 g, …, 5 g + 4` at a node with
the words `lit`, at the stored eigenvalue: the mesh `351` and the node index `1`, so that the
word of the frequency `k < 1404` is read at the place `k`. -/
def groupKernel (lit g : ℕ) : RowKernel :=
  inverseRowKernel 351 lit (-4077108353970909) 55 (Nat.mul 5 g) 5

/-- The record of the row program for the stored eigenfunction at a node with the words
`lit`. -/
def velocityKernel (lit : ℕ) : RowKernel := eigenRowKernel 351 lit (-4077108353970909) 55

/-- The table of the column `5 g + t` at the node `r = 32 u / v` with the words `lit`, divided
by `2^s`: the weight of the node is shifted by `s` bits. -/
def groupTable (lit u v s g t : ℕ) : TableRows :=
  columnTable (groupKernel lit g) (velocityKernel lit)
    (multiplierNumerator (Nat.add (Nat.mul 5 g) t)) (Nat.shiftRight (tableWeight u v) s) 1 t

/-- The row of the component `k` of the table of the column `5 g + t`: the cosine row for
`k = 0`, the sine rows for `k = 1, 2`. -/
def groupRow (lit u v s g t k : ℕ) : ℤ :=
  cond (Nat.beq k 0) (groupTable lit u v s g t).r0c
    (cond (Nat.beq k 1) (groupTable lit u v s g t).r1s (groupTable lit u v s g t).r2s)

/-- **The fifteen table rows of the columns `5 g, …, 5 g + 4` side by side**: the row of the
component `k` of the column `5 g + t`, plus the bias of `799` slots of width `128`, in the slot
`3 t + k` of width `128 · 799`. -/
def groupTables (lit u v s g : ℕ) : ℕ :=
  natSum 15 fun m ↦ Nat.shiftLeft
    (Int.toNat (Int.add (groupRow lit u v s g (m / 3) (m % 3)) (zBias 128 799)))
    (Nat.mul (Nat.mul 128 799) m)

/-- **The check of the columns `5 g, …, 5 g + 4` at a node**, for the scale `s`: the check of
the row program for the five fields and for the weighted velocity of the eigenfunction, the
sums of the fifteen table rows (every kept half at most `2^60`, every dropped tail at most
`2^10`, in units of `2 ^ (-48)`), and the rows side by side are the number `tab`. -/
def groupCheck (lit u v s g tab : ℕ) : Bool :=
  (groupKernel lit g).rowCheck 1 && (velocityKernel lit).weightedVelocityCheck 1 0 &&
    CAS.Numerics.natAll 5 (fun t ↦ columnSumsOk (groupKernel lit g) (velocityKernel lit)
      (multiplierNumerator (Nat.add (Nat.mul 5 g) t)) (Nat.shiftRight (tableWeight u v) s) 1 t
      (2 ^ 60) (2 ^ 10)) &&
    Nat.beq (groupTables lit u v s g) tab

/-- The table of the column `t` of a group from the stored rows `tab` of the group. -/
def storedTable (tab t : ℕ) : TableRows :=
  ⟨Int.sub (Int.ofNat (slot (128 * 799) (Nat.mul 3 t) tab)) (zBias 128 799), 0, 0,
    Int.sub (Int.ofNat (slot (128 * 799) (Nat.add (Nat.mul 3 t) 1) tab)) (zBias 128 799), 0,
    Int.sub (Int.ofNat (slot (128 * 799) (Nat.add (Nat.mul 3 t) 2) tab)) (zBias 128 799)⟩

/-- **The fields of the block `g` of a node**: the 25 columns, the column `a` with the stored
table of its group `tabs (a / 5)`, then the five fields `Q ψ̄_i`, `i = 5 g, …, 5 g + 4`, with
the zero table. -/
def nodeFields (tabs : ℕ → ℕ) (g : ℕ) : List (ℕ × TableRows) :=
  List.append ((List.range 25).map fun a ↦ (a, storedTable (tabs (a / 5)) (a % 5)))
    ((List.range 5).map fun t ↦ (Nat.add (Nat.mul 5 g) t, zeroTable))

/-- **A signed row of `601` slots divided by `2^s`, by a rounding that is odd in every slot**:
the row rounded by `s + 1` bits minus the negated row rounded by `s + 1` bits. The slot `c`
becomes `⌊(c + 2^s) / 2^(s+1)⌋ - ⌊(-c + 2^s) / 2^(s+1)⌋`, within one unit of `c / 2^s`, and `-c`
becomes its negative: a symmetric row stays symmetric and an antisymmetric one antisymmetric. -/
def scaledEntryRow (s : ℕ) (x : ℤ) : ℤ :=
  Int.sub (zRound 128 601 (Nat.add s 1) x) (zRound 128 601 (Nat.add s 1) (Int.neg x))

/-- **The entry rows of the November `Q` at the node `r = 32 u / v`, divided by `2^s`**
(`scaledEntryRow`); the rows themselves for `s = 0`. -/
def scaledEntryRows (s u v : ℕ) : Six :=
  cond (Nat.beq s 0) (nodeEntryRows u v)
    ⟨scaledEntryRow s (nodeEntryRows u v).r0, scaledEntryRow s (nodeEntryRows u v).r1,
      scaledEntryRow s (nodeEntryRows u v).r2, scaledEntryRow s (nodeEntryRows u v).r3,
      scaledEntryRow s (nodeEntryRows u v).r4, scaledEntryRow s (nodeEntryRows u v).r5⟩

/-- The slots of the six unscaled entry rows of the node `r = 32 u / v` fit `56` bits: what the
rounding of `scaledEntryRow` needs. -/
def entryRowsOk (u v : ℕ) : Bool :=
  zGuard 128 601 56 (nodeEntryRows u v).r0 && zGuard 128 601 56 (nodeEntryRows u v).r1 &&
    zGuard 128 601 56 (nodeEntryRows u v).r2 && zGuard 128 601 56 (nodeEntryRows u v).r3 &&
    zGuard 128 601 56 (nodeEntryRows u v).r4 && zGuard 128 601 56 (nodeEntryRows u v).r5

/-- **The kernel of the block `g` at the node `r = 32 u / v`**, for the scale `s`: the node
kernel for the entry rows of the November `Q` divided by `2^s`, the sector data of the 25 odd
fields `ψ̄_a`, the node rows of the 1260 odd modes and the fields `nodeFields tabs g` (whose
tables are those of the same scale), with the caps of the odd family (`2^57`, `12 · 2^52`,
`2^58`). The output has the pairs of 30 fields divided by `2^s`: 930 slots and the flag. -/
def blockOut (u v s : ℕ) (tabs : ℕ → ℕ) (g : ℕ) : ℕ :=
  wideNodeOut entryKind oddPsiData (scaledEntryRows s u v) gramMomentZ
    (Nat.mod (oddRadialValueAt 0 u v) (Nat.pow 2 (80 * 1260)))
    (Nat.mod (oddRadialValueAt 1 u v) (Nat.pow 2 (80 * 1260)))
    (nodeFields tabs g) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)

/-- The outputs of the five blocks of a node side by side: the block `g` in the slot `g` of
width `128 · 931`. -/
def nodeOutputs (u v s : ℕ) (tabs : ℕ → ℕ) : ℕ :=
  natSum 5 fun g ↦ Nat.shiftLeft (blockOut u v s tabs g) (Nat.mul (Nat.mul 128 931) g)

/-- **The check of the outputs of a node**: the five outputs side by side are the number
`out`, the slots of the unscaled entry rows fit `56` bits, and the flag of each output, its
slot `930`, is `1`. -/
def outputCheck (u v s : ℕ) (tabs : ℕ → ℕ) (out : ℕ) : Bool :=
  Nat.beq (nodeOutputs u v s tabs) out && entryRowsOk u v &&
    CAS.Numerics.natAll 5 fun g ↦ Nat.beq (slot 128 930 (slot (128 * 931) g out)) 1

end NavierStokes.Nonuniqueness.Exact.OddBall
