/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenWideRows
public import CAS.Numerics.Tactic
public meta import FloatLib.Util.Declaration

/-!
# The programs of a block of cross pairs for any stored odd fields, and the block of `v_raw`

## Motivation

The bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) uses the `25` numbers
`μ_j - ⟨Q ψ̄_j, v̄⟩`. The pairing is `⟨Q ψ̄_j, v_raw⟩` over the norm of the stored eigenfunction
`v_raw`. Which program computes the pairings of the `25` fields `Q ψ̄_j` with a stored odd field
that is not one of the `25` inverse fields?

## The idea

The kernel of the cross family runs on `30` fields: the `25` fields `ψ̄_a` with zero tables and
five fields without modes that carry tables. The program of `OddFields/BallCrossPrograms.lean`
fixes the tables to the rows of five inverse fields. Here the tables are parameters: the block
has `n ≤ 5` stored odd fields, given by their data rows, the width of the slots, the rounding
and the shift of the conversion. A field `25 + t` with `t ≥ n` has the zero table. The sector
data of `30` fields and the conversion columns are those of the cross family. The block of the
eigenfunction is the case `n = 1` with the rows of `v_raw` in slots of `202` bits, rounded by
`2 ^ 75`, at the scale `2^-6`.

## Main results

Definitions only.

* `crossBlockTab`, `crossBlockNodeOut`, `crossBlockOut`, `crossBlockAbsOk`,
  `crossBlockNodeCheck`, `crossBlockPanelSum` (all blocks of at most five stored odd fields).
* `eigenCrossNodeOut`, `eigenCrossOut`, `eigenCrossAbsOk`, `eigenCrossNodeCheck`,
  `eigenCrossPanelSum` (one example: the block of the eigenfunction).
* The command `eigen_cross_node p i`.

## Relations

`oddCrossTab`, `oddCrossNodeOut`, `oddCrossOut`, `oddCrossAbsOk`
(`OddFields/BallCrossPrograms.lean`) are the case `n = 5` with the rows `rad (5 g + t)`,
`sw (5 g + t)` in slots of `186` bits; that module is not changed, and the links are theorems
of `OddFields/BallCrossNode.lean`. The table rows are `ballTableRows`, `ballTableAbsOk`
(`OddFields/BallRowPrograms.lean`); the rows of the eigenfunction are `OddFields.eigenRad`,
`OddFields.eigenSw` (`ExactCert/OddFields/EigenWideRows.lean`). The meaning of the output is
`crossBlock_node_cs` (`OddFields/BallBlockNode.lean`); the node modules are
`ExactCert/OddCentres/`, written by `Computation/Exact/generate-odd-cross.py`.

## What stays open

Nothing here: a definition proves nothing. No node of the block of the eigenfunction has been
computed: the scale `2^-6`, the cap `2 ^ 55` of the table sums and the behaviour of the kernel
on a field with no modes and a zero table are not tested.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddFields

/-! ### A block of at most five stored odd fields -/

/-- **The table of the field `a` of a block of `n` stored odd fields at the node
`r = 32 u / v`**: zero for the `25` fields `ψ̄_a`; for `a ≥ 25` the rows of `-2^-σ` times the
stored field `t = (a - 25) % 5` if `t < n`, and zero else. The field `t` has the data rows
`radOf t`, `swOf t` in slots of `w` bits; its first stage is rounded by `2 ^ r`, and `sh` is
the shift of the conversion (`sh + 47` is the grid of the rounded stage plus `60 + σ`). -/
def crossBlockTab (n w r sh : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (u v a : ℕ) : TableRows :=
  if a < 25 then zeroTable
  else if (a - 25) % 5 < n then
    ballTableRows w r sh u v 300 crossConvCol (radOf ((a - 25) % 5)) (swOf ((a - 25) % 5))
  else zeroTable

/-- **The kernel of the cross pairs of a block at a point `u / v`**, with the node rows `row0`,
`row1` of the odd modes: the kernel of the forcing rows for the entry rows of the November `Q`,
the sector data of `30` fields and the tables `crossBlockTab`. The caps are those of the odd
family: `2 ^ 57`, `12 · 2 ^ 52` and `2 ^ 58`. -/
def crossBlockNodeOut (n w r sh : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (row0 row1 u v : ℕ) : ℕ :=
  forcingNodeOut entryKind crossPsiData (nodeEntryRows u v) gramMomentZ row0 row1
    (crossBlockTab n w r sh radOf swOf u v) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)

/-- **The kernel of the cross pairs of a block at a node**: `crossBlockNodeOut` at node `i` of
panel `p` of the rule with `40` panels, with level 8's node rows of the `1260` odd modes. -/
def crossBlockOut (n w r sh : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (p i : ℕ) : ℕ :=
  crossBlockNodeOut n w r sh radOf swOf
    (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (gramNodeU p i) (gramNodeV 40 i)

/-- The sums `∑_l (|c_l| + 1)` of the coefficients of the three frame components of the `n`
stored fields of a block at node `i` of panel `p` are at most `cap` on the grid `2 ^ (-47)`. -/
def crossBlockAbsOk (n w r sh cap : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (p i : ℕ) : Bool :=
  CAS.Numerics.natAll n fun t ↦
    ballTableAbsOk w r sh (gramNodeU p i) (gramNodeV 40 i) 300 crossConvCol (radOf t) (swOf t)
      cap

/-- **The two tests of a node of a block as one Boolean**: the kernel at the node rows `row0`,
`row1` and the node `i` of panel `p` gives the number `lit`, and the test of the table sums
passes. -/
def crossBlockNodeCheck (n w r sh cap : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (row0 row1 p i lit : ℕ) :
    Bool :=
  Nat.beq (crossBlockNodeOut n w r sh radOf swOf row0 row1 (gramNodeU p i) (gramNodeV 40 i))
      lit &&
    crossBlockAbsOk n w r sh cap radOf swOf p i

/-- The pair rows of the `32` nodes of panel `p` of a block with the node weights: slot
`k < 930` of width `256` holds `∑ᵢ gramNodeWeight p i · (slot k of crossBlockOut … p i)`. -/
def crossBlockPanelSum (n w r sh : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (p : ℕ) : ℤ :=
  sectorQPanelSum 930 (crossBlockOut n w r sh radOf swOf) p

/-! ### The block of the eigenfunction -/

/-- **The kernel of the pairs of the `25` fields `Q ψ̄_a` with the stored eigenfunction at a
point `u / v`**: the block of one stored field, the eigenfunction `v_raw` with its data rows in
slots of `202` bits, the rounding `2 ^ 75` and the shift `71`, so that the table of the field
`25` holds the rows of `-2^-6 v_raw`. The fields `26` to `29` have no modes and zero tables. -/
def eigenCrossNodeOut (row0 row1 u v : ℕ) : ℕ :=
  crossBlockNodeOut 1 202 75 71 (fun _ ↦ OddFields.eigenRad) (fun _ ↦ OddFields.eigenSw)
    row0 row1 u v

/-- **The kernel of the block of the eigenfunction at a node**: `eigenCrossNodeOut` at node `i`
of panel `p` of the rule with `40` panels. It is `crossBlockOut` of the block by definition. -/
def eigenCrossOut (p i : ℕ) : ℕ :=
  eigenCrossNodeOut (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (gramNodeU p i) (gramNodeV 40 i)

/-- The sums `∑_l (|c_l| + 1)` of the coefficients of the three frame components of the table
of the eigenfunction at node `i` of panel `p` are at most `2 ^ 55` on the grid `2 ^ (-47)`,
that is `256`. -/
def eigenCrossAbsOk (p i : ℕ) : Bool :=
  crossBlockAbsOk 1 202 75 71 (2 ^ 55) (fun _ ↦ OddFields.eigenRad) (fun _ ↦ OddFields.eigenSw)
    p i

/-- **The two tests of a node of the block of the eigenfunction as one Boolean.** A node
certificate proves that it is `true` with `row0`, `row1` read from level 8's literal of the
node rows. -/
def eigenCrossNodeCheck (row0 row1 p i lit : ℕ) : Bool :=
  Nat.beq (eigenCrossNodeOut row0 row1 (gramNodeU p i) (gramNodeV 40 i)) lit &&
    eigenCrossAbsOk p i

/-- The pair rows of the `32` nodes of panel `p` of the block of the eigenfunction with the
node weights. -/
def eigenCrossPanelSum (p : ℕ) : ℤ := sectorQPanelSum 930 eigenCrossOut p

/-! ### The command of a node -/

public meta section

open Lean in
/-- `eigen_cross_node p i` adds, for node `i` of panel `p` of the rule with `40` panels, the
output `eigenCrossLitP{p}N{i}` of the kernel of the block of the eigenfunction as a literal
computed during elaboration (the program `eigenCrossNodeOut` on the node rows read from level
8's literal `oddGramNodesP{p}`), its kernel check `eigenCrossP{p}N{i}` against
`eigenCrossOut p i` together with the test `eigenCrossAbsOk p i` of the table sums, and the
kernel check `eigenCrossFlagP{p}N{i}` that its flag, slot `930`, is `1`. It is the command
`odd_cross_node` of `OddFields/BallCrossPrograms.lean` without the block index. -/
macro "eigen_cross_node " p:num i:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let lit := name s!"eigenCrossLitP{pv}N{iv}"
  let thm := name s!"eigenCrossP{pv}N{iv}"
  let flag := name s!"eigenCrossFlagP{pv}N{iv}"
  let nodes := name s!"oddGramNodesP{pv}"
  let spec := name s!"oddGramNodesP{pv}_spec"
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc := FloatLib.Floats.ExecFloat.generatedDoc
    s!" The output of the kernel of the block of the eigenfunction at node `{iv}` of panel \
      `{pv}`. "
  let c₁ ← `($doc:docComment
    def $lit : ℕ :=
      computed_nat% (eigenCrossNodeOut (slot (80 * 1260) $j0 $nodes)
        (slot (80 * 1260) $j1 $nodes) (gramNodeU $p $i) (gramNodeV 40 $i)))
  let c₂ ← `(
    /-- For the panel `p` and the node `i` of `eigen_cross_node`, the stored output is
    `eigenCrossOut p i`, and the sums of the coefficients of the table rows of the
    eigenfunction at the node are at most `2 ^ 55` (`eigenCrossAbsOk`). -/
    theorem $thm : eigenCrossOut $p $i = $lit ∧ eigenCrossAbsOk $p $i = true := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      have key : eigenCrossNodeCheck (slot (80 * 1260) $j0 $nodes)
          (slot (80 * 1260) $j1 $nodes) $p $i $lit = true := by
        cega [fast]
      unfold eigenCrossNodeCheck at key
      simp only [Bool.and_eq_true] at key
      unfold eigenCrossOut
      rw [← h0, ← h1]
      exact ⟨Nat.eq_of_beq_eq_true key.1, key.2⟩)
  let c₃ ← `(
    /-- The kernel of the block of the eigenfunction has `1` in its flag slot `930` at the
    panel and node of `eigen_cross_node`: every guard of the node passes. -/
    theorem $flag : slot 128 (30 * (30 + 1)) (eigenCrossOut $p $i) = 1 := by
      rw [($thm).1]
      have key : Nat.beq (slot 128 (30 * (30 + 1)) $lit) 1 = true := by
        cega [fast]
      exact Nat.eq_of_beq_eq_true key)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Exact.November
