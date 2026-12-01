/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowPrograms
public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.PsiData
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.ConvCols
public import CAS.Numerics.Tactic
public meta import FloatLib.Util.Declaration

/-!
# The programs of the cross matrix of the fields `Q ψ̄_i` and the stored odd inverse fields

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) is tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = Q ψ̄_i / λ̄_i` of
the `25` retained odd eigenfunctions and the `25` stored odd inverse fields `Φ_j`. Which
program does the kernel run at a node of the radial rule to get the pairings
`⟨Q ψ̄_i, Φ_j⟩`, and which sums over the nodes give the matrix?

## The idea

The kernel of the forcing rows pairs the fields of one list. A field of the list has modes, a
table, or both, and the kernel subtracts the table from the rows of `Q ψ`. Level 8's sector
data hold at most `30` fields of the odd sector, so the `25` stored fields come in five blocks.
The list of the block `g` has `30` fields: the `25` eigenfunctions with zero tables, then `5`
fields with no modes whose tables are the rows of `-2^-6 Φ_j` at the node, `j = 5g, …, 5g + 4`.
The rows of the field `25 + t` are then those of `2^-6 Φ_{5g+t}` up to the factor `√(2π)`, and
the pair `(i, 25 + t)` of the output holds `2π 2^-6 ∫₀^π ⟨Q ψ̄_i, Φ_{5g+t}⟩ sin θ dθ` at the
radius of the node, rounded, as two integers. The other pairs of the output are not used,
except the diagonal ones, which bound the error.

A separate test bounds the sums of the coefficients of the table rows of the five stored
fields. One sector literal serves the five blocks.

This module has the definitions that a certificate module evaluates and the command that
states one node, and no proof about the programs, so that a change in a proof does not make
the kernel repeat a node.

## Main results

Definitions only (one example, the November data; scope of the kernel: see
`Forcing/Programs.lean`, of the table rows: see `OddFields/BallRowPrograms.lean`).

* `oddCrossTab g u v a`: the table of the field `a` of the block `g` at the node
  `r = 32 u / v`.
* `oddCrossNodeOut g row0 row1 u v`, `oddCrossOut g p i`: the output of the kernel.
* `oddCrossAbsOk g p i`: the test of the coefficient sums of the five tables at the node.
* `oddCrossNodeCheck g row0 row1 p i lit`: the two tests of a node as one Boolean.
* `oddCrossPanelSum g p`: the weighted sum of the pair rows over the nodes of panel `p`.
* `odd_cross_node g p i`: the command of a node certificate.

## Relations

The kernel is `Forcing.forcingNodeOut` (`Forcing/Programs.lean`); the entry rows
`nodeEntryRows`, the types `entryKind`, the panel sum `sectorQPanelSum` are those of
`oddQOut` (`Forcing/OddQPrograms.lean`, `SectorQPrograms.lean`), which is this program with
`25` fields and zero tables. The sector data `crossPsiData` and the conversion columns
`crossConvCol` are the generated literals of `ExactCert/OddCross/`; the table rows are
`ballTableRows`, `ballTableAbsOk` (`OddFields/BallRowPrograms.lean`) of the data rows `rad`,
`sw` (`ExactCert/OddFields/WideRows.lean`). The twin with a stored table for the even inverse
fields is `inverseBallOut` with `inverse_ball_node` (`InverseResidual/BallPrograms.lean`). The
meaning of the output is `oddCross_node_cs` (`OddFields/BallCrossNode.lean`); the modules of
the nodes are `ExactCert/OddCross/`, written by `Computation/Exact/generate-odd-cross.py`.

## What stays open

Nothing here: a definition proves nothing. The scale `2^-6`, the cap `2 ^ 58` of the rows and
the cap `2 ^ 55` of the table sums are defaults that no node has tested.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddFields

/-- **The table of the field `a` of the block `g` at the node `r = 32 u / v`**: zero for the
`25` fields `ψ̄_a`, and for `a ≥ 25` the rows of `-2^-6` times the stored odd inverse field
`5 g + (a - 25) % 5`. The list has the fields `a < 30`; the remainder keeps the index of the
stored field below `25` for every `a`, so that every table of the function is one of a stored
field. -/
def oddCrossTab (g u v a : ℕ) : TableRows :=
  if a < 25 then zeroTable
  else ballTableRows 186 59 71 u v 300 crossConvCol (rad (5 * g + (a - 25) % 5))
    (sw (5 * g + (a - 25) % 5))

/-- **The kernel of the cross pairs of the block `g` at a point `u / v`**, with the node rows
`row0`, `row1` of the odd modes: the kernel of the forcing rows for the entry rows of the
November `Q`, the sector data of `30` fields and the tables `oddCrossTab g u v`. The pairings
of all pairs `a ≤ b` are in `930` slots of width `128`, the flag in slot `930`. The caps are
those of the odd family: `2 ^ 57` for the frame components of a field, `12 · 2 ^ 52` for an
entry row and `2 ^ 58` for the rows of a field. -/
def oddCrossNodeOut (g row0 row1 u v : ℕ) : ℕ :=
  forcingNodeOut entryKind crossPsiData (nodeEntryRows u v) gramMomentZ row0 row1
    (oddCrossTab g u v) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)

/-- **The kernel of the cross pairs of the block `g` at a node**: `oddCrossNodeOut` at node `i`
of panel `p` of the rule with `40` panels, with level 8's node rows of the `1260` odd modes. -/
def oddCrossOut (g p i : ℕ) : ℕ :=
  oddCrossNodeOut g (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (gramNodeU p i) (gramNodeV 40 i)

/-- The sums `∑_l (|c_l| + 1)` of the coefficients of the three frame components of the five
stored fields of the block `g` at node `i` of panel `p` are at most `2 ^ 55` on the grid
`2 ^ (-47)`, that is `256`. -/
def oddCrossAbsOk (g p i : ℕ) : Bool :=
  CAS.Numerics.natAll 5 fun t ↦
    ballTableAbsOk 186 59 71 (gramNodeU p i) (gramNodeV 40 i) 300 crossConvCol
      (rad (5 * g + t)) (sw (5 * g + t)) (2 ^ 55)

/-- **The two tests of a node as one Boolean**: the kernel at the node rows `row0`, `row1` and
the node `i` of panel `p` gives the number `lit`, and the test `oddCrossAbsOk g p i` of the
table sums passes. A node certificate proves that it is `true` with `row0`, `row1` read from
level 8's literal of the node rows. -/
def oddCrossNodeCheck (g row0 row1 p i lit : ℕ) : Bool :=
  Nat.beq (oddCrossNodeOut g row0 row1 (gramNodeU p i) (gramNodeV 40 i)) lit &&
    oddCrossAbsOk g p i

/-- The pair rows of the `32` nodes of panel `p` of the block `g` with the node weights: slot
`k < 930` of width `256` holds `∑ᵢ gramNodeWeight p i · (slot k of oddCrossOut g p i)`. -/
def oddCrossPanelSum (g p : ℕ) : ℤ := sectorQPanelSum 930 (oddCrossOut g) p

/-! ### The command of a node -/

public meta section

open Lean in
/-- `odd_cross_node g p i` adds, for the block `g` and node `i` of panel `p` of the rule with
`40` panels, the output `oddCrossLitB{g}P{p}N{i}` of the kernel of the cross pairs as a literal
computed during elaboration (the program `oddCrossNodeOut` on the node rows read from level 8's
literal `oddGramNodesP{p}`), its kernel check `oddCrossB{g}P{p}N{i}` against `oddCrossOut g p i`
together with the test `oddCrossAbsOk g p i` of the table sums, and the kernel check
`oddCrossFlagB{g}P{p}N{i}` that its flag, slot `930`, is `1`. The two kernel checks are stated
for Booleans (`oddCrossNodeCheck`, `Nat.beq`). The node modules of
`Computation/Exact/generate-odd-cross.py` consist of this command. -/
macro "odd_cross_node " g:num p:num i:num : command => do
  let gv := g.getNat
  let pv := p.getNat
  let iv := i.getNat
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let lit := name s!"oddCrossLitB{gv}P{pv}N{iv}"
  let thm := name s!"oddCrossB{gv}P{pv}N{iv}"
  let flag := name s!"oddCrossFlagB{gv}P{pv}N{iv}"
  let nodes := name s!"oddGramNodesP{pv}"
  let spec := name s!"oddGramNodesP{pv}_spec"
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc := FloatLib.Floats.ExecFloat.generatedDoc
    s!" The output of the kernel of the cross pairs of the block `{gv}` at node `{iv}` of \
      panel `{pv}`. "
  let c₁ ← `($doc:docComment
    def $lit : ℕ :=
      computed_nat% (oddCrossNodeOut $g (slot (80 * 1260) $j0 $nodes)
        (slot (80 * 1260) $j1 $nodes) (gramNodeU $p $i) (gramNodeV 40 $i)))
  let c₂ ← `(
    /-- For the block `g`, the panel `p` and the node `i` of `odd_cross_node`, the stored output
    is `oddCrossOut g p i`, and the sums of the coefficients of the table rows of the five
    stored fields at the node are at most `2 ^ 55` (`oddCrossAbsOk`). -/
    theorem $thm : oddCrossOut $g $p $i = $lit ∧ oddCrossAbsOk $g $p $i = true := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      have key : oddCrossNodeCheck $g (slot (80 * 1260) $j0 $nodes)
          (slot (80 * 1260) $j1 $nodes) $p $i $lit = true := by
        cega [fast]
      unfold oddCrossNodeCheck at key
      simp only [Bool.and_eq_true] at key
      unfold oddCrossOut
      rw [← h0, ← h1]
      exact ⟨Nat.eq_of_beq_eq_true key.1, key.2⟩)
  let c₃ ← `(
    /-- The kernel of the cross pairs has `1` in its flag slot `930` at the block, panel and
    node of `odd_cross_node`: every guard of the node passes. -/
    theorem $flag : slot 128 (30 * (30 + 1)) (oddCrossOut $g $p $i) = 1 := by
      rw [($thm).1]
      have key : Nat.beq (slot 128 (30 * (30 + 1)) $lit) 1 = true := by
        cega [fast]
      exact Nat.eq_of_beq_eq_true key)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Exact.November
