/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableRowPrograms
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQPrograms
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Rows
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Wide
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import FloatLib.Util.Declaration

/-!
# The programs of the Gram matrix of the fields `Q ψ̄_j + P_j` on the ball

## Motivation

The bound (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is a trace
form of the Gram matrix of the residuals of the `18` even inverse fields of the November data.
`November.even_residual_le_of_tables` splits a residual into the operator part less a table field
`P_j` and the field `P_j + Q ψ̄_j` on the ball, and asks for the Gram matrix of the second fields on
the ball. Which program does the kernel run at a node of the radial rule to get the pairings of
these fields, and which sums over the nodes give the matrix?

## The idea

At the node `i` of panel `p` of the rule with `40` panels the kernel of the forcing rows runs on
the entry rows of the November `Q`, the sector data of the November eigenvectors and, as its
tables, the rows of the fields `-P_a` at the node. The kernel subtracts its table from the rows
of `Q ψ̄_a`, so its rows are those of `Q ψ̄_a + P_a`, and its output holds the pairings
`∫₀^π ⟨Q ψ̄_a + P_a, Q ψ̄_b + P_b⟩ sin θ dθ` of all pairs `a ≤ b` at the radius of the node, as
two integers per pair, and a flag that is `1` when every guard of the node passes. The rows of
`P_a` come from the stored table by the programs of `TableRowPrograms.lean`, and a separate test
bounds the sums of their coefficients. The sum over the `32` nodes of a panel of the pair
integers with the integer weights of the rule is the contribution of the panel to the matrix.

This module has the definitions that a certificate module evaluates and the command that states
one node, and no proof about the programs, so that a change in a proof does not make the kernel
repeat a node.

## Main results

Definitions only (one example, the November data and the stored table; scope of the kernel: see
`Forcing/Programs.lean`, of the table rows: see `TableRowPrograms.lean`).

* `inverseBallRows u v a`: the table rows of `-P_a` at the node `r = 32 u / v`.
* `inverseBallOut p i`: the output of the kernel at node `i` of panel `p`.
* `inverseBallAbsOk p i`: the test of the coefficient sums of the table rows at the node.
* `inverseBallPanelSum p`: the weighted sum of the pair rows over the nodes of panel `p`.
* `inverse_ball_node p i`: the command of a node certificate. It adds the output as a literal
  computed during elaboration, the kernel check that the literal is `inverseBallOut p i` and
  that `inverseBallAbsOk p i` holds, and the kernel check that the flag is `1`.

## Relations

The kernel is `Forcing.forcingNodeOut` (`Forcing/Programs.lean`), the entry rows
`nodeEntryRows`, the sector data `evenPsiData` and the types `entryKind` are those of
`evenQOut` (`Forcing/EvenQPrograms.lean`), which is this program with zero tables. The table is
`inverseTableWideRow` with the layout `inverseTableLayout`
(`ExactCert/InverseResidualTable/`), the table rows are `nodeTableRows`, `tableRowsOf`,
`tableCoefRows`, `nodeTableAbsOk` (`TableRowPrograms.lean`) and level 8's `TableRows.mapRows`.
The nodes, their weights, the moment row, the widening `pairsWide` and the node rows with their
literals `evenGramNodesP{p}` are level 8's (`NavierStokes/Nonuniqueness/Ball/QGram/`). Level
8's twin for its March data and its own table is `evenTabOut` with `even_table_node`
(`Ball/QGram/EvenTableNodes.lean`). The modules of the nodes are
`ExactCert/InverseResidualBall/`, written by `Computation/Exact/generate-residual-ball.py`.

## What stays open

Nothing here: a definition proves nothing. The cap `2 ^ 51` of the rows of a field is `32` times
smaller than that of `evenQOut`: with the cap of `evenQOut` the rounding of the pairings alone
would exceed the bound of (4.77). The cap `2 ^ 51` of the table sums is level 8's.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight)

/-- **The table rows of `-P_a` at a node.** The rows of the field of the stored table of the
inverse residuals at the node `r = 32 u / v`, with the opposite sign: the kernel subtracts its
table, and the field of the certificate is `Q ψ̄_a + P_a`. -/
def inverseBallRows (u v a : ℕ) : TableRows :=
  (nodeTableRows inverseTableLayout inverseTableWideRow u v a).mapRows Int.neg

/-- **The kernel of the fields `Q ψ̄_a + P_a` of the even sector at a node.** The output of the
kernel of the forcing rows at node `i` of panel `p` of the rule with `40` panels, for the entry
rows of the November `Q`, the `18` retained even eigenfunctions and the table rows of `-P_a`:
the pairings of all pairs `a ≤ b` in `342` slots of width `128`, and the flag in slot `342`.
The caps on the sums of absolute values are `2 ^ 55` for the frame components of a field (grid
`2 ^ (-56)`), `12 · 2 ^ 52` for an entry row (grid `2 ^ (-52)`) and `2 ^ 51` for the rows of a
field `Q ψ̄_a + P_a` (grid `2 ^ (-56)`, value `1 / 32`: the rows are differences that nearly
cancel, and the rounding of the pairings is proportional to this cap). -/
def inverseBallOut (p i : ℕ) : ℕ :=
  forcingNodeOut entryKind evenPsiData (nodeEntryRows (gramNodeU p i) (gramNodeV 40 i))
    gramMomentZ (evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (inverseBallRows (gramNodeU p i) (gramNodeV 40 i)) (2 ^ 55) (12 * 2 ^ 52) (2 ^ 51)

/-- The sums `∑_l (|c_l| + 1)` of the coefficients of the three frame components of every
`P_a` at node `i` of panel `p` are at most `2 ^ 51` on the grid `2 ^ (-47)`, that is `16`. -/
def inverseBallAbsOk (p i : ℕ) : Bool :=
  nodeTableAbsOk inverseTableLayout inverseTableWideRow (gramNodeU p i) (gramNodeV 40 i)
    (2 ^ 51)

/-- The pair rows of the `32` nodes of panel `p` with the node weights: slot `k` of width `256`
holds `∑ᵢ gramNodeWeight p i · (slot k of inverseBallOut p i)`. -/
def inverseBallPanelSum (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide 342 (inverseBallOut p i)

/-! ### The command of a node -/

public meta section

open Lean in
/-- `inverse_ball_node p i` adds, for node `i` of panel `p` of the rule with `40` panels, the
output `inverseBallLitP{p}N{i}` of the kernel of the fields `Q ψ̄_a + P_a` of the even sector as
a literal computed during elaboration (with the node rows read from level 8's literal
`evenGramNodesP{p}`, and the three coefficient rows of the table and the weight formed once),
its kernel check `inverseBallP{p}N{i}` against `inverseBallOut p i` together with the test
`inverseBallAbsOk p i` of the table sums, and the kernel check `inverseBallFlagP{p}N{i}` that
its flag is `1`. The modules of `Computation/Exact/generate-residual-ball.py` consist of this
command. -/
macro "inverse_ball_node " p:num i:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let lit := name s!"inverseBallLitP{pv}N{iv}"
  let thm := name s!"inverseBallP{pv}N{iv}"
  let flag := name s!"inverseBallFlagP{pv}N{iv}"
  let nodes := name s!"evenGramNodesP{pv}"
  let spec := name s!"evenGramNodesP{pv}_spec"
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc := FloatLib.Floats.ExecFloat.generatedDoc
    s!" The output of the kernel of the fields `Q ψ̄_a + P_a` of the even sector at node `{iv}` \
      of panel `{pv}`. "
  let c₁ ← `($doc:docComment
    def $lit : ℕ :=
      computed_nat% (let u := gramNodeU $p $i
        let v := gramNodeV 40 $i
        let W := ballWeight u v
        let B0 := tableCoefRows inverseTableLayout (inverseTableWideRow 0) u v
        let B1 := tableCoefRows inverseTableLayout (inverseTableWideRow 1) u v
        let B2 := tableCoefRows inverseTableLayout (inverseTableWideRow 2) u v
        forcingNodeOut entryKind evenPsiData (nodeEntryRows u v) gramMomentZ
            (slot (80 * 1257) $j0 $nodes) (slot (80 * 1257) $j1 $nodes)
            (fun a ↦ (tableRowsOf inverseTableLayout W B0 B1 B2 a).mapRows Int.neg)
            (2 ^ 55) (12 * 2 ^ 52) (2 ^ 51)))
  let c₂ ← `(
    /-- For the panel `p` and node `i` of `inverse_ball_node`, the stored output is
    `inverseBallOut p i`, and the sums of the coefficients of the table rows at the node are at
    most `2 ^ 51` (`inverseBallAbsOk`). -/
    theorem $thm : inverseBallOut $p $i = $lit ∧ inverseBallAbsOk $p $i = true := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      unfold inverseBallOut
      rw [← h0, ← h1]
      cega)
  let c₃ ← `(
    /-- The kernel of the fields `Q ψ̄_a + P_a` of the even sector has `1` in its flag slot
    `342` at the panel and node of `inverse_ball_node`: every guard of the node passes. -/
    theorem $flag : slot 128 (18 * (18 + 1)) (inverseBallOut $p $i) = 1 := by
      rw [($thm).1]
      cega)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Exact.November
