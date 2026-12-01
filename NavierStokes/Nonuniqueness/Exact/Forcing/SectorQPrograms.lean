/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQPrograms
public meta import FloatLib.Util.Declaration

/-!
# The programs of the Gram matrix of the fields `Q ψ̄_j`, for any sector

## Motivation

The Gram matrices of the fields `Q ψ̄_j` behind (4.77) to (4.84) and (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44) are needed for the `18` retained even
eigenfunctions and for the `25` retained odd ones. Which program does the kernel run at a point
of the radial rule, which sum does a panel add, and which command states a node, when the
sector is not fixed?

## The idea

A sector enters the node program through its data (the coefficient rows of its eigenvectors),
its two node rows of radial factors and two caps. Everything else is the same for all sectors:
the entry rows of the November `Q`, the moment row, zero tables and the cap of an entry row. So
the program takes the sector data, the caps and the node rows as arguments. The sum of a panel
takes the number of slots and the outputs. The command of a node takes the name of the sector
and builds the names of what it reads and adds from it.

This module has definitions only, so that a change in a proof does not make the kernel repeat
a node.

## Main results

Definitions only (scope: all sector data, caps and node rows; one example of `Q`, the November
data; scope of the kernel: see `Forcing/Programs.lean`).

* `sectorQNodeOut D ac wc row0 row1 u v`: the kernel of the forcing rows with zero tables at
  the point `u / v`, for the sector data `D`, the node rows `row0`, `row1` and the caps `ac`
  (frame components) and `wc` (rows of a field `Q ψ̄_a`).
* `sectorQPanelSum n out p`: the sum over the `32` nodes of panel `p` of the first `n` slots of
  the outputs `out p i`, widened to `256` bits, with the integer node weights.
* `sector_q_node sec N m p i`: the command of a node certificate, for a sector named `sec` with
  `N` modes and `m` fields. It adds the output as a literal computed during elaboration, the
  kernel check that the literal is `{sec}QOut p i`, and the kernel check that its flag is `1`.
  It reads the names `{sec}QNodeOut`, `{sec}QOut` and level 8's `{sec}GramNodesP{p}` with its
  theorem `{sec}GramNodesP{p}_spec`.

## Relations

The kernel is `Forcing.forcingNodeOut` (`Forcing/Programs.lean`), the entry rows are
`nodeEntryRows` (`ExactCert/Forcing/EntryMatrices.lean`), the kinds of the entries `entryKind`
(`Forcing/EvenQPrograms.lean`). The moment row `gramMomentZ`, the zero table, the nodes
`gramNodeU`, `gramNodeV`, their weights `gramNodeWeight` and the widening `pairsWide` are level
8's (`NavierStokes/Nonuniqueness/Ball/QGram/`). The odd sector is the instance
`oddQNodeOut`, `oddQPanelSum` of `Forcing/OddQPrograms.lean`. The even sector keeps its own
definitions and command: `evenQOut` is `sectorQNodeOut evenPsiData (2 ^ 55) (2 ^ 56)` at its
node rows and `evenQPanelSum` is `sectorQPanelSum 342 evenQOut` (`evenQOut_eq`,
`evenQPanelSum_eq`, `Forcing/SectorQCases.lean`), and `even_q_node p i` states what
`sector_q_node even 1257 18 p i` would state once a definition `evenQNodeOut` exists. Level
8's sums `evenTabPanelSum`, `oddTabPanelSum` (`Ball/QGram/`) are `sectorQPanelSum` of their
outputs (two examples of `Forcing/SectorQCases.lean`). The meaning of the output is
`RowSector.Valid.zeroTable_node_cs` (`Forcing/SectorQNode.lean`).

## What stays open

Nothing is proved here. This module imports `Forcing/EvenQPrograms.lean` for `entryKind`, which
is a fact about the November `Q` and not about the even sector; when that definition moves
below both, the even programs can become instances of this module. Their node modules would be
checked again by the kernel, so this waits for the next build of that family.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The kernel of the fields `Q ψ̄_a` of a sector at a point `u / v`**: the kernel of the
forcing rows for the entry rows of the November `Q`, the sector data `D`, the node rows `row0`,
`row1` of the modes of the sector, and zero tables. For `m` fields the pairings of all pairs
`a ≤ b` are in `m (m + 1)` slots of width `128`, and the flag is in the next slot. The caps on
the sums of absolute values are `ac` for the frame components of a field (grid `2 ^ (-56)`),
`12 · 2 ^ 52` for an entry row (grid `2 ^ (-52)`) and `wc` for the rows of a field `Q ψ̄_a`
(grid `2 ^ (-56)`). -/
def sectorQNodeOut (D : GramData) (ac wc row0 row1 u v : ℕ) : ℕ :=
  forcingNodeOut entryKind D (nodeEntryRows u v) gramMomentZ row0 row1 (fun _ ↦ zeroTable) ac
    (12 * 2 ^ 52) wc

/-- The first `n` slots of the outputs `out p i` of the `32` nodes of panel `p`, widened to
`256` bits, with the node weights: slot `k` holds `∑ᵢ gramNodeWeight p i · (slot k of out p i)`.
-/
def sectorQPanelSum (n : ℕ) (out : ℕ → ℕ → ℕ) (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i)

/-! ### The command of a node -/

public meta section

open Lean in
/-- `sector_q_node sec N m p i` adds, for node `i` of panel `p` of the rule with `40` panels and
the sector named `sec` (`N` modes, `m` fields), the output `{sec}QLitP{p}N{i}` of the kernel of
the fields `Q ψ̄_a` as a literal computed during elaboration (the program `{sec}QNodeOut` on the
node rows read from level 8's literal `{sec}GramNodesP{p}`), its kernel check `{sec}QP{p}N{i}`
against `{sec}QOut p i`, and the kernel check `{sec}QFlagP{p}N{i}` that its flag, slot
`m (m + 1)`, is `1`.

It reads `{sec}QNodeOut`, `{sec}QOut`, `{sec}GramNodesP{p}` and `{sec}GramNodesP{p}_spec`,
resolved where the command stands: inside `namespace NavierStokes.Nonuniqueness.Exact.November`
with `NavierStokes.Nonuniqueness.Ball` open. `{sec}QOut p i` has to unfold to `{sec}QNodeOut` at
the two rows of `{sec}GramNodesP{p}_spec`, at `gramNodeU p i` and `gramNodeV 40 i`. The node
modules of the odd family, which `Computation/Exact/generate-q-gram.py --sector odd` writes,
consist of this command. -/
macro "sector_q_node " sec:ident n:num m:num p:num i:num : command => do
  let s := sec.getId.toString
  let pv := p.getNat
  let iv := i.getNat
  let mv := m.getNat
  let name (t : String) : Ident := mkIdent (Name.mkSimple t)
  let lit := name s!"{s}QLitP{pv}N{iv}"
  let thm := name s!"{s}QP{pv}N{iv}"
  let flag := name s!"{s}QFlagP{pv}N{iv}"
  let nodes := name s!"{s}GramNodesP{pv}"
  let spec := name s!"{s}GramNodesP{pv}_spec"
  let out := name s!"{s}QOut"
  let nodeOut := name s!"{s}QNodeOut"
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc₁ := FloatLib.Floats.ExecFloat.generatedDoc
    s!" The output of the kernel of the fields `Q ψ̄_a` of the {s} sector at node `{iv}` of \
      panel `{pv}`. "
  let doc₂ := FloatLib.Floats.ExecFloat.generatedDoc
    s!" The stored output of node `{iv}` of panel `{pv}` of the {s} sector is \
      `{s}QOut {pv} {iv}`. "
  let doc₃ := FloatLib.Floats.ExecFloat.generatedDoc
    s!" The flag, slot `{mv * (mv + 1)}`, of `{s}QOut {pv} {iv}` is `1`: every guard of node \
      `{iv}` of panel `{pv}` passes. "
  let c₁ ← `($doc₁:docComment
    def $lit : ℕ :=
      computed_nat% ($nodeOut (slot (80 * $n) $j0 $nodes) (slot (80 * $n) $j1 $nodes)
        (gramNodeU $p $i) (gramNodeV 40 $i)))
  let c₂ ← `($doc₂:docComment
    theorem $thm : $out $p $i = $lit := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      unfold $out
      rw [← h0, ← h1]
      cega)
  let c₃ ← `($doc₃:docComment
    theorem $flag : slot 128 ($m * ($m + 1)) ($out $p $i) = 1 := by
      rw [$thm:ident]
      cega)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Exact.November
