/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQPrograms

/-!
# The programs of the Gram matrix of the fields `Q ψ̄_j` of the odd sector

## Motivation

The bounds (4.78), (4.81), (4.82), (4.87) and `Θ_s^v` of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, pp. 43-44) all use the Gram matrix `GQ` of the fields `q_j = Q ψ̄_j / λ̄_j` of the
`25` retained odd eigenfunctions of the November data. Which program does the kernel run at a
node of the radial rule to get the pairings of these fields, and which sums over the nodes give
the matrix?

## The idea

It is the program of a sector with the data of the odd sector. At node `i` of panel `p` of the
rule with `40` panels the kernel of the forcing rows runs on the entry rows of the November
`Q`, the sector data of the `25` odd eigenvectors and zero tables. Its output holds `2π` times
the pairings `∫₀^π ⟨Q ψ̄_a, Q ψ̄_b⟩ sin θ dθ` of all pairs `a ≤ b` at the radius of the node,
rounded, as two integers per pair, and a flag that is `1` when every guard of the node passes.

The caps differ from those of the even sector. Near the origin the rows of the odd fields
`Q ψ̄_a` have sums of absolute values above `1`: with the caps `2⁵⁵`, `2⁵⁶` of the even family
the flag is `0` on panels `0`, `1` and `5` (interpreter, sample of nodes). The caps here are
those of level 8's odd family, `2⁵⁷` and `2⁵⁸`, with which the flag is `1` at all `1280` nodes
(the kernel checks of the family, `ExactCert/OddQGram/`).

This module has definitions only, so that a change in a proof does not make the kernel repeat
a node.

## Main results

Definitions only (one example, the November data).

* `oddQNodeOut row0 row1 u v`: the kernel at the point `u / v` with node rows `row0`, `row1`.
* `oddQOut p i`: the output of the kernel at node `i` of panel `p`.
* `oddQPanelSum p`: the weighted sum of the pair rows over the nodes of panel `p`.

## Relations

`sectorQNodeOut`, `sectorQPanelSum` and the command `sector_q_node` are of
`Forcing/SectorQPrograms.lean`; the sector data are `oddPsiData`
(`ExactCert/Forcing/PsiData/Sectors.lean`); the node rows `oddRadialValueAt` with their
literals `oddGramNodesP{p}` are level 8's (`NavierStokes/Nonuniqueness/Ball/QGram/`). The twin
for the even sector is `evenQOut` with `even_q_node` (`Forcing/EvenQPrograms.lean`); level 8's
twin for its March data and its tables is `oddTabOut` (`Ball/QGram/OddTableNodes.lean`), with
the same caps. The meaning of the output is `RowSector.Valid.zeroTable_node_cs`
(`Forcing/SectorQNode.lean`) with `oddQOut_eq` (`Forcing/OddQRule.lean`), the modules of the
nodes are `ExactCert/OddQGram/`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The kernel of the fields `Q ψ̄_a` of the odd sector at a point `u / v`**, with the node
rows `row0`, `row1` of the odd modes: `sectorQNodeOut` for the `25` retained odd eigenfunctions,
with the cap `2 ^ 57` for the frame components of a field and `2 ^ 58` for the rows of a field
`Q ψ̄_a`. The pairings of all pairs `a ≤ b` are in `650` slots of width `128`, the flag in slot
`650`. -/
def oddQNodeOut (row0 row1 u v : ℕ) : ℕ :=
  sectorQNodeOut oddPsiData (2 ^ 57) (2 ^ 58) row0 row1 u v

/-- **The kernel of the fields `Q ψ̄_a` of the odd sector at a node**: `oddQNodeOut` at node `i`
of panel `p` of the rule with `40` panels, with level 8's node rows of the `1260` odd modes. -/
def oddQOut (p i : ℕ) : ℕ :=
  oddQNodeOut (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (gramNodeU p i) (gramNodeV 40 i)

/-- The pair rows of the `32` nodes of panel `p` with the node weights: slot `k` of width `256`
holds `∑ᵢ gramNodeWeight p i · (slot k of oddQOut p i)`. -/
def oddQPanelSum (p : ℕ) : ℤ := sectorQPanelSum 650 oddQOut p

end NavierStokes.Nonuniqueness.Exact.November
