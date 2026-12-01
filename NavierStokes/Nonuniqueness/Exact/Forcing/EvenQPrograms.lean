/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.Programs
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.Sectors
public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.CrossKernel
public meta import FloatLib.Util.Declaration

/-!
# The programs of the Gram matrix of the fields `Q ψ̄_j` of the even sector

## Motivation

The bound (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is the largest
eigenvalue of the Gram matrix of the fields `q_j = Q ψ̄_j / λ̄_j`, for the `18` retained even
eigenfunctions of the November data, and the bounds (4.77), (4.79), (4.80) and (4.83) use the same
matrix. Which program does the kernel run at a node of the radial rule to get the pairings of
these fields, and which sums over the nodes give the matrix?

## The idea

At the node `i` of panel `p` of the rule with `40` panels the kernel of the forcing rows runs on
the entry rows of the November `Q`, the sector data of the November eigenvectors and zero tables.
With zero tables its rows are the fields `Q ψ̄_a` themselves, so its output holds the pairings
`∫₀^π ⟨Q ψ̄_a, Q ψ̄_b⟩ sin θ dθ` of all pairs `a ≤ b` at the radius of the node, as two integers
per pair, and a flag that is `1` when every guard of the node passes. The sum over the `32`
nodes of a panel of these integers with the integer weights of the rule is the contribution of
the panel to the matrix.

This module has the definitions that a certificate module evaluates and the command that states
one node, and no proof about the programs, so that a change in a proof does not make the kernel
repeat a node.

## Main results

Definitions only (one example, the November data; scope of the kernel: see
`Forcing/Programs.lean`).

* `entryKind`: the kinds (cosine or sine in the polar angle) of the six entries of the November
  `Q`.
* `evenQOut p i`: the output of the kernel at node `i` of panel `p`.
* `evenQPanelSum p`: the weighted sum of the pair rows over the nodes of panel `p`.
* `even_q_node p i`: the command of a node certificate. It adds the output as a literal
  computed during elaboration, the kernel check that the literal is `evenQOut p i`, and the
  kernel check that its flag is `1`.

## Relations

The kernel is `Forcing.forcingNodeOut` (`Forcing/Programs.lean`), the entry rows are
`nodeEntryRows` (`ExactCert/Forcing/EntryMatrices.lean`), the sector data `evenPsiData`
(`ExactCert/Forcing/PsiData/Sectors.lean`). The nodes `gramNodeU`, `gramNodeV`, their weights
`gramNodeWeight`, the moment row `gramMomentZ`, the widening `pairsWide`, the zero table and the
node rows `evenRadialValueAt` with their literals `evenGramNodesP{p}` are level 8's
(`NavierStokes/Nonuniqueness/Ball/QGram/`); they do not depend on the compensation matrix or on
the eigenvectors. Level 8's twin for its March data is `evenTabOut` with `even_table_node`
(`Ball/QGram/EvenTableNodes.lean`). The meaning of the output is proved in
`Forcing/EvenQNode.lean`, the modules of the nodes are `ExactCert/Forcing/EvenQGram/`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- The kinds of the six entries `11, 12, 13, 22, 23, 33` of the November `Q` in the polar
angle: `true` for a family of sines, `false` for a family of cosines. -/
def entryKind (s : Fin 6) : Bool := (angular s).isSin

/-- **The kernel of the fields `Q ψ̄_a` of the even sector at a node.** The output of the kernel
of the forcing rows at node `i` of panel `p` of the rule with `40` panels, for the entry rows of
the November `Q`, the `18` retained even eigenfunctions and zero tables: the pairings of all
pairs `a ≤ b` in `342` slots of width `128`, and the flag in slot `342`. The caps on the sums of
absolute values are `2 ^ 55` for the frame components of a field (grid `2 ^ (-56)`),
`12 · 2 ^ 52` for an entry row (grid `2 ^ (-52)`) and `2 ^ 56` for the rows of a field `Q ψ̄_a`
(grid `2 ^ (-56)`). -/
def evenQOut (p i : ℕ) : ℕ :=
  forcingNodeOut entryKind evenPsiData (nodeEntryRows (gramNodeU p i) (gramNodeV 40 i))
    gramMomentZ (evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (fun _ ↦ zeroTable) (2 ^ 55) (12 * 2 ^ 52) (2 ^ 56)

/-- The pair rows of the `32` nodes of panel `p` with the node weights: slot `k` of width `256`
holds `∑ᵢ gramNodeWeight p i · (slot k of evenQOut p i)`. -/
def evenQPanelSum (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide 342 (evenQOut p i)

/-! ### The command of a node -/

public meta section

open Lean in
/-- `even_q_node p i` adds, for node `i` of panel `p` of the rule with `40` panels, the output
`evenQLitP{p}N{i}` of the kernel of the fields `Q ψ̄_a` of the even sector as a literal computed
during elaboration (with the node rows read from level 8's literal `evenGramNodesP{p}`), its
kernel check `evenQP{p}N{i}` against `evenQOut p i`, and the kernel check `evenQFlagP{p}N{i}`
that its flag is `1`. The modules of `Computation/Exact/generate-even-q-gram.py` consist of this
command. -/
macro "even_q_node " p:num i:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let lit := name s!"evenQLitP{pv}N{iv}"
  let thm := name s!"evenQP{pv}N{iv}"
  let flag := name s!"evenQFlagP{pv}N{iv}"
  let nodes := name s!"evenGramNodesP{pv}"
  let spec := name s!"evenGramNodesP{pv}_spec"
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc := FloatLib.Floats.ExecFloat.generatedDoc
    s!" The output of the kernel of the fields `Q ψ̄_a` of the even sector at node `{iv}` of \
      panel `{pv}`. "
  let c₁ ← `($doc:docComment
    def $lit : ℕ :=
      computed_nat% (let u := gramNodeU $p $i
        let v := gramNodeV 40 $i
        forcingNodeOut entryKind evenPsiData (nodeEntryRows u v) gramMomentZ
            (slot (80 * 1257) $j0 $nodes) (slot (80 * 1257) $j1 $nodes)
            (fun _ ↦ zeroTable) (2 ^ 55) (12 * 2 ^ 52) (2 ^ 56)))
  let c₂ ← `(
    /-- For the panel `p` and node `i` of `even_q_node`, the stored output is `evenQOut p i`. -/
    theorem $thm : evenQOut $p $i = $lit := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      unfold evenQOut
      rw [← h0, ← h1]
      cega)
  let c₃ ← `(
    /-- The kernel of the fields `Q ψ̄_a` of the even sector has `1` in its flag slot `342` at
    the panel and node of `even_q_node`: every guard of the node passes. -/
    theorem $flag : slot 128 (18 * (18 + 1)) (evenQOut $p $i) = 1 := by
      rw [$thm:ident]
      cega)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Exact.November
