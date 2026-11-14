/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Precomputed
public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel
public import NavierStokes.Nonuniqueness.Determinant.OddBallTables

/-!
# The table kernel of the odd sector against the frozen tables

`oddTabOut p i` is the table kernel at node `i` of panel `p` of the rule with `40` panels against
the rows `oddBallTables` of the frozen tables `P_a` of the odd residual split at the node, and
`oddTabPanelSum p` is the sum of the pair rows of the panel with the node weights. The literals of
the shards evaluate the rows as `oddBallTablesOf` of the three packed coefficient rows, so that
compiled code forms them once per node.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Determinant (oddBallTables oddBallTablesOf oddBallPacked)

/-- The table kernel at node `i` of panel `p` against the frozen tables. -/
def oddTabOut (p i : ℕ) : ℕ :=
  tableNodeOut oddGramData (gramQRows qMatLit (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
    (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddBallTables (gramNodeU p i) (gramNodeV 40 i)) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)

/-- The pair rows of the `32` nodes of panel `p` with the node weights. -/
def oddTabPanelSum (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide 650 (oddTabOut p i)

/-! ### The shard command -/

public meta section

open Lean in
/-- `odd_table_node p i size hash` adds, for node `i` of panel `p` of the rule with `40` panels,
the output `oddTabLitP{p}N{i}` of the table kernel of the odd sector against the frozen tables as
a precomputed literal (`precomputed% size hash`, computed with the rows `oddBallTablesOf`), its
kernel check `oddTabP{p}N{i}` against `oddTabOut`, and its flag `oddTabFlagP{p}N{i}`. The shards of
`Computation/Ball/table-shards.py` consist of this command, for two nodes each. -/
macro "odd_table_node " p:num i:num size:num hash:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let lit := name s!"oddTabLitP{pv}N{iv}"
  let thm := name s!"oddTabP{pv}N{iv}"
  let flag := name s!"oddTabFlagP{pv}N{iv}"
  let nodes := name s!"oddGramNodesP{pv}"
  let spec := name s!"oddGramNodesP{pv}_spec"
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc : TSyntax ``Parser.Command.docComment := ⟨mkNode ``Parser.Command.docComment
    #[mkAtom "/--",
      mkAtom s!" The output of the odd table kernel at node `{iv}` of panel `{pv}`. -/"]⟩
  let c₁ ← `($doc:docComment
    def $lit : ℕ :=
      precomputed% $size $hash computed_nat% (let u := gramNodeU $p $i
        let v := gramNodeV 40 $i
        tableNodeOut oddGramData (gramQRows qMatLit u v) gramMomentZ
            (slot (80 * 1260) $j0 $nodes) (slot (80 * 1260) $j1 $nodes)
            (oddBallTablesOf (oddBallPacked 0 u v) (oddBallPacked 1 u v)
              (oddBallPacked 2 u v)) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)))
  let c₂ ← `(
    /-- For the panel `p` and node `i` of `odd_table_node`, the stored literal equals
    `oddTabOut p i`, the kernel against the `25` frozen tables with caps `2^57`, `12 * 2^52` and
    `2^58` for frame, entry and table-product rows. -/
    theorem $thm : oddTabOut $p $i = $lit := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      unfold oddTabOut
      rw [← h0, ← h1]
      decide +kernel)
  let c₃ ← `(
    /-- The odd table kernel has `1` in its `128`-bit flag slot `650` at the panel and node
    supplied to `odd_table_node`, certifying its packed row guards and caps on sums of absolute
    values. -/
    theorem $flag : slot 128 (25 * (25 + 1)) (oddTabOut $p $i) = 1 := by
      rw [$thm:ident]
      decide +kernel)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Ball
