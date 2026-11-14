/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Precomputed
public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallTable

/-!
# The table kernel of the even sector against the intermediate tables

`evenTabOut p i` is the table kernel at node `i` of panel `p` of the rule with `40` panels against
the rows `evenTableRows` of the intermediate fields at the node, `evenTabAbsOk p i` checks that the
coefficient sums of these rows are at most `16 · 2 ^ 47`, and `evenTabPanelSum p` is the sum of the
pair rows of the panel with the node weights. `evenTableRowsOf` gives the same rows from the three
coefficient rows and the weight; with them as arguments compiled code evaluates the coefficient rows
once per node, which the literals of the shards use.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows evenTableRows evenTablePack
  evenTableAbs elemPackPN evenBallFreq)

/-- The packed row of the component `i` of the field `a` from the coefficient row `B` of the
component and the weight `W` (the row `evenTablePack` with `B = ballPRows i u v`,
`W = ballWeight u v`). -/
def evenTablePackOf (B W a : ℕ) (i : Fin 3) : ℤ :=
  Int.ofNat (natSum 150 fun l ↦ elemPackPN (decide ((i : ℕ) = 0)) (evenBallFreq i l)
      (Nat.sub (slot 264 (150 * a + l) B) W) (Nat.sub W (slot 264 (150 * a + l) B))) -
    Int.ofNat (natSum 150 fun l ↦ elemPackPN (decide ((i : ℕ) = 0)) (evenBallFreq i l)
      (Nat.sub W (slot 264 (150 * a + l) B)) (Nat.sub (slot 264 (150 * a + l) B) W))

/-- The table rows of the field `a` from the three coefficient rows and the weight. -/
def evenTableRowsOf (W B0 B1 B2 a : ℕ) : TableRows :=
  if a < 19 then
    ⟨evenTablePackOf B0 W a 0, 0, 0, evenTablePackOf B1 W a 1, 0, evenTablePackOf B2 W a 2⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

/-- The table kernel at node `i` of panel `p` against the intermediate tables. -/
def evenTabOut (p i : ℕ) : ℕ :=
  tableNodeOut evenGramData (gramQRows qMatLit (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
    (evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (evenTableRows (gramNodeU p i) (gramNodeV 40 i)) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)

/-- The coefficient sums of the tables at node `i` of panel `p` are at most `16 · 2 ^ 47`. -/
def evenTabAbsOk (p i : ℕ) : Bool :=
  natAll 19 fun a ↦ Nat.ble (evenTableAbs (gramNodeU p i) (gramNodeV 40 i) a 0) (2 ^ 51) &&
    Nat.ble (evenTableAbs (gramNodeU p i) (gramNodeV 40 i) a 1) (2 ^ 51) &&
    Nat.ble (evenTableAbs (gramNodeU p i) (gramNodeV 40 i) a 2) (2 ^ 51)

/-- The pair rows of the `32` nodes of panel `p` with the node weights. -/
def evenTabPanelSum (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide 380 (evenTabOut p i)

/-! ### The shard command -/

public meta section

open Lean in
/-- `even_table_node p i size hash` adds, for node `i` of panel `p` of the rule with `40` panels,
the output `evenTabLitP{p}N{i}` of the table kernel of the even sector against the intermediate
tables as a precomputed literal (`precomputed% size hash`, computed with the rows
`evenTableRowsOf`), its kernel check
`evenTabP{p}N{i}` against `evenTabOut` together with the coefficient bound `evenTabAbsOk` of the
tables, and its flag `evenTabFlagP{p}N{i}`. The shards of `Computation/Ball/table-shards.py`
consist of this command. -/
macro "even_table_node " p:num i:num size:num hash:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let lit := name s!"evenTabLitP{pv}N{iv}"
  let thm := name s!"evenTabP{pv}N{iv}"
  let flag := name s!"evenTabFlagP{pv}N{iv}"
  let nodes := name s!"evenGramNodesP{pv}"
  let spec := name s!"evenGramNodesP{pv}_spec"
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc : TSyntax ``Parser.Command.docComment := ⟨mkNode ``Parser.Command.docComment
    #[mkAtom "/--",
      mkAtom s!" The output of the even table kernel at node `{iv}` of panel `{pv}`. -/"]⟩
  let c₁ ← `($doc:docComment
    def $lit : ℕ :=
      precomputed% $size $hash computed_nat% (let u := gramNodeU $p $i
        let v := gramNodeV 40 $i
        tableNodeOut evenGramData (gramQRows qMatLit u v) gramMomentZ
            (slot (80 * 1257) $j0 $nodes) (slot (80 * 1257) $j1 $nodes)
            (evenTableRowsOf (ballWeight u v) (ballPRows 0 u v) (ballPRows 1 u v)
              (ballPRows 2 u v)) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)))
  let c₂ ← `(
    /-- For the panel `p` and node `i` of `even_table_node`, the stored output equals
    `evenTabOut p i`, and every component of all `19` intermediate tables satisfies the
    `evenTabAbsOk` coefficient-sum bound `2^51`. The kernel uses caps `2^57`, `12 * 2^52` and
    `2^58`. -/
    theorem $thm : evenTabOut $p $i = $lit ∧ evenTabAbsOk $p $i = true := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      unfold evenTabOut
      rw [← h0, ← h1]
      decide +kernel)
  let c₃ ← `(
    /-- The even table kernel has `1` in its `128`-bit flag slot `380` at the panel and node
    supplied to `even_table_node`, certifying its packed row guards and caps on sums of absolute
    values. -/
    theorem $flag : slot 128 (19 * (19 + 1)) (evenTabOut $p $i) = 1 := by
      rw [($thm).1]
      decide +kernel)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Ball
