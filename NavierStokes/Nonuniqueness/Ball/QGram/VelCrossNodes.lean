/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Precomputed
public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.CrossKernel
public import NavierStokes.Nonuniqueness.Ball.QGram.ScaledRows
public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTables

/-!
# The cross kernel of the odd fields against the frozen velocities at the nodes

The rows of the compensated odd fields and of the frozen velocities exceed the slot guards of the
cross kernel, so the kernel runs on the entry rows scaled by `2 ^ (-3)` (`velQ`) and the velocity
rows of a kernel `K` scaled by `2 ^ (-6)` (`velPhi K`), every slot rounded with ties away from zero.
`velCrossOut K p i` is the cross kernel at node `i` of panel `p` of the rule with `40` panels, the
pair `(a, b)` in the slots `2 (25 a + b)` and `2 (25 a + b) + 1`. `velPhiOf` gives the velocity rows
from the three first stages of the velocity tables, so that compiled code forms them once per node.
The `1250` pair slots exceed the `1024` slots of `pairsWide`, so `pairsWide1250` widens them in two
pieces (`pairsWide1250_eq`); `velCrossPanelSum K p` is the sum of the widened rows with the node
weights.

The command `vel_cross_node K p i size hash` writes the node: its output as a precomputed literal
(`precomputed%`, from a data file of `size` bytes and hash `hash`), the kernel check against
`velCrossOut K p i` and the flag. The node modules import these definitions and the command, but
none of the proofs about the kernel output.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Determinant (ResidualKernel velBallTables velBallTablesOf
  velBallStage velBallModes)

/-- The six rows mapped by `f`. -/
def Six.mapRows (f : ℤ → ℤ) (x : Six) : Six := ⟨f x.r0, f x.r1, f x.r2, f x.r3, f x.r4, f x.r5⟩

/-- Reading entry `s < 6` after mapping all six rows applies `f` to the original entry. -/
theorem Six.get_mapRows (f : ℤ → ℤ) (x : Six) (s : Fin 6) :
    (x.mapRows f).get s = f (x.get s) := by
  fin_cases s <;> rfl

/-- The six table rows mapped by `f`. -/
def TableRows.mapRows (f : ℤ → ℤ) (t : TableRows) : TableRows :=
  ⟨f t.r0c, f t.r0s, f t.r1c, f t.r1s, f t.r2c, f t.r2s⟩

/-- Mapping the six table rows commutes with selecting either sine/cosine row of any
frame component `i < 3`. -/
theorem TableRows.get_mapRows (f : ℤ → ℤ) (t : TableRows) (i : Fin 3) (τ : Bool) :
    (t.mapRows f).get i τ = f (t.get i τ) := by
  fin_cases i <;> cases τ <;> rfl

/-- The entry rows scaled by `2 ^ (-3)`. -/
def velQ (u v : ℕ) : Six := (gramQRows qMatLit u v).mapRows (zRoundSym 128 601 3)

/-- The velocity rows of the field `b` of the kernel `K` scaled by `2 ^ (-6)`. -/
def velPhi (K : ResidualKernel) (u v b : ℕ) : TableRows :=
  (velBallTables K u v b).mapRows (zRoundSym 128 601 6)

/-- The scaled velocity rows from the three first stages. -/
def velPhiOf (S0 S1 S2 b : ℕ) : TableRows :=
  (velBallTablesOf S0 S1 S2 b).mapRows (zRoundSym 128 601 6)

/-- The cross kernel at node `i` of panel `p` against the frozen velocities of the kernel `K`. -/
def velCrossOut (K : ResidualKernel) (p i : ℕ) : ℕ :=
  crossNodeOut oddGramData (velQ (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
    (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (velPhi K (gramNodeU p i) (gramNodeV 40 i)) 25 (2 ^ 57) (12 * 2 ^ 52) (2 ^ 59)

/-- The `1250` slots of a cross kernel output widened to `256` bits, in two pieces. -/
def pairsWide1250 (out : ℕ) : ℤ :=
  Int.add (pairsWide 1024 out) (zUp 256 1024 (pairsWide 226 (Nat.div out (2 ^ (128 * 1024)))))

/-- Widening the first `1250` biased `128`-bit pair slots yields their signed packed row
in `256`-bit slots; the split into `1024` and `226` slots preserves every index. -/
theorem pairsWide1250_eq (out : ℕ) :
    pairsWide1250 out = zPack 256 1250 fun j ↦ signedSlot 128 j out := by
  unfold pairsWide1250
  rw [Int.add_def, zUp_eq, pairsWide_eq (by norm_num), pairsWide_eq (by norm_num)]
  have hs : ∀ j, signedSlot 128 j (Nat.div out (2 ^ (128 * 1024))) =
      signedSlot 128 (j + 1024) out := fun j ↦ by
    unfold signedSlot
    rw [show Nat.div out (2 ^ (128 * 1024)) = out / 2 ^ (128 * 1024) from rfl, slot_div_two_pow]
  simp only [hs]
  unfold zPack
  rw [show (1250 : ℕ) = 1024 + 226 from rfl, sum_range_add, sum_mul]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_comm 1024 j, mul_assoc, ← pow_add,
    show 256 * j + 256 * 1024 = 256 * (j + 1024) by ring]

/-- The widened pair rows of the `32` nodes of panel `p` with the node weights. -/
def velCrossPanelSum (K : ResidualKernel) (p : ℕ) : ℤ :=
  ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide1250 (velCrossOut K p i)

/-! ### The node command -/

public meta section

open Lean in
/-- `vel_cross_node K p i size hash` adds, for node `i` of panel `p` of the rule with `40` panels,
the output `velCrossLitP{p}N{i}` of the cross kernel of the odd fields against the frozen
velocities of the kernel `K`, on the scaled rows `velQ` and `velPhiOf`, as a precomputed literal
(`precomputed% size hash`), its kernel check `velCrossP{p}N{i}` against `velCrossOut K p i`, and
its flag `velCrossFlagP{p}N{i}`, in the current namespace. The node modules written by
`Computation/Ball/table-shards.py` (sector `vel`, with `--family` for the shifted families)
consist of this command. -/
macro "vel_cross_node " K:ident p:num i:num size:num hash:num : command => do
  let pv := p.getNat
  let iv := i.getNat
  let name (s : String) : Ident := mkIdent (Name.mkSimple s)
  let lit := name s!"velCrossLitP{pv}N{iv}"
  let thm := name s!"velCrossP{pv}N{iv}"
  let flag := name s!"velCrossFlagP{pv}N{iv}"
  let nodes := mkIdent (`NavierStokes.Nonuniqueness.Ball ++ Name.mkSimple s!"oddGramNodesP{pv}")
  let spec := mkIdent (`NavierStokes.Nonuniqueness.Ball ++
    Name.mkSimple s!"oddGramNodesP{pv}_spec")
  let j0 := Syntax.mkNumLit (toString (2 * iv))
  let j1 := Syntax.mkNumLit (toString (2 * iv + 1))
  let doc : TSyntax ``Parser.Command.docComment := ⟨mkNode ``Parser.Command.docComment
    #[mkAtom "/--",
      mkAtom s!" The output of the cross kernel at node `{iv}` of panel `{pv}`. -/"]⟩
  let c₁ ← `($doc:docComment
    def $lit : ℕ :=
      precomputed% $size $hash computed_nat% (let u := gramNodeU $p $i
        let v := gramNodeV 40 $i
        crossNodeOut oddGramData (velQ u v) gramMomentZ
            (slot (80 * 1260) $j0 $nodes) (slot (80 * 1260) $j1 $nodes)
            (velPhiOf (velBallStage $K (velBallModes u v).1 0)
              (velBallStage $K (velBallModes u v).1 1) (velBallStage $K (velBallModes u v).1 2))
            25 (2 ^ 57) (12 * 2 ^ 52) (2 ^ 59)))
  let c₂ ← `(
    /-- For `K`, panel `p` and node `i` supplied to `vel_cross_node`, the stored literal equals
    `velCrossOut K p i`: the `25` odd fields against `25` frozen velocities, with entry rows
    scaled by `2^(-3)` and velocity rows by `2^(-6)` before the kernel. -/
    theorem $thm : velCrossOut $K $p $i = $lit := by
      have h0 := $spec $j0
      have h1 := $spec $j1
      rw [show (($j0 : Fin 64) : ℕ) = $j0 from rfl, show ($j0 : ℕ) % 2 = 0 from rfl,
        show ($j0 : ℕ) / 2 = $i from rfl] at h0
      rw [show (($j1 : Fin 64) : ℕ) = $j1 from rfl, show ($j1 : ℕ) % 2 = 1 from rfl,
        show ($j1 : ℕ) / 2 = $i from rfl] at h1
      unfold velCrossOut
      rw [← h0, ← h1]
      decide +kernel)
  let c₃ ← `(
    /-- The velocity cross kernel has `1` in its `128`-bit flag slot `1250` at the selected panel
    and node, certifying the packed row guards and caps `2^57`, `12 * 2^52` and `2^59` on frame,
    entry and product rows. -/
    theorem $flag : slot 128 (2 * (25 * 25)) (velCrossOut $K $p $i) = 1 := by
      rw [$thm:ident]
      decide +kernel)
  return ⟨mkNullNode #[c₁, c₂, c₃]⟩

end

end NavierStokes.Nonuniqueness.Ball
