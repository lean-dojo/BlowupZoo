/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.BlockWeight
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public import NavierStokes.Nonuniqueness.Exact.Compensation.Expansion
public import NavierStokes.Nonuniqueness.Exact.Data.Layout
public import CAS.Numerics.Binary64Grid

/-!
# The programs of the pairing certificate

## Motivation

The certificate of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) is a
set of natural numbers that the kernel computes again. Which programs does the kernel run, and
can they be read apart from the proofs about them?

## The idea

This module has the definitions that a certificate module evaluates, and nothing else: the
coefficient rows of a table of binary64 words with their test, the angular row of two modes
against a trigonometric family, the angular rows of a block for an assignment of families to
the six entries of `Q`, the accumulators, block certificates and tile certificate from a table
of radial combinations, and the test of a tile. All are functions on natural numbers built from
level 8's programs for packed rows. The certificate modules import this module and level 8's
tables only, so a change in a proof about the programs does not make the kernel repeat a
check.

## Main results

Definitions only (scope: all tables, families, groups and tiles).

* `wideRow`, `wideRowCheck`, `wideRows`: the coefficient rows of a table of words.
* `TrigFamily.offset`, `TrigFamily.isSin`, `angRun`, `runRat`, `runPi`, `angRuns`, `tValue`,
  `tCheck`, `familyRow`: the angular row of a frame pair against a family.
* `marchAngular`, `angularRowOf`, `blockAngularRows`, `blockAngularCheck`: the angular rows of a
  block.
* `weightAt`, `blockAccUpTo`, `blockAccOf`, `tileStep`, `tileAccs`, `tileCert`: blocks and tiles
  from a table of radial combinations.
* `tileInput`, `tileCheck`, `tileWeight`: the blocks of a tile, its test and its largest stored
  weight sum.

## Relations

The proofs are in the other modules of this folder: `WordRows.lean`, `AngularRows.lean`,
`Weights.lean`, `Assembly.lean`, `Sector.lean`. The programs use level 8's `blockNode`,
`blockCert`, `AngRun`, `runsSum`, `pickDown`, `pickUp`, `plusRowRevT`, `angularRowFast` and its
tables of coefficient rows and moments (`NavierStokes/Nonuniqueness/Ball/QMatrix/`), and
SymLean's `decodeWordToGrid` and `gridSlotCheck`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact

/-! ### The angular families -/

namespace TrigFamily

/-- The frequency offset of a family: its `n`-th function has frequency `2n + offset`. -/
def offset : TrigFamily → ℤ
  | cosEven => 0
  | sinEven => 2
  | sinOdd => 1
  | cosOdd => 1

/-- Whether the functions of a family are sines. -/
def isSin : TrigFamily → Bool
  | cosEven => false
  | sinEven => true
  | sinOdd => true
  | cosOdd => false

end TrigFamily

/-- The angular families of the March matrix of level 8, by entry `11, 12, 13, 22, 23, 33`. -/
def marchAngular : Fin 6 → TrigFamily :=
  ![.cosEven, .sinEven, .sinOdd, .cosEven, .sinEven, .cosEven]

namespace Ball.Pairing

/-! ### The coefficient rows of a table of words -/

/-- The coefficient row of the radial mode `m` of a table of binary64 words: the numerators of
its `150` numbers on the grid `2 ^ (-128)`, rounded toward zero, in signed slots of `222` bits.
They are exact when the words lie on the grid. -/
def wideRow (rows : ℕ → ℕ) (m : ℕ) : ℕ :=
  biasedPack 222 150 fun l ↦ decodeWordToGrid 128 (Data.word rows m l)

/-- The test that `wide` is the coefficient row of the packed row `row` of `150` stored words:
it fits `150` slots of `222` bits, and every word is a finite number on the grid `2 ^ (-128)`,
of absolute value at most `1`, with its numerator in the slot. -/
def wideRowCheck (row wide : ℕ) : Bool :=
  Nat.blt wide (2 ^ (222 * 150)) && CAS.Numerics.natAll 150 fun l ↦
    gridSlotCheck 222 128 wide l (Nat.xor (slot 64 l row) 9223372036854775808) &&
      Nat.ble (decodeWordToGridMagnitude 128 (Nat.xor (slot 64 l row) 9223372036854775808))
        (2 ^ 128)

/-- The list of the `300` coefficient rows stored in the slots of `222 · 150` bits of a
literal. -/
def wideRows (lit : ℕ) : List ℕ := (List.range 300).map fun m ↦ slot (222 * 150) m lit

/-! ### The angular row of a frame pair against a family -/

/-- `minusRowRev72` reading the stored table of moments. -/
def minusRowRevT (d : ℤ) (L M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 511 - (M : ℤ) + L - d / 2 ∧ 511 + (L : ℤ) - d / 2 ≤ 1024 then
    momentTableRevLit / 2 ^ (500 * (511 - (M : ℤ) + L - d / 2).toNat) % 2 ^ (500 * M)
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (72 + 1))
  else packSlots 500 M fun j ↦ minusMomentRow 72 d L (M - 1 - j)

/-- The data of a run for a family with frequency offset `o`: its sign, its length `N`, the
product `w` of its two packed factor rows, the product `wf` of the sums of the two rows, its
frequency offset `c` and its kind. -/
def angRun (sign : Bool) (o : ℤ) (N w wf : ℕ) (c : ℤ) (s : Bool) : AngRun :=
  ⟨sign, N, Nat.mul w (minusRowRevT (c - o) 150 (N + 150)),
    Nat.mul w (plusRowRevT (c + o) (N + 150)), Nat.mul (2 ^ (72 + 1)) wf, w, c, s⟩

/-- The rational part of a run against the `n`-th function of a family of kind `σ` (sine or
cosine), as a pair of natural numbers. -/
def runRat (σ : Bool) (r : AngRun) (n : ℕ) : ℕ × ℕ :=
  match r.s, σ with
  | false, false =>
    (Nat.add (slot 500 (r.N + 150 - 1 - (150 - 1 - n)) r.pm)
      (slot 500 (r.N + 150 - 1 - n) r.pp), Nat.mul 2 r.bw)
  | true, true =>
    (Nat.add (slot 500 (r.N + 150 - 1 - (150 - 1 - n)) r.pm) r.bw,
      Nat.add (slot 500 (r.N + 150 - 1 - n) r.pp) r.bw)
  | _, _ => (0, 0)

/-- The `π` part of a run against the `n`-th function of a family of kind `σ` and offset `o`, as
a pair of natural numbers. -/
def runPi (σ : Bool) (o : ℤ) (r : AngRun) (n : ℕ) : ℕ × ℕ :=
  match r.s, σ with
  | false, true =>
    (Nat.add (pickDown r.N (fun k ↦ slot 500 k r.wts) (1 - r.c - o) n)
        (pickUp r.N (fun k ↦ slot 500 k r.wts) (-1 - r.c + o) n),
      Nat.add (pickDown r.N (fun k ↦ slot 500 k r.wts) (-1 - r.c - o) n)
        (pickUp r.N (fun k ↦ slot 500 k r.wts) (1 - r.c + o) n))
  | true, false =>
    (Nat.add (pickDown r.N (fun k ↦ slot 500 k r.wts) (1 - r.c - o) n)
        (pickUp r.N (fun k ↦ slot 500 k r.wts) (1 - r.c + o) n),
      Nat.add (pickDown r.N (fun k ↦ slot 500 k r.wts) (-1 - r.c - o) n)
        (pickUp r.N (fun k ↦ slot 500 k r.wts) (-1 - r.c + o) n))
  | _, _ => (0, 0)

/-- The signed runs of the frame pair `(i, j)` of two modes for a family with offset `o`, in the
order and with the signs of `collectedAngularSum`, from the stored coefficient rows of level 8
(degrees below `100`). -/
def angRuns (o : ℤ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : List AngRun :=
  match angularFactorKind k i, angularFactorKind k' j with
  | 0, 0 =>
    [angRun true o (l / 2 + 1 + (l' / 2 + 1)) (Nat.mul (cosRowT l) (cosRowT l'))
        (Nat.mul (cosSumT l) (cosSumT l')) (plusFreq (l % 2) (l' % 2) 0) false,
      angRun true o (l / 2 + 1 + (l' / 2 + 1)) (Nat.mul (cosRowT l) (cosRevRowT l'))
        (Nat.mul (cosSumT l) (cosSumT l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2) 0) false]
  | 0, 1 =>
    [angRun false o (l / 2 + 1 + (l' / 2 + 1)) (Nat.mul (cosRowT l) (sinRowT l'))
        (Nat.mul (cosSumT l) (sinSumT l')) (plusFreq (l % 2) (l' % 2) 0) true,
      angRun true o (l / 2 + 1 + (l' / 2 + 1)) (Nat.mul (cosRowT l) (sinRevRowT l'))
        (Nat.mul (cosSumT l) (sinSumT l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2) 0) true]
  | 1, 0 =>
    [angRun false o (l' / 2 + 1 + (l / 2 + 1)) (Nat.mul (cosRowT l') (sinRowT l))
        (Nat.mul (cosSumT l') (sinSumT l)) (plusFreq (l' % 2) (l % 2) 0) true,
      angRun true o (l' / 2 + 1 + (l / 2 + 1)) (Nat.mul (cosRowT l') (sinRevRowT l))
        (Nat.mul (cosSumT l') (sinSumT l)) (minusFreq (l / 2 + 1) (l' % 2) (l % 2) 0) true]
  | 1, 1 =>
    [angRun true o (l / 2 + 1 + (l' / 2 + 1)) (Nat.mul (sinRowT l) (sinRevRowT l'))
        (Nat.mul (sinSumT l) (sinSumT l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2) 0) false,
      angRun false o (l / 2 + 1 + (l' / 2 + 1)) (Nat.mul (sinRowT l) (sinRowT l'))
        (Nat.mul (sinSumT l) (sinSumT l')) (plusFreq (l % 2) (l' % 2) 0) false]
  | _, _ => []

/-- The positive part of the angular value of the `n`-th function of a family, from the runs. -/
def runsPos (σ : Bool) (o : ℤ) (rs : List AngRun) (n : ℕ) : ℕ :=
  Nat.add (runsSum (runRat σ) rs n).1 (Nat.mul (piFixed 71).toNat (runsSum (runPi σ o) rs n).1)

/-- The negative part of the angular value of the `n`-th function of a family, from the runs. -/
def runsNeg (σ : Bool) (o : ℤ) (rs : List AngRun) (n : ℕ) : ℕ :=
  Nat.add (runsSum (runRat σ) rs n).2 (Nat.mul (piFixed 71).toNat (runsSum (runPi σ o) rs n).2)

/-- The angular value of the `n`-th function plus `2 ^ 63`, on the grid `2 ^ (-54)`, by one
natural division: the difference of the two parts rounded by `g` bits. -/
def tValue (σ : Bool) (o : ℤ) (g : ℕ) (rs : List AngRun) (n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.add (runsPos σ o rs n) (2 ^ (g - 1))) (2 ^ (63 + g)))
    (runsNeg σ o rs n)) (2 ^ g)

/-- The check of the `n`-th value: it lies strictly between `-2 ^ 63` and `2 ^ 63 - 1`. -/
def tCheck (σ : Bool) (o : ℤ) (g : ℕ) (rs : List AngRun) (n : ℕ) : Bool :=
  Nat.blt (Nat.add (runsNeg σ o rs n) (2 ^ g))
      (Nat.add (Nat.add (runsPos σ o rs n) (2 ^ (g - 1))) (2 ^ (63 + g))) &&
    Nat.blt (tValue σ o g rs n) (2 ^ 64 - 1)

/-- **The row of a family.** The `150` values of the angular integrals of the frame pair
`(i, j)` of two modes against the functions of the family `f`, each plus `2 ^ 63`, reversed, in
slots of `136` bits, with the runs computed once; `0` when the weight of a run or a value is out
of range. -/
def familyRow (f : TrigFamily) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  let rs := angRuns f.offset k l k' l' i j
  let g := 20 + 2 * (l + l')
  if rs.all (fun r ↦ Nat.blt r.bw (2 ^ 495)) &&
      CAS.Numerics.natAll 150 (fun n ↦ tCheck f.isSin f.offset g rs n) then
    packSlots 136 150 fun q ↦ tValue f.isSin f.offset g rs (149 - q)
  else 0

end Ball.Pairing

/-- **The angular row of a frame pair** for an assignment `fam` of angular families to the six
entries. The `150` values of the angular integrals of the frame pair `(i, j)` of two modes
against the angular functions of the entry, on the grid `2 ^ (-54)`, each plus `2 ^ 63`,
reversed, in slots of `136` bits: level 8's packed row when the entry has the March family, the
row `familyRow` otherwise; `0` when a check fails. -/
def angularRowOf (fam : Fin 6 → TrigFamily) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) : ℕ :=
  if fam (compensationSlot i j) = marchAngular (compensationSlot i j) then
    angularRowFast k l k' l' i j
  else Ball.Pairing.familyRow (fam (compensationSlot i j)) k l k' l' i j

namespace Ball.Pairing

/-! ### The angular rows of a block -/

/-- The angular rows of the frame slot pairs of a block for an expansion, with the constants of
`cNodeFast`: `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)` for two meridional groups, `(0, 2)`, `(1, 2)`
and `(2, 0)`, `(2, 1)` for mixed kinds and `(2, 2)` for two azimuthal groups. -/
def blockAngularRows (fam : Fin 6 → TrigFamily) (G G' : ModeGroup) : List (ℕ × ℕ) :=
  let rows : List ℕ := match G.kind, G'.kind with
    | .meridional, .meridional =>
      [angularRowOf fam .meridional G.degree .meridional G'.degree 0 0,
        angularRowOf fam .meridional G.degree .meridional G'.degree 0 1,
        angularRowOf fam .meridional G.degree .meridional G'.degree 1 0,
        angularRowOf fam .meridional G.degree .meridional G'.degree 1 1]
    | .meridional, .azimuthal =>
      [angularRowOf fam .meridional G.degree .azimuthal G'.degree 0 2,
        angularRowOf fam .meridional G.degree .azimuthal G'.degree 1 2]
    | .azimuthal, .meridional =>
      [angularRowOf fam .azimuthal G.degree .meridional G'.degree 2 0,
        angularRowOf fam .azimuthal G.degree .meridional G'.degree 2 1]
    | .azimuthal, .azimuthal =>
      [angularRowOf fam .azimuthal G.degree .azimuthal G'.degree 2 2]
  rows.map fun t ↦ (t, cNodeConst t)

/-- The angular checks of all frame slot pairs of a block: every angular row is stored. -/
def blockAngularCheck (fam : Fin 6 → TrigFamily) (G G' : ModeGroup) : Bool :=
  CAS.Numerics.natAll (fpCount G.kind G'.kind) fun j ↦
    !Nat.beq (angularRowOf fam G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j)) 0

/-! ### Blocks and tiles from a table of radial combinations -/

section Table

variable (g : ℕ → Fin 6 → ℕ)

/-- The node weight of frame slot pair `j` at node `k` of a block, plus `2 ^ 140`, from the
angular rows `t` of the block and the radial combinations `g k` of the six entries at the node
(each a row of `150` slots of `136` bits holding the value plus `2 ^ 63`). -/
def weightAt (G G' : ModeGroup) (t : List (ℕ × ℕ)) (k j : ℕ) : ℕ :=
  fpWeight G.kind G'.kind t (g k) (fun e ↦ cNodeBias (g k e)) j

/-- The accumulators of the block of the row group `G` and the column group `G'` with angular
rows `t` over the first `m` nodes, from the node rows `nodeRow c p i` of component `c` at node
`i` of panel `p` and the radial combinations `g`; the augmented column factors are spread with
stride `S`. -/
def blockAccUpTo (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ))
    (m : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ × ℕ) (0, 0) (fun k s ↦
    blockNode G.kind G'.kind t (g k) (fun e ↦ cNodeBias (g k e))
      (augWindow (nodeRow 0 (k / 32) (k % 32)) G.start G.size)
      (augWindow (nodeRow 1 (k / 32) (k % 32)) G.start G.size)
      (spreadSlots 210 S (G'.size + 1)
        (augWindow (nodeRow 0 (k / 32) (k % 32)) G'.start G'.size))
      (spreadSlots 210 S (G'.size + 1)
        (augWindow (nodeRow 1 (k / 32) (k % 32)) G'.start G'.size)) s) m

/-- The accumulators of a block over all `768` nodes. -/
def blockAccOf (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup) (t : List (ℕ × ℕ)) :
    ℕ × ℕ :=
  blockAccUpTo g S nodeRow G G' t 768

/-- One node of a tile: the node rows, the radial combinations and the row factors are read
once, and every block of the tile adds its contribution. -/
def tileStep (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G : ModeGroup)
    (cols : List (ModeGroup × List (ℕ × ℕ))) (k : ℕ) (accs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let p := k / 32
  let i := k % 32
  let r₀ := nodeRow 0 p i
  let r₁ := nodeRow 1 p i
  let A₀ := augWindow r₀ G.start G.size
  let A₁ := augWindow r₁ G.start G.size
  let g₀ := g k 0
  let g₁ := g k 1
  let g₂ := g k 2
  let g₃ := g k 3
  let g₄ := g k 4
  let g₅ := g k 5
  let m₀ := cNodeBias g₀
  let m₁ := cNodeBias g₁
  let m₂ := cNodeBias g₂
  let m₃ := cNodeBias g₃
  let m₄ := cNodeBias g₄
  let m₅ := cNodeBias g₅
  List.zipWith (fun c s ↦ blockNode G.kind c.1.kind c.2 ![g₀, g₁, g₂, g₃, g₄, g₅]
    ![m₀, m₁, m₂, m₃, m₄, m₅] A₀ A₁
    (spreadSlots 210 S (c.1.size + 1) (augWindow r₀ c.1.start c.1.size))
    (spreadSlots 210 S (c.1.size + 1) (augWindow r₁ c.1.start c.1.size)) s) cols accs

/-- The accumulators of all blocks of a tile over the first `m` nodes, by one pass. -/
def tileAccsUpTo (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G : ModeGroup)
    (cols : List (ModeGroup × List (ℕ × ℕ))) (m : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ ↦ List (ℕ × ℕ)) (cols.map fun _ ↦ (0, 0))
    (tileStep g S nodeRow G cols) m

/-- The accumulators of all blocks of a tile, by one pass over the nodes. -/
def tileAccs (S : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G : ModeGroup)
    (cols : List (ModeGroup × List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  tileAccsUpTo g S nodeRow G cols 768

/-- The certified outputs of the blocks of a tile in slots of `W` bits. -/
def tileCert (S d W : ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G : ModeGroup)
    (cols : List (ModeGroup × List (ℕ × ℕ))) : ℕ :=
  listPack W (List.zipWith (fun c s ↦ blockCert S G.size c.1.size d s) cols
    (tileAccs g S nodeRow G cols))

end Table

/-! ### The blocks of a tile, its test and its weight -/

/-- The blocks of a tile with row group `grp r`: the column groups `grp (slot 7 j idx)`, `j < L`,
with their angular rows for the families `fam`. -/
def tileInput (fam : Fin 6 → TrigFamily) (grp : ℕ → ModeGroup) (r L idx : ℕ) :
    List (ModeGroup × List (ℕ × ℕ)) :=
  (tileCols grp L idx).map fun G' ↦ (G', blockAngularRows fam (grp r) G')

/-- The finite test of the blocks of a tile literal `lit` with `L` blocks in slots of `W` bits,
row group `G` and column groups `col j`: every block passed its checks, and its angular rows for
the families `fam` are stored. -/
def tileCheck (fam : Fin 6 → TrigFamily) (L W : ℕ) (G : ModeGroup) (col : ℕ → ModeGroup)
    (lit : ℕ) : Bool :=
  CAS.Numerics.natAll L fun j ↦
    Nat.beq (slot 64 0 (slot W j lit)) 1 && blockAngularCheck fam G (col j)

/-- The largest stored weight sum of the `L` blocks of a tile literal in slots of `W` bits. -/
def tileWeight (L W lit : ℕ) : ℕ :=
  Nat.rec 0 (fun j a ↦ Nat.max a (certWeight (slot W j lit))) L

end Ball.Pairing

end NavierStokes.Nonuniqueness.Exact
