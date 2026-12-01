/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes

/-!
# The fields `Q ψ̄_j` at a node against a subtracted table

At a node the kernel forms the θ-rows of `u_i = ∑_I P_iI ψ_I` (`P` the doubled entry rows, `ψ`
the frame components of a field), so that `u ≈ √(2π) σ⁻¹ Q ψ̄` with `σ = (4π)^(-1/2)`. A product
of an entry row and a field row has the type of the exclusive or of their types, and the
components `θ`, `φ` of `Q ψ̄` have both types (`A23 ψ_φ` and `A23 ψ_θ` are cosine series), so every
component splits into a cosine part and a sine part (`qPart`, `799` slots on the grid
`2 ^ (-108)`, frequencies `-399, …, 399`).

Against the rows `p_{iτ}` of a table field (`601` slots each on the grid `2 ^ (-48)`) the kernel
forms `w_{iτ} = u_{iτ} - c p_{iτ}` with `c = ⌊√(2π) 2 ^ 60⌋`, rounded to `2 ^ (-56)` (`wRow`).
The pairing `∫₀^π ⟪w_a, w_b⟫ sin θ dθ` of two fields has a rational part, from the products
`cos · cos` and `sin · sin` against the moments `momentFixed48`, and a part multiplying `π / 2`,
from the products `cos · sin` at the frequencies `±1`. Since the moment row is symmetric, the
rational part is `∑ (w_a ∗ g_b)[798]` over the six rows, `g = (w ∗ μ)[798 + ·]` (`tgRow`), and the
part multiplying `π / 2` is `∑ (w_a ∗ d_b)[798]` against the difference rows
`d[t] = w[t + 1] - w[t - 1]` (`tdRow`) of the parts of the other type. Both are coefficients of
one product of the rows `tuRow a` and `tvRow b` (`tablePairSlots`), as in the Gram kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The part of type `τ` (`false` cosine, `true` sine) of component `i` of `∑_I P_iI ψ_I`:
`799` slots on the grid `2 ^ (-108)`. -/
def qPart (q : Six) (psi : Fin 3 → ℤ) (i : Fin 3) (τ : Bool) : ℤ :=
  let term (I : Fin 3) : ℤ :=
    let s := compensationSlot i I
    if (entryIsSin s != compIsSin I) = τ then
      zSigned (entryIsSin s) (compIsSin I) (Int.mul (q.get s) (psi I))
    else 0
  Int.add (Int.add (term 0) (term 1)) (term 2)

/-- `⌊√(2π) 2 ^ 60⌋`. -/
def sqrtTwoPiFixed : ℤ := 2889945641877637932

/-- The six rows of a table field at a node: component `i`, cosine part (`τ = false`) and sine
part, `601` slots each on the grid `2 ^ (-48)` (frequencies `-300, …, 300`). -/
structure TableRows where
  /-- Component `0`, cosine part. -/ r0c : ℤ
  /-- Component `0`, sine part. -/ r0s : ℤ
  /-- Component `1`, cosine part. -/ r1c : ℤ
  /-- Component `1`, sine part. -/ r1s : ℤ
  /-- Component `2`, cosine part. -/ r2c : ℤ
  /-- Component `2`, sine part. -/ r2s : ℤ

/-- Row `(i, τ)` of a table field. -/
def TableRows.get (t : TableRows) (i : Fin 3) (τ : Bool) : ℤ :=
  if i = 0 then (if τ then t.r0s else t.r0c) else if i = 1 then (if τ then t.r1s else t.r1c)
  else (if τ then t.r2s else t.r2c)

/-- `w_{iτ} = u_{iτ} - c p_{iτ}` rounded from `2 ^ (-108)` to `2 ^ (-56)` (`799` slots). -/
def wRow (q : Six) (psi : Fin 3 → ℤ) (t : TableRows) (i : Fin 3) (τ : Bool) : ℤ :=
  zRound 128 799 52
    (Int.sub (qPart q psi i τ) (Int.mul sqrtTwoPiFixed (zUp 128 99 (t.get i τ))))

/-- The six rows `w` of a field, in the order `(0, cos), (0, sin), (1, cos), …`. -/
def wRows (q : Six) (psi : Fin 3 → ℤ) (t : TableRows) : Six :=
  ⟨wRow q psi t 0 false, wRow q psi t 0 true, wRow q psi t 1 false, wRow q psi t 1 true,
    wRow q psi t 2 false, wRow q psi t 2 true⟩

/-- The moment-weighted row `g = (w ∗ μ)[798, …, 1596]`, rounded from `2 ^ (-104)` to
`2 ^ (-48)`. -/
def tgRow (w μ : ℤ) : ℤ := zRound 128 799 56 (zRestrict 128 2395 798 799 (Int.mul w μ))

/-- The difference row `d[t] = w[t + 1] - w[t - 1]` (`w[-1] = 0`). -/
def tdRow (w : ℤ) : ℤ :=
  Int.sub (zRestrict 128 801 2 799 (zUp 128 1 w)) (zRestrict 128 801 0 799 (zUp 128 1 w))

/-- The pairing row `[w_{0c} | w_{0s} | w_{1c} | w_{1s} | w_{2c} | w_{2s}]` of a field. -/
def tuRow (w : Six) : ℤ :=
  Int.add (Int.add (Int.add (Int.add (Int.add w.r0 (zUp 128 799 w.r1)) (zUp 128 1598 w.r2))
    (zUp 128 2397 w.r3)) (zUp 128 3196 w.r4)) (zUp 128 3995 w.r5)

/-- The paired row of a field: block `5 - k` pairs with block `k` of `tuRow`; the rational part
`[-g_{2s} | g_{2c} | -g_{1s} | g_{1c} | -g_{0s} | g_{0c}]` and, `9588` slots up, the part
multiplying `π / 2`, `[d_{2c} | d_{2s} | d_{1c} | d_{1s} | d_{0c} | d_{0s}]`. -/
def tvRow (w : Six) (μ : ℤ) : ℤ :=
  let blocks (b0 b1 b2 b3 b4 b5 : ℤ) : ℤ :=
    Int.add (Int.add (Int.add (Int.add (Int.add b0 (zUp 128 799 b1)) (zUp 128 1598 b2))
      (zUp 128 2397 b3)) (zUp 128 3196 b4)) (zUp 128 3995 b5)
  Int.add (blocks (Int.neg (tgRow w.r5 μ)) (tgRow w.r4 μ) (Int.neg (tgRow w.r3 μ)) (tgRow w.r2 μ)
      (Int.neg (tgRow w.r1 μ)) (tgRow w.r0 μ))
    (zUp 128 9588 (blocks (tdRow w.r4) (tdRow w.r5) (tdRow w.r2) (tdRow w.r3) (tdRow w.r0)
      (tdRow w.r1)))

/-! ### The node -/

/-- The two parts of the pairing of the rows `U` of one field and `V` of another, biased by
`2 ^ 127`, at the slots `k` and `k + 1` of width `128`: the coefficients `4793` and `14381` of
`U V`. -/
def tablePairSlots (U V : ℤ) (k : ℕ) : ℕ :=
  let P := Int.toNat (Int.add (Int.mul U V) (zBias 128 19175))
  Nat.add (Nat.shiftLeft (slot 128 4793 P) (Nat.mul 128 k))
    (Nat.shiftLeft (slot 128 14381 P) (Nat.mul 128 (Nat.add k 1)))

/-- The pairings of all pairs `a ≤ b` of a list of rows `(U, V)` after the state
`(packed, next free slot)`, in the order `(0, 0), (0, 1), …, (1, 1), …`. -/
def tablePairsPackedFrom : List (ℤ × ℤ) → ℕ × ℕ → ℕ × ℕ
  | [], st => st
  | x :: xs, st => tablePairsPackedFrom xs ((x :: xs).foldl (fun (st' : ℕ × ℕ) y ↦
      (Nat.add st'.1 (tablePairSlots x.1 y.2 st'.2), Nat.add st'.2 2)) st)

/-- The frame components of field `a` at a node from the batched sums. -/
def psiRows (F a : ℕ) (sums : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (fieldRow F a sums.1, fieldRow F a sums.2.1, fieldRow F a sums.2.2)

/-- The guards of the rows of a field against a table: the frame components fit `58` bits, the
table rows `61`, the rows `w` `56` and the rows `g` `58`. -/
def tableFieldOk (psi : ℤ × ℤ × ℤ) (t : TableRows) (w : Six) (μ : ℤ) : Bool :=
  zGuard 128 199 58 psi.1 && zGuard 128 199 58 psi.2.1 && zGuard 128 199 58 psi.2.2 &&
    zGuard 128 601 61 t.r0c && zGuard 128 601 61 t.r0s && zGuard 128 601 61 t.r1c &&
    zGuard 128 601 61 t.r1s && zGuard 128 601 61 t.r2c && zGuard 128 601 61 t.r2s &&
    zGuard 128 799 56 w.r0 && zGuard 128 799 56 w.r1 && zGuard 128 799 56 w.r2 &&
    zGuard 128 799 56 w.r3 && zGuard 128 799 56 w.r4 && zGuard 128 799 56 w.r5 &&
    zGuard 128 799 58 (tgRow w.r0 μ) && zGuard 128 799 58 (tgRow w.r1 μ) &&
    zGuard 128 799 58 (tgRow w.r2 μ) && zGuard 128 799 58 (tgRow w.r3 μ) &&
    zGuard 128 799 58 (tgRow w.r4 μ) && zGuard 128 799 58 (tgRow w.r5 μ)

/-- The output of the table kernel at a node: the pairings `(rational part, part multiplying
π / 2)` of all pairs `a ≤ b` of the fields of `D` against the tables `tab a`, two slots of width
`128` per pair, plus `2 ^ 127`; one slot above them `1` if every guard passes. The guards: the
entry rows fit `56` bits, the group combinations `58`, the rows of every field
(`tableFieldOk`), and the sums of absolute values of the entry rows (`entryL1Ok`, cap `gc`), of the
frame components (cap `ac`) and of the rows `w` (`zAbsSum` of `tuRow`, cap `wc`). Every field
carries its table rows `tab a` next to its rows `w`, so that the guards read the rows formed for
`w` and the kernel forms them once. -/
def tableNodeOut (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) (tab : ℕ → TableRows)
    (ac gc wc : ℕ) : ℕ :=
  let sums := gramPsiSums D row0 row1
  let fields := (List.range D.nFields).map fun a ↦
    let psi := psiRows D.F a sums.1
    let t := tab a
    (psi, t, wRows q (tri psi) t)
  let rows := fields.map fun f ↦ (tuRow f.2.2, tvRow f.2.2 μ)
  let P := tablePairsPackedFrom rows (0, 0)
  let ok := zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 && sums.2 &&
    fields.all (fun f ↦ tableFieldOk f.1 f.2.1 f.2.2 μ) &&
    entryL1Ok q gc &&
    fields.all (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    rows.all (fun r ↦ Nat.ble (zAbsSum 128 4794 r.1) wc)
  Nat.add P.1 (Nat.shiftLeft (if ok then 1 else 0) (Nat.mul 128 P.2))

end NavierStokes.Nonuniqueness.Ball
