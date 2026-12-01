/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel

/-!
# The pairings of the fields `Q ψ̄_a` with a second family of fields at a node

The cross kernel pairs the rows `w_a` of the fields `Q ψ̄_a` (against the zero table, so
`w_a ≈ √(2π) σ⁻¹ Q ψ̄_a`) with the rows `w'_b` of a second family given by its table rows only
(zero frame components, so `w'_b ≈ -√(2π) φ_b`), for all pairs `(a, b)`: one product
`tablePairSlots (tuRow w_a) (tvRow w'_b μ)` per pair, as in the table kernel, so the pair `(a, b)`
approximates `-2π ∫₀^π ⟪σ⁻¹ Q ψ̄_a, φ_b⟫ sin θ dθ`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The table of zeros. -/
def zeroTable : TableRows := ⟨0, 0, 0, 0, 0, 0⟩

/-- The pairings of every row `U` of `us` with every row `V` of `vs` after the state
`(packed, next free slot)`, in the order `(0, 0), (0, 1), …, (1, 0), …`. -/
def crossPairsPackedFrom (vs : List ℤ) : List ℤ → ℕ × ℕ → ℕ × ℕ
  | [], st => st
  | U :: us, st => crossPairsPackedFrom vs us (vs.foldl (fun (st' : ℕ × ℕ) V ↦
      (Nat.add st'.1 (tablePairSlots U V st'.2), Nat.add st'.2 2)) st)

/-- The guards of a field of the second family: its table rows fit `61` bits, its rows `w` `56`
and its rows `g` `58`. -/
def crossFieldOk (t : TableRows) (w : Six) (μ : ℤ) : Bool :=
  zGuard 128 601 61 t.r0c && zGuard 128 601 61 t.r0s && zGuard 128 601 61 t.r1c &&
    zGuard 128 601 61 t.r1s && zGuard 128 601 61 t.r2c && zGuard 128 601 61 t.r2s &&
    zGuard 128 799 56 w.r0 && zGuard 128 799 56 w.r1 && zGuard 128 799 56 w.r2 &&
    zGuard 128 799 56 w.r3 && zGuard 128 799 56 w.r4 && zGuard 128 799 56 w.r5 &&
    zGuard 128 799 58 (tgRow w.r0 μ) && zGuard 128 799 58 (tgRow w.r1 μ) &&
    zGuard 128 799 58 (tgRow w.r2 μ) && zGuard 128 799 58 (tgRow w.r3 μ) &&
    zGuard 128 799 58 (tgRow w.r4 μ) && zGuard 128 799 58 (tgRow w.r5 μ)

/-- The output of the cross kernel at a node: the pairings `(rational part, part multiplying
π / 2)` of every field `a < D.nFields` with every field `b < nPhi` of the second family (rows
`phi b`), two slots of width `128` per pair in the order of `crossPairsPackedFrom`, plus
`2 ^ 127`; one slot above them `1` if every guard passes: the guards of the table kernel for the
fields of `D` against the zero table, `crossFieldOk` for the second family, and the caps `ac`, `gc`,
`wc` (frame components, entry rows, rows `w` of both families). The fields of the second family
carry their table rows `phi b` next to their rows `w`, so that the guards read the rows formed for
`w` and the kernel forms them once. -/
def crossNodeOut (D : GramData) (q : Six) (μ : ℤ) (row0 row1 : ℕ) (phi : ℕ → TableRows)
    (nPhi : ℕ) (ac gc wc : ℕ) : ℕ :=
  let sums := gramPsiSums D row0 row1
  let fields := (List.range D.nFields).map fun a ↦
    let psi := psiRows D.F a sums.1
    (psi, wRows q (tri psi) zeroTable)
  let others := (List.range nPhi).map fun b ↦
    let t := phi b
    (t, wRows q (fun _ ↦ 0) t)
  let P := crossPairsPackedFrom (others.map fun o ↦ tvRow o.2 μ) (fields.map fun f ↦ tuRow f.2)
    (0, 0)
  let ok := zGuard 128 601 56 q.r0 && zGuard 128 601 56 q.r1 && zGuard 128 601 56 q.r2 &&
    zGuard 128 601 56 q.r3 && zGuard 128 601 56 q.r4 && zGuard 128 601 56 q.r5 && sums.2 &&
    fields.all (fun f ↦ tableFieldOk f.1 zeroTable f.2 μ) &&
    others.all (fun o ↦ crossFieldOk o.1 o.2 μ) &&
    entryL1Ok q gc &&
    fields.all (fun f ↦ Nat.ble (zAbsSum 128 597 (uRow (tri f.1))) ac) &&
    fields.all (fun f ↦ Nat.ble (zAbsSum 128 4794 (tuRow f.2)) wc) &&
    others.all (fun o ↦ Nat.ble (zAbsSum 128 4794 (tuRow o.2)) wc)
  Nat.add P.1 (Nat.shiftLeft (if ok then 1 else 0) (Nat.mul 128 P.2))

end NavierStokes.Nonuniqueness.Ball
