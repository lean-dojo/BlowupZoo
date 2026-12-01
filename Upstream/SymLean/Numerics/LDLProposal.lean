/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PackedSlots

/-!
# A proposal of an `LDLᵀ` factor for the dense check

## Motivation

The dense check `ldltCheck M L d s τ` certifies `M / 2 ^ s ⪰ τ I` from a factor `L`, `d` that it
does not compute. Where does the factor come from when the matrix `M` is itself the result of a
computation in Lean, so that no outside program has its entries?

## The idea

The factor is a proposal: the check tests it and trusts nothing about it. So a short program of
compiled code can compute it during elaboration. It runs the `LDLᵀ` elimination of
`M / 2 ^ s - τ' I` in fixed point with the scale `2 ^ s`, rounding every quotient down, and packs
the entries of `L` and of `d` into one natural number. The check is then run by the kernel with a
shift `τ` below `τ'`; the difference `τ' - τ` pays for the rounding.

## Main results

Definitions only (all sizes `n`, all scales `s`, all integer matrices; a definition proves
nothing).

* `ldltProposalArrays n s M τs`: the fixed-point factor of `M - τs I`, `τs` on the scale `2 ^ s`.
* `ldltProposal w n s M τs`: the same packed into slots of width `w`: `L i j` at slot
  `n i + j`, `d k` at slot `n² + k`, each plus `2 ^ (w - 1)`.
* `ldltFactor w x i j`, `ldltDiagonal w x k`: the entries of `L` and `d` read from a packed
  proposal `x`, in the form that `ldltCheck` takes.

## Relations

The check is `ldltCheck` with `quadForm_ge_of_ldltCheck` (`CAS/Numerics/MatrixPositivity.lean`),
and for a real matrix near `M / 2 ^ s`, `dotProduct_mulVec_ge_of_ldltCheck_center`
(`CenterLDL.lean`). The slots are `packSlots` and `signedSlot` (`CAS/Numerics/PackedSlots.lean`).
A certificate module evaluates `ldltProposal` with `computed_nat%`.

## What stays open

Nothing is proved about the proposal, by design: a wrong proposal can only make the check fail,
it cannot make it pass wrongly. Entries of `L` or `d` outside `[-2 ^ (w - 1), 2 ^ (w - 1))` are
stored wrongly (modulo `2 ^ w` above, as `-2 ^ (w - 1)` below), which also can only make the
check fail.
-/

@[expose] public section

namespace CAS.Numerics

/-- **A fixed-point `LDLᵀ` factor.** For an integer matrix `M` on the scale `2 ^ s` and a shift
`τs` on the same scale, the elimination of `M - τs I`: the unit lower triangular `L` and the
diagonal `d`, both on the scale `2 ^ s`, with every quotient rounded down. Rows and columns from
`n` on are not read. A pivot that is not positive is replaced by `1`, so that no
division by zero occurs; the check then decides. -/
def ldltProposalArrays (n s : ℕ) (M : ℕ → ℕ → ℤ) (τs : ℤ) : Array (Array ℤ) × Array ℤ := Id.run do
  let mut L : Array (Array ℤ) := Array.replicate n (Array.replicate n 0)
  let mut d : Array ℤ := Array.replicate n 0
  for j in [0:n] do
    let mut dj := M j j - τs
    for k in [0:j] do
      dj := dj - (L[j]!)[k]! * (L[j]!)[k]! * d[k]! / 2 ^ (2 * s)
    if dj ≤ 0 then
      dj := 1
    d := d.set! j dj
    L := L.modify j fun row ↦ row.set! j (2 ^ s)
    for i in [j + 1:n] do
      let mut x := M i j
      for k in [0:j] do
        x := x - (L[i]!)[k]! * (L[j]!)[k]! * d[k]! / 2 ^ (2 * s)
      L := L.modify i fun row ↦ row.set! j (x * 2 ^ s / dj)
  return (L, d)

/-- **The packed proposal of an `LDLᵀ` factor**: the entries of `ldltProposalArrays` in slots of
width `w`, `L i j` at slot `n i + j` and `d k` at slot `n² + k`, each plus the bias
`2 ^ (w - 1)`. -/
def ldltProposal (w n s : ℕ) (M : ℕ → ℕ → ℤ) (τs : ℤ) : ℕ :=
  let F := ldltProposalArrays n s M τs
  packSlots w (n * n + n) fun q ↦
    Int.toNat ((if q < n * n then (F.1[q / n]!)[q % n]! else F.2[q - n * n]!) + (slotBias w : ℤ)) %
      2 ^ w

/-- Entry `(i, j)` of the factor `L` of a packed proposal. -/
def ldltFactor (w : ℕ) {n : ℕ} (x : ℕ) (i j : Fin n) : ℤ := signedSlot w (n * i + j) x

/-- Entry `k` of the diagonal `d` of a packed proposal. -/
def ldltDiagonal (w : ℕ) {n : ℕ} (x : ℕ) (k : Fin n) : ℕ := Int.toNat (signedSlot w (n * n + k) x)

end CAS.Numerics
