/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.GramNodes
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramBlocks

/-!
# Block literals of the even node sums

The node sums of the integer terms of `NavierStokes.Nonuniqueness.EvenResidual.GramNodes` over a
block of `n` nodes from `k0` are stored in one literal of `152` signed slots of `384` bits: for
every even field `a < 19` the sums of the eight terms `evNodeTerm s` (`V, P, X, EP, EX, Q, EQ, RP`).
The literal is computed during elaboration (`evGramBlockPack`); `evGramBlockCheck` compares every
slot with its node sum in the kernel, which proves `EvGramBlockSpec` (`evGramBlockSpec_of_check`).
With the `37` blocks of the odd kernel (`gramBlockLen`), block literals with `EvGramBlocksSpec` give
every node sum as the total `gramTotal` of the stored block sums (`sum_evNodeTerm_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The eight node terms of the field `a`: `V, P, X, EP, EX, Q, EQ, RP`. -/
def evNodeTerm (s i a : ℕ) : ℤ :=
  match s with
  | 0 => evNodeV i a
  | 1 => evNodeP i a
  | 2 => evNodeX i a
  | 3 => evNodeEP i a
  | 4 => evNodeEX i a
  | 5 => evNodeQ i a
  | 6 => evNodeEQ i a
  | _ => evNodeRP i a

/-- The stored sum of the term `s` of the field `a` in the block literal `lit`. -/
def evGramBlockS (lit s a : ℕ) : ℤ := signedSlot 384 (19 * s + a) lit

/-- The check of a block literal of `n` nodes from `k0`. -/
def evGramBlockCheck (lit k0 n : ℕ) : Bool :=
  (List.range 8).all fun s ↦ (List.range 19).all fun a ↦
    evGramBlockS lit s a == nodeSum n fun j ↦ evNodeTerm s (k0 + j) a

/-- The block literal of `n` nodes from `k0`, computed during elaboration. -/
def evGramBlockPack (k0 n : ℕ) : ℕ :=
  CAS.Numerics.natSum 8 fun s ↦ CAS.Numerics.natSum 19 fun a ↦
    Nat.shiftLeft ((nodeSum n fun j ↦ evNodeTerm s (k0 + j) a) + 2 ^ 383).toNat
      (384 * (19 * s + a))

/-- The block literal `lit` stores the node sums of the `n` nodes from `k0`. -/
def EvGramBlockSpec (lit k0 n : ℕ) : Prop :=
  ∀ s < 8, ∀ a < 19, evGramBlockS lit s a = nodeSum n fun j ↦ evNodeTerm s (k0 + j) a

/-- A passing block check identifies all eight signed term sums for each of the nineteen fields over
the requested consecutive node block, at slots `19*s+a` of width 384. -/
theorem evGramBlockSpec_of_check {lit k0 n : ℕ} (h : evGramBlockCheck lit k0 n = true) :
    EvGramBlockSpec lit k0 n := by
  simp only [evGramBlockCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact fun s hs a ha ↦ h s hs a ha

/-- The block literals `lits k` store the node sums of the `37` blocks. -/
def EvGramBlocksSpec (lits : ℕ → ℕ) : Prop :=
  ∀ k < 37, EvGramBlockSpec (lits k) (50 * k) (gramBlockLen k)

/-- **The node sums of the even kernel** from the stored block sums. -/
theorem sum_evNodeTerm_eq {lits : ℕ → ℕ} (h : EvGramBlocksSpec lits) {s a : ℕ} (hs : s < 8)
    (ha : a < 19) :
    ∑ i : Fin 1807, evNodeTerm s i a = gramTotal lits fun l ↦ evGramBlockS l s a := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ evNodeTerm s i a), sum_range_eq_blocks, gramTotal,
    nodeSum_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Finset.mem_range.mp hk) s hs a ha]

end NavierStokes.Nonuniqueness.EvenResidual
