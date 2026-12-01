/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramBlocks
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramNodes

/-!
# Block literals of the exact node sums of a family

For a family with the checked pairings of every node (`ℛ : ResidualNodes 𝒟`), as in
`NavierStokes.Nonuniqueness.Determinant.ResidualGramBlocks`: the node sums of the integer terms over
a block of `n` nodes from `k0` are stored in one literal of `1700` signed slots of `384` bits,
computed during elaboration (`gramBlockPack ℛ`); `gramBlockCheck ℛ` compares every slot with its
node sum in the kernel, which proves `GramBlockSpec ℛ` (`gramBlockSpec_of_check`). Block literals of
the `37` blocks with `GramBlocksSpec ℛ` give every node sum as the total of the stored block sums
(`sum_nodeV_eq` to `sum_nodeRP_eq`). The block layout and the rational checks of centers and radii
are those of the route.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics

variable {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟)

/-- The defect-ratio term `ρ_i h_i |p_i(a, a)|`. -/
def nodeRP (i a : ℕ) : ℤ :=
  (defRatio i : ℤ) * nodeH i * |pairWord (325 + a * (a + 1) / 2 + a) (ℛ.nodeLit i)|

/-- The check of the pair `a ≤ b` in the block of `n` nodes from `k0`. -/
def gramPairOk (lit k0 n a b : ℕ) : Bool :=
  gramBlockV lit a b == nodeSum n (fun j ↦ nodeV ℛ (k0 + j) a b) &&
  gramBlockP lit a b == nodeSum n (fun j ↦ nodeP ℛ (k0 + j) a b) &&
  gramBlockX lit a b == nodeSum n (fun j ↦ nodeX ℛ (k0 + j) a b) &&
  gramBlockEP lit a b == nodeSum n (fun j ↦ nodeEP ℛ (k0 + j) a b) &&
  gramBlockEX lit a b == nodeSum n (fun j ↦ nodeEX ℛ (k0 + j) a b)

/-- The check of the sums of the field `a` in the block of `n` nodes from `k0`. -/
def gramDiagOk (lit k0 n a : ℕ) : Bool :=
  gramBlockQ lit a == nodeSum n (fun j ↦ nodeQ ℛ (k0 + j) a) &&
  gramBlockEQ lit a == nodeSum n (fun j ↦ nodeEQ ℛ (k0 + j) a) &&
  gramBlockRP lit a == nodeSum n (fun j ↦ nodeRP ℛ (k0 + j) a)

/-- The check of a block literal. -/
def gramBlockCheck (lit k0 n : ℕ) : Bool :=
  (List.range 25).all (fun b ↦ (List.range (b + 1)).all fun a ↦ gramPairOk ℛ lit k0 n a b) &&
    (List.range 25).all fun a ↦ gramDiagOk ℛ lit k0 n a

/-- The block literal of `n` nodes from `k0`, computed during elaboration. -/
def gramBlockPack (k0 n : ℕ) : ℕ :=
  let enc : ℤ → ℕ := fun x ↦ (x + 2 ^ 383).toNat
  let pairs : (ℕ → ℕ → ℕ → ℤ) → ℕ → ℕ := fun f o ↦ natSum 25 fun b ↦ natSum (b + 1) fun a ↦
    Nat.shiftLeft (enc (nodeSum n fun j ↦ f (k0 + j) a b)) (384 * (o + pairSlot a b))
  let diag : (ℕ → ℕ → ℤ) → ℕ → ℕ := fun f o ↦ natSum 25 fun a ↦
    Nat.shiftLeft (enc (nodeSum n fun j ↦ f (k0 + j) a)) (384 * (o + a))
  pairs (nodeV ℛ) 0 + pairs (nodeP ℛ) 325 + pairs (nodeX ℛ) 650 + pairs (nodeEP ℛ) 975 + pairs
      (nodeEX ℛ) 1300 +
    diag (nodeQ ℛ) 1625 + diag (nodeEQ ℛ) 1650 + diag (nodeRP ℛ) 1675

/-- The block literal `lit` stores the node sums of the `n` nodes from `k0`. -/
def GramBlockSpec (lit k0 n : ℕ) : Prop :=
  (∀ a b, a ≤ b → b < 25 →
    gramBlockV lit a b = nodeSum n (fun j ↦ nodeV ℛ (k0 + j) a b) ∧
    gramBlockP lit a b = nodeSum n (fun j ↦ nodeP ℛ (k0 + j) a b) ∧
    gramBlockX lit a b = nodeSum n (fun j ↦ nodeX ℛ (k0 + j) a b) ∧
    gramBlockEP lit a b = nodeSum n (fun j ↦ nodeEP ℛ (k0 + j) a b) ∧
    gramBlockEX lit a b = nodeSum n (fun j ↦ nodeEX ℛ (k0 + j) a b)) ∧
  ∀ a < 25, gramBlockQ lit a = nodeSum n (fun j ↦ nodeQ ℛ (k0 + j) a) ∧
    gramBlockEQ lit a = nodeSum n (fun j ↦ nodeEQ ℛ (k0 + j) a) ∧
    gramBlockRP lit a = nodeSum n (fun j ↦ nodeRP ℛ (k0 + j) a)

/-- A passing block check gives the specification of the block literal. -/
theorem gramBlockSpec_of_check {lit k0 n : ℕ} (h : gramBlockCheck ℛ lit k0 n = true) :
    GramBlockSpec ℛ lit k0 n := by
  simp only [gramBlockCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨fun a b hab hb ↦ ?_, fun a ha ↦ ?_⟩
  · have := h.1 b hb a (by omega)
    simp only [gramPairOk, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  · have := h.2 a ha
    simp only [gramDiagOk, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

/-! ### The blocks of the `1807` nodes -/

/-- The block literals `lits k` store the node sums of the blocks. -/
def GramBlocksSpec (lits : ℕ → ℕ) : Prop :=
  ∀ k < 37, GramBlockSpec ℛ (lits k) (50 * k) (gramBlockLen k)

/-- A node sum is the total of the stored block sums when every block sum is checked. -/
private theorem total_eq {lits : ℕ → ℕ} {g : ℕ → ℤ} {f : ℕ → ℕ → ℤ}
    (h : ∀ k < 37, g (lits k) = nodeSum (gramBlockLen k) fun j ↦ f (50 * k + j) 0) :
    ∑ i : Fin 1807, f i 0 = gramTotal lits g := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i 0), sum_range_eq_blocks, gramTotal,
    nodeSum_eq_sum]
  exact Finset.sum_congr rfl fun k hk ↦ (h k (Finset.mem_range.mp hk)).symm

/-- The node sum of the velocity terms is the total of the stored block sums. -/
theorem sum_nodeV_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 25) : ∑ i : Fin 1807, nodeV ℛ i a b = gramTotal lits fun l ↦ gramBlockV l a b :=
  total_eq (f := fun i _ ↦ nodeV ℛ i a b) fun k hk ↦ ((h k hk).1 a b hab hb).1

/-- The node sum of the pressure terms is the total of the stored block sums. -/
theorem sum_nodeP_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 25) : ∑ i : Fin 1807, nodeP ℛ i a b = gramTotal lits fun l ↦ gramBlockP l a b :=
  total_eq (f := fun i _ ↦ nodeP ℛ i a b) fun k hk ↦ ((h k hk).1 a b hab hb).2.1

/-- The node sum of the mixed terms is the total of the stored block sums. -/
theorem sum_nodeX_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 25) : ∑ i : Fin 1807, nodeX ℛ i a b = gramTotal lits fun l ↦ gramBlockX l a b :=
  total_eq (f := fun i _ ↦ nodeX ℛ i a b) fun k hk ↦ ((h k hk).1 a b hab hb).2.2.1

/-- The node sum of the pressure error terms is the total of the stored block sums. -/
theorem sum_nodeEP_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 25) : ∑ i : Fin 1807, nodeEP ℛ i a b = gramTotal lits fun l ↦ gramBlockEP l a b :=
  total_eq (f := fun i _ ↦ nodeEP ℛ i a b) fun k hk ↦ ((h k hk).1 a b hab hb).2.2.2.1

/-- The node sum of the mixed error terms is the total of the stored block sums. -/
theorem sum_nodeEX_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a b : ℕ} (hab : a ≤ b)
    (hb : b < 25) : ∑ i : Fin 1807, nodeEX ℛ i a b = gramTotal lits fun l ↦ gramBlockEX l a b :=
  total_eq (f := fun i _ ↦ nodeEX ℛ i a b) fun k hk ↦ ((h k hk).1 a b hab hb).2.2.2.2

/-- The node sum of the defect terms is the total of the stored block sums. -/
theorem sum_nodeQ_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a : ℕ} (ha : a < 25) :
    ∑ i : Fin 1807, nodeQ ℛ i a = gramTotal lits fun l ↦ gramBlockQ l a :=
  total_eq (f := fun i _ ↦ nodeQ ℛ i a) fun k hk ↦ ((h k hk).2 a ha).1

/-- The node sum of the defect error terms is the total of the stored block sums. -/
theorem sum_nodeEQ_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a : ℕ} (ha : a < 25) :
    ∑ i : Fin 1807, nodeEQ ℛ i a = gramTotal lits fun l ↦ gramBlockEQ l a :=
  total_eq (f := fun i _ ↦ nodeEQ ℛ i a) fun k hk ↦ ((h k hk).2 a ha).2.1

/-- The node sum of the defect-ratio terms is the total of the stored block sums. -/
theorem sum_nodeRP_eq {lits : ℕ → ℕ} (h : GramBlocksSpec ℛ lits) {a : ℕ} (ha : a < 25) :
    ∑ i : Fin 1807, nodeRP ℛ i a = gramTotal lits fun l ↦ gramBlockRP l a :=
  total_eq (f := fun i _ ↦ nodeRP ℛ i a) fun k hk ↦ ((h k hk).2 a ha).2.2

end NavierStokes.Nonuniqueness.Shifted
