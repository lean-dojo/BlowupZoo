/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionNodes
public import CAS.Analysis.SpecialFunctions.Trigonometric.CosineQuadrature
public import CAS.Numerics.MatrixPositivity

/-!
# The check of one `β` row of the interaction rule

At a node the program reads the ten transported values of every field from the slots of packed
factor rows (offset `B = 2^(w-1)`), forms the ten nonzero reduced coefficients of each field with
the offset `β = 2^(w+128)` (`reducedEntry`, natural numbers with a truncated subtraction that never
truncates), and the two `4 × 4` Gram matrices of the transporting values and of the reduced
coefficients as pairs, from sums of products of the offset numbers and the identity
`∑ (X - β)(Y - β) = ∑ XY + mβ² - β ∑ (X + Y)`; the node value is the trace of their product
(`interactionNodePair`, compiled as `interactionNodePairFast`). Every product of the Gram sums is
one product of natural numbers. The weighted sum over the nodes in `θ` times `cos² β` is compared
with a stored bound (`interactionRowCheck`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics PDE.Analysis Finset

/-! ### The reduced entries on offset numbers -/

/-- The reduced coefficient number `e` of a field with offset values `U` (offset `B`), at offset
`β`: the entries `(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2), (2,3)` of the
reduced coefficients plus `β` (the entries `(0,3)` and `(1,3)` vanish). -/
def reducedEntry (B β p01 p00 t2 : ℕ) (U : ℕ → ℕ) (e : ℕ) : ℕ :=
  cond (Nat.beq e 0) (Nat.sub (p01 * U 3 + p00 * B + β) (p00 * U 0 + p01 * B))
  (cond (Nat.beq e 1) (Nat.sub (Nat.shiftLeft (U 6) 124 + β) (Nat.shiftLeft (U 1) 124))
  (cond (Nat.beq e 2) (Nat.sub (Nat.shiftLeft B 124 + β) (Nat.shiftLeft (U 2) 124))
  (cond (Nat.beq e 3) (Nat.sub (p01 * U 4 + p00 * B + β) (p00 * U 1 + p01 * B))
  (cond (Nat.beq e 4) (Nat.sub (Nat.shiftLeft (U 7 + U 0) 124 + β) (Nat.shiftLeft B 125))
  (cond (Nat.beq e 5) (Nat.sub (Nat.shiftLeft (t2 * B) 62 + β) (Nat.shiftLeft (t2 * U 9) 62))
  (cond (Nat.beq e 6) (Nat.sub (p01 * U 5 + p00 * B + β) (p00 * U 2 + p01 * B))
  (cond (Nat.beq e 7) (Nat.sub (Nat.shiftLeft (U 8) 124 + β) (Nat.shiftLeft B 124))
  (cond (Nat.beq e 8) (Nat.sub (Nat.shiftLeft (U 0) 124 + β) (Nat.shiftLeft B 124))
    (Nat.sub (Nat.shiftLeft (t2 * U 1) 62 + β) (Nat.shiftLeft (t2 * B) 62))))))))))

/-! ### The node program -/

/-- The index of the transported value that is the transporting value `v`. -/
def transportIndex (v : ℕ) : ℕ := cond (Nat.beq v 3) 9 v

/-- The trace `∑_v ∑_w S_{vw} T_{vw}` as a pair, from the offset values `U i k` (offset `B`) and
the offset reduced entries `X j e` (offset `β`): `S` the Gram matrix of the transporting values,
`T` that of the reduced coefficients. -/
def interactionTracePair (n B β : ℕ) (U X : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  let SA := fun v ↦ natSum n fun i ↦ U i (transportIndex v)
  let SX := fun e ↦ natSum n fun j ↦ X j e
  let S := fun v w ↦ (Nat.add (natSum n fun i ↦ Nat.mul (U i (transportIndex v))
    (U i (transportIndex w))) (Nat.mul n (Nat.mul B B)), Nat.mul B (Nat.add (SA v) (SA w)))
  let T1 := fun e f ↦ (Nat.add (natSum n fun j ↦ Nat.mul (X j e) (X j f))
    (Nat.mul n (Nat.mul β β)), Nat.mul β (Nat.add (SX e) (SX f)))
  let T3 := fun e₁ f₁ e₂ f₂ e₃ f₃ ↦ pairAdd (pairAdd (T1 e₁ f₁) (T1 e₂ f₂)) (T1 e₃ f₃)
  let d := pairAdd (pairAdd (pairMul (S 0 0) (T3 0 0 3 3 6 6)) (pairMul (S 1 1) (T3 1 1 4 4 7 7)))
    (pairAdd (pairMul (S 2 2) (T3 2 2 5 5 8 8)) (pairMul (S 3 3) (T1 9 9)))
  let o := pairAdd (pairAdd (pairMul (S 0 1) (T3 0 1 3 4 6 7)) (pairMul (S 0 2) (T3 0 2 3 5 6 8)))
    (pairAdd (pairAdd (pairMul (S 0 3) (T1 6 9)) (pairMul (S 1 2) (T3 1 2 4 5 7 8)))
      (pairAdd (pairMul (S 1 3) (T1 7 9)) (pairMul (S 2 3) (T1 8 9))))
  pairAdd d (pairAdd o o)

/-- The node program: the trace with the reduced entries of `reducedEntry`. -/
def interactionNodePair (n B β p01 p00 t2 : ℕ) (U : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  interactionTracePair n B β U fun j e ↦ reducedEntry B β p01 p00 t2 (U j) e

/-- The node program with the reduced entries read from an array where it has them. -/
@[noinline] def interactionNodeWithEntries (n B β : ℕ) (U X : ℕ → ℕ → ℕ) (Xa : Array ℕ) :
    ℕ × ℕ :=
  interactionTracePair n B β U fun j e ↦ if j < n ∧ e < 10 then Xa.getD (10 * j + e) 0 else X j e

/-- The node program with the values read from an array where it has them, the reduced entries
computed once into an array. -/
@[noinline] def interactionNodeWithValues (n B β p01 p00 t2 : ℕ) (U : ℕ → ℕ → ℕ)
    (Ua : Array ℕ) : ℕ × ℕ :=
  interactionNodeWithEntries n B β
    (fun j k ↦ if j < n ∧ k < 10 then Ua.getD (10 * j + k) 0 else U j k)
    (fun j e ↦ reducedEntry B β p01 p00 t2
      (fun k ↦ if j < n ∧ k < 10 then Ua.getD (10 * j + k) 0 else U j k) e)
    (Array.ofFn (n := 10 * n) fun i ↦ reducedEntry B β p01 p00 t2
      (fun k ↦ if i / 10 < n ∧ k < 10 then Ua.getD (10 * (i / 10) + k) 0 else U (i / 10) k)
      (i % 10))

/-- The node program with the values and the reduced entries computed once into arrays
(compiled evaluation). -/
def interactionNodePairFast (n B β p01 p00 t2 : ℕ) (U : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  interactionNodeWithValues n B β p01 p00 t2 U
    (Array.ofFn (n := 10 * n) fun i ↦ U (i / 10) (i % 10))

private theorem getD_ofFn_ten {n : ℕ} (f : ℕ → ℕ → ℕ) {j k : ℕ} (h : j < n ∧ k < 10) :
    (Array.ofFn (n := 10 * n) fun i ↦ f (i / 10) (i % 10)).getD (10 * j + k) 0 = f j k := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  have hi : 10 * j + k < 10 * n := by omega
  simp only [hi, ↓reduceDIte, Option.getD_some]
  rw [show (10 * j + k) / 10 = j by omega, show (10 * j + k) % 10 = k by omega]

/-- The array-based interaction node-pair program equals the original program, enabling its compiled
implementation. -/
@[csimp] theorem interactionNodePair_eq_fast :
    @interactionNodePair = @interactionNodePairFast := by
  funext n B β p01 p00 t2 U
  unfold interactionNodePair interactionNodePairFast interactionNodeWithValues
    interactionNodeWithEntries
  have hU : ∀ j, (fun k ↦ if j < n ∧ k < 10 then
      (Array.ofFn (n := 10 * n) fun i ↦ U (i / 10) (i % 10)).getD (10 * j + k) 0
      else U j k) = U j := by
    intro j
    funext k
    split_ifs with h
    · exact getD_ofFn_ten U h
    · rfl
  simp only [hU]
  congr 1
  · funext j k
    split_ifs with h
    · rw [getD_ofFn_ten U h]
    · rfl
  · funext j e
    split_ifs with h
    · rw [getD_ofFn_ten (fun j e ↦ reducedEntry B β p01 p00 t2 (U j) e) h]
    · rfl

/-! ### The row check -/

/-- The weighted sum over the nodes `b₀ ≤ b < b₀ + cnt` of the absolute node values of one `β`
row, from the words `sb`, `cb` of `sin β` and `cos β`, the words `ct b` of `cos θ_b` (offset
`2^63`) and the factor rows `F j k` with slots of width `w`. -/
def interactionRowSum (n w sb cb : ℕ) (ct weight : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (b₀ cnt : ℕ) : ℕ :=
  natSum cnt fun i ↦ Nat.mul (weight (b₀ + i)) (pairAbs (interactionNodePair n (slotBias w)
    (2 ^ (w + 128)) (Nat.mul (Nat.sub sb (2 ^ 63)) (Nat.sub cb (2 ^ 63)))
    (Nat.mul (Nat.sub sb (2 ^ 63)) (Nat.sub sb (2 ^ 63))) (Nat.sub (ct (b₀ + i)) (2 ^ 63))
    (fun j k ↦ slot w (b₀ + i) (F j k))))

/-- The check of the nodes `b₀ ≤ b < b₀ + cnt` of one row: the words are those of numbers in
`[0, 1]` and `cos² β` times the weighted sum is at most `bound`. -/
def interactionRowCheck (n w sb cb : ℕ) (ct weight : ℕ → ℕ) (F : ℕ → ℕ → ℕ)
    (b₀ cnt bound : ℕ) : Bool :=
  Nat.ble (2 ^ 63) sb && Nat.blt sb (2 ^ 64) && Nat.ble (2 ^ 63) cb && Nat.blt cb (2 ^ 64) &&
    natAll cnt (fun i ↦ Nat.ble (2 ^ 63) (ct (b₀ + i)) && Nat.blt (ct (b₀ + i)) (2 ^ 64)) &&
    Nat.ble (Nat.mul (Nat.mul (Nat.sub cb (2 ^ 63)) (Nat.sub cb (2 ^ 63)))
      (interactionRowSum n w sb cb ct weight F b₀ cnt)) bound

end NavierStokes.Nonuniqueness.FiniteRank
