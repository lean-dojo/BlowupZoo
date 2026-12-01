/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualGramRatio

/-!
# Block literals of the exact node sums

The node sums of the integer node terms over a block of `n` nodes from `k0` are stored in one
literal of `1700` signed slots, read by `gramBlockV` to `gramBlockRP` (the literals of a family of
fields are `Shifted.gramBlockPack`, checked by `Shifted.gramBlockCheck`); a sum over the `1807`
nodes is the sum of the `37` block sums of `gramBlockLen` nodes (`sum_range_eq_blocks`,
`gramTotal`). From the totals, `gramEntryOk` and
`defEntryOk` check the enclosures of the Gram and defect sums against centers rounded from
`piLower` (`gramCenterOf`, `defCenterOf`, packed by `gramCenterPack` and `defCenterPack`), and
`defAbsOk` the bound of the absolute defect sums.
-/

@[expose] public section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The slot of the pair `a ≤ b`. -/
def pairSlot (a b : ℕ) : ℕ := b * (b + 1) / 2 + a

/-- The stored sum of the velocity terms `Shifted.nodeV` of the pair `a ≤ b` in the block literal
`lit`. -/
def gramBlockV (lit a b : ℕ) : ℤ := signedSlot 384 (pairSlot a b) lit

/-- The stored sum of `Shifted.nodeP`. -/
def gramBlockP (lit a b : ℕ) : ℤ := signedSlot 384 (325 + pairSlot a b) lit

/-- The stored sum of `Shifted.nodeX`. -/
def gramBlockX (lit a b : ℕ) : ℤ := signedSlot 384 (650 + pairSlot a b) lit

/-- The stored sum of `Shifted.nodeEP`. -/
def gramBlockEP (lit a b : ℕ) : ℤ := signedSlot 384 (975 + pairSlot a b) lit

/-- The stored sum of `Shifted.nodeEX`. -/
def gramBlockEX (lit a b : ℕ) : ℤ := signedSlot 384 (1300 + pairSlot a b) lit

/-- The stored sum of `Shifted.nodeQ` of the field `a`. -/
def gramBlockQ (lit a : ℕ) : ℤ := signedSlot 384 (1625 + a) lit

/-- The stored sum of `Shifted.nodeEQ` of the field `a`. -/
def gramBlockEQ (lit a : ℕ) : ℤ := signedSlot 384 (1650 + a) lit

/-- The stored sum of `Shifted.nodeRP` of the field `a`. -/
def gramBlockRP (lit a : ℕ) : ℤ := signedSlot 384 (1675 + a) lit

/-! ### The blocks of the `1807` nodes -/

/-- The number of nodes of the block `k`: `50`, and `7` in the last block `36`. -/
def gramBlockLen (k : ℕ) : ℕ := if k < 36 then 50 else 7

/-- A sum over `50 n` nodes is the sum of the sums over the `n` blocks of `50` nodes. -/
private theorem sum_range_mul_fifty (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (50 * n), f i =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range 50, f (50 * k + j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun k ↦ ∑ j ∈ Finset.range 50, f (50 * k + j)) n]

/-- A sum over the `1807` nodes is the sum of the block sums. -/
theorem sum_range_eq_blocks (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 1807, f i =
      ∑ k ∈ Finset.range 37, nodeSum (gramBlockLen k) (fun j ↦ f (50 * k + j)) := by
  rw [show 1807 = 50 * 36 + 7 by norm_num, Finset.sum_range_add, sum_range_mul_fifty,
    Finset.sum_range_succ (n := 36)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gramBlockLen, ite_eq_left (Finset.mem_range.mp hk), nodeSum_eq_sum]
  · rw [gramBlockLen, ite_eq_right (by norm_num), nodeSum_eq_sum]

/-- The total of a stored sum over the `37` blocks `lits k`. -/
def gramTotal (lits : ℕ → ℕ) (f : ℕ → ℤ) : ℤ := nodeSum 37 fun k ↦ f (lits k)

/-! ### The entry checks -/

/-- The coefficient `(V + P / 2^124) / (4 · 1806)` of `π` in a Gram sum. -/
def gramCoefA (V P : ℤ) : ℚ :=
  ((V : ℚ) * ((2 ^ 124 : ℕ) : ℚ) + P) / ((4 * 1806 * 2 ^ 124 : ℕ) : ℚ)

/-- The constant term `X / (2 · 1806 · 2^100)` of a Gram sum. -/
def gramCoefB (X : ℤ) : ℚ := (X : ℚ) / ((2 * 1806 * 2 ^ 100 : ℕ) : ℚ)

/-- The error bound of a Gram sum, with `π ≤ piUpper`. -/
def gramEntryErr (EP EX : ℤ) : ℚ :=
  piUpper * ((2 ^ 63 + 1 : ℕ) * (EP : ℚ) / ((4 * 1806 * 2 ^ 124 : ℕ) : ℚ)) +
    (EX : ℚ) / ((2 * 1806 * 2 ^ 100 : ℕ) : ℚ)

/-- The center `2^80 (piLower A - B) / 2^136` of a Gram sum, rounded. -/
def gramCenterOf (V P X : ℤ) : ℤ :=
  round ((piLower * gramCoefA V P - gramCoefB X) / ((2 ^ 56 : ℕ) : ℚ))

/-- The Gram sum with totals `V, P, X, EP, EX` is within `r / 2^80` of `c / 2^80`. -/
def gramEntryOk (V P X EP EX c r : ℤ) : Bool :=
  decide (|piLower * gramCoefA V P - gramCoefB X - c * ((2 ^ 56 : ℕ) : ℚ)| +
    (piUpper - piLower) * |gramCoefA V P| + gramEntryErr EP EX ≤ r * ((2 ^ 56 : ℕ) : ℚ))

/-- The coefficient `P / (4 · 1806 · 2^124)` of `π` in a defect sum. -/
def defCoefA (P : ℤ) : ℚ := (P : ℚ) / ((4 * 1806 * 2 ^ 124 : ℕ) : ℚ)

/-- The coefficient `4 · 1806 · Q / (2 D²)` of `1 / π` in a defect sum, `D = 2 · 1806 · 2^100`. -/
def defCoefB (Q : ℤ) : ℚ := 4 * 1806 * (Q : ℚ) / ((2 * (2 * 1806 * 2 ^ 100) ^ 2 : ℕ) : ℚ)

/-- The error bound of a defect sum, with `piLower ≤ π ≤ piUpper`. -/
def defErr (EP EQ : ℤ) : ℚ :=
  piUpper * ((2 ^ 63 + 1 : ℕ) * (EP : ℚ) / ((4 * 1806 * 2 ^ 124 : ℕ) : ℚ)) +
    4 * 1806 / piLower * ((EQ : ℚ) / ((2 * (2 * 1806 * 2 ^ 100) ^ 2 : ℕ) : ℚ))

/-- The center `2^80 (piLower A - B / piLower) / 2^136` of a defect sum, rounded. -/
def defCenterOf (P Q : ℤ) : ℤ :=
  round ((piLower * defCoefA P - defCoefB Q / piLower) / ((2 ^ 56 : ℕ) : ℚ))

/-- The defect sum with totals `P, Q, EP, EQ` is within `r / 2^80` of `c / 2^80`. -/
def defEntryOk (P Q EP EQ c r : ℤ) : Bool :=
  decide (|piLower * defCoefA P - defCoefB Q / piLower - c * ((2 ^ 56 : ℕ) : ℚ)| +
    (piUpper - piLower) * |defCoefA P| + |defCoefB Q| * (1 / piLower - 1 / piUpper) + defErr EP EQ ≤
      r * ((2 ^ 56 : ℕ) : ℚ))

/-- The bound `2^80 piUpper RP / (4 · 1806 · 2^206)` of an absolute defect sum, rounded up. -/
def defAbsOf (RP : ℤ) : ℤ :=
  ⌈piUpper * (RP : ℚ) / ((4 * 1806 * 2 ^ 206 : ℕ) : ℚ) * ((2 ^ 80 : ℕ) : ℚ)⌉

/-- The absolute defect sum with total `RP` is at most `u / 2^80`. -/
def defAbsOk (RP u : ℤ) : Bool :=
  decide (piUpper * (RP : ℚ) / ((4 * 1806 * 2 ^ 206 : ℕ) : ℚ) ≤ u / ((2 ^ 80 : ℕ) : ℚ))

/-- The Gram centers of the pairs `a ≤ b < 25` from the blocks `lits k`, in slots of `128`
bits, for `nat_literal%`. -/
def gramCenterPack (lits : ℕ → ℕ) : ℕ :=
  natSum 25 fun b ↦ natSum (b + 1) fun a ↦ Nat.shiftLeft
    ((gramCenterOf (gramTotal lits fun l ↦ gramBlockV l a b)
      (gramTotal lits fun l ↦ gramBlockP l a b) (gramTotal lits fun l ↦ gramBlockX l a b) +
        2 ^ 127).toNat) (128 * pairSlot a b)

/-- The defect centers and the absolute defect bounds of the fields `a < 25`, in slots of `128`
bits (`a` and `25 + a`), for `nat_literal%`. -/
def defCenterPack (lits : ℕ → ℕ) : ℕ :=
  natSum 25 fun a ↦
    Nat.shiftLeft ((defCenterOf (gramTotal lits fun l ↦ gramBlockP l a a)
      (gramTotal lits fun l ↦ gramBlockQ l a) + 2 ^ 127).toNat) (128 * a) +
    Nat.shiftLeft ((defAbsOf (gramTotal lits fun l ↦ gramBlockRP l a) + 2 ^ 127).toNat)
      (128 * (25 + a))

end NavierStokes.Nonuniqueness.Determinant
