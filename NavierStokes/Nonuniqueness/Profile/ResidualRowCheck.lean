/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualNodeFormula
public import NavierStokes.Nonuniqueness.Profile.Certificates.ResidualWeights
public import CAS.Numerics.PackedSlots

/-!
# The check of one `β` row of the residual rule

At a node the residual components are evaluated on pairs (`residualPair0/1/2`) from the node
variables: the stored sine and cosine of the `β` node and of the `θ` node in `64`-bit offset
words, and the factor values in the slots of the packed factor rows of the `β` row
(`residualNodeVars`). The weighted sum of their squares over the `613` nodes in `θ`
(`residualRowSum`) is compared with a stored bound (`residualRowCheck`). A passing check bounds
the weighted sum of the squared node formulas at the scaled variables by the stored bound
(`sum_quarterSinWeight_mul_sq_le_of_residualRowCheck`). The factor rows enter only as a function
of the factor index, so the check serves every candidate and every program for the rows.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CAS.Analysis Finset

/-- The node variables: `sin β`, `cos β` from the words `sb`, `cb`; `sin θ_n`, `cos θ_n` from
`st n`, `ct n` (offset `2 ^ 63`); the factor value `v - 4` from slot `n` of the factor row
`F (v - 4)` of width `w`. -/
def residualNodeVars (w sb cb : ℕ) (st ct F : ℕ → ℕ) (n v : ℕ) : ℕ × ℕ :=
  cond (Nat.beq v 0) (sb, 2 ^ 63) (cond (Nat.beq v 1) (cb, 2 ^ 63)
    (cond (Nat.beq v 2) (st n, 2 ^ 63) (cond (Nat.beq v 3) (ct n, 2 ^ 63)
      (slot w n (F (v - 4)), slotBias w))))

/-- The squared absolute value of a pair. -/
def pairSq (a : ℕ × ℕ) : ℕ := Nat.mul (pairAbs a) (pairAbs a)

/-- The weighted sum over the nodes `n < P` of the squared residual components on pairs. -/
def residualRowSum (P : ℕ) (weight : ℕ → ℕ) (x : ℕ → ℕ → ℕ × ℕ) : ℕ :=
  natSum P fun n ↦ Nat.mul (weight n) (Nat.add (Nat.add (pairSq (residualPair0 (x n)))
    (pairSq (residualPair1 (x n)))) (pairSq (residualPair2 (x n))))

/-- The check of one row: the weighted sum is at most `bound`. -/
def residualRowCheck (w sb cb : ℕ) (st ct F : ℕ → ℕ) (bound : ℕ) : Bool :=
  Nat.ble (residualRowSum 613 thetaWeight (residualNodeVars w sb cb st ct F)) bound

/-- The natural square of a signed pair equals the square of its integer difference after casting to
ℝ. -/
theorem cast_pairSq (a : ℕ × ℕ) : (pairSq a : ℝ) = ((pairValue a : ℤ) : ℝ) ^ 2 := by
  have h := cast_pairAbs a
  rw [pairSq, Nat.mul_eq, Nat.cast_mul]
  have h' : ((pairAbs a : ℕ) : ℝ) = |((pairValue a : ℤ) : ℝ)| := by exact_mod_cast h
  rw [h', ← sq, sq_abs]

/-- The node formulas at the scaled variables of a pair map. -/
noncomputable def scaledNodeVars (x : ℕ → ℕ × ℕ) (v : ℕ) : ℝ :=
  (pairValue (x v) : ℝ) / 2 ^ (if v < 4 then 62 else 244)

/-- The sum of the squared residual components at the scaled variables of a pair map. -/
noncomputable def residualNodeSquares (x : ℕ → ℕ × ℕ) : ℝ :=
  residualFormula0 (1 / 22) (1 / 484) (scaledNodeVars x) ^ 2 +
    residualFormula1 (1 / 22) (1 / 484) (scaledNodeVars x) ^ 2 +
    residualFormula2 (1 / 22) (1 / 484) (scaledNodeVars x) ^ 2

set_option exponentiation.threshold 1024 in
/-- The weighted integer residual-row sum equals the weighted real node-square sum multiplied by
`(968 * 2^674)^2`. -/
theorem residualRowSum_eq (P : ℕ) (weight : ℕ → ℕ) (x : ℕ → ℕ → ℕ × ℕ) :
    (residualRowSum P weight x : ℝ) =
      ∑ n ∈ range P, (weight n : ℝ) * ((968 * 2 ^ 674) ^ 2 * residualNodeSquares (x n)) := by
  rw [residualRowSum, natSum_eq_sum]
  push_cast
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add, cast_pairSq,
    pairValue_residualPair0, pairValue_residualPair1, pairValue_residualPair2]
  unfold residualNodeSquares scaledNodeVars
  ring

set_option exponentiation.threshold 1024 in
/-- A passing row check bounds the sine-weighted sum of the squared node formulas. -/
theorem sum_quarterSinWeight_mul_sq_le_of_residualRowCheck {w sb cb : ℕ} {st ct F : ℕ → ℕ}
    {bound : ℕ} (h : residualRowCheck w sb cb st ct F bound = true) :
    ∑ n : Fin (612 + 1), quarterSinWeight 612 n *
      residualNodeSquares (residualNodeVars w sb cb st ct F n) ≤
      (bound : ℝ) / (612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2) := by
  set x := residualNodeVars w sb cb st ct F
  set S : ℕ → ℝ := fun n ↦ residualNodeSquares (x n)
  have hS : ∀ n, 0 ≤ S n := fun n ↦ by simp only [S, residualNodeSquares]; positivity
  have hle : (residualRowSum 613 thetaWeight x : ℝ) ≤ bound := by
    exact_mod_cast Nat.le_of_ble_eq_true h
  rw [residualRowSum_eq] at hle
  have hK : (0 : ℝ) < 612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2 := by positivity
  rw [le_div_iff₀ hK]
  calc (∑ n : Fin (612 + 1), quarterSinWeight 612 n * S n) *
        (612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)
      ≤ ∑ n : Fin (612 + 1), (thetaWeight n : ℝ) / (612 * 2 ^ 100) * S n *
          (612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2) := by
        rw [sum_mul]
        exact sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (quarterSinWeight_le_thetaWeight n) (hS n)) hK.le
    _ = ∑ n ∈ range 613, (thetaWeight n : ℝ) * ((968 * 2 ^ 674) ^ 2 * S n) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun n ↦ (thetaWeight n : ℝ) * ((968 * 2 ^ 674) ^ 2 * S n))]
        refine sum_congr rfl fun n _ ↦ ?_
        field_simp
    _ ≤ bound := hle

/-- `residualRowCheck` with the 26 factor rows computed once, for compiled code: a compiled
call evaluates the factor function again at every node. -/
def residualRowCheckFast (w sb cb : ℕ) (st ct F : ℕ → ℕ) (bound : ℕ) : Bool :=
  let a := Array.ofFn (n := 26) fun t ↦ F t
  residualRowCheck w sb cb st ct (fun t ↦ if h : t < a.size then a[t] else F t) bound

/-- Compiled code evaluates `residualRowCheck` as `residualRowCheckFast`; proofs and kernel
checks are unchanged. -/
@[csimp] theorem residualRowCheck_eq_residualRowCheckFast :
    @residualRowCheck = @residualRowCheckFast := by
  funext w sb cb st ct F bound
  unfold residualRowCheckFast
  simp only [Array.size_ofFn, Array.getElem_ofFn, dite_eq_ite, ite_self]

end NavierStokes.SpectralProfile
