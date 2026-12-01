/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualRowCheck

/-!
# The check of one `β` row for any rule in `θ`

## Motivation

Level 8 checks one row of its residual rule by a weighted sum over the 613 nodes in `θ`, with
its stored weights. What does a passing check give for a rule with `P + 1` nodes and any table
of weight bounds?

## The idea

The weighted sum `residualRowSum` of level 8 already takes the number of nodes and the weights
as arguments, and it is the weighted sum of the squared node formulas times
`(968 · 2^674)^2` (`residualRowSum_eq`). `rowCheck` compares it with a stored bound. If every
sine weight of the rule with `P` panels is at most its stored bound over `P 2^100`, a passing
check bounds the sine-weighted sum of the squared node formulas by the stored bound over
`P 2^100 (968 · 2^674)^2`. The factor rows enter only as a function of the factor index, so the
check serves every candidate and every program for the rows.

## Main results

* `rowCheck` (scope: all `P`, all weights, all factor rows): the check of one row.
* `sum_quarterSinWeight_mul_sq_le_of_rowCheck` (scope: all `P > 0` and all weights that bound
  the sine weights): the bound from a passing check.
* `rowCheckFast`, `rowCheck_eq_rowCheckFast`: the form that compiled code runs.

## Relations

`rowCheck` is the general form of `NavierStokes.SpectralProfile.residualRowCheck`; the link is
`residualRowCheck_eq_rowCheck`. The theorem is the general form of
`sum_quarterSinWeight_mul_sq_le_of_residualRowCheck`. `Residual.Chain` applies it at every `β`
node with the weights of `ThetaTables`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open CAS.Numerics CAS.Analysis Finset NavierStokes.SpectralProfile

/-- The check of one row for a rule with `P + 1` nodes in `θ` and the weight bounds `weight`:
the weighted sum of the squared residual components on pairs is at most `bound`. The node
variables are those of `residualNodeVars`. -/
def rowCheck (P : ℕ) (weight : ℕ → ℕ) (w sb cb : ℕ) (st ct F : ℕ → ℕ) (bound : ℕ) : Bool :=
  Nat.ble (residualRowSum (P + 1) weight (residualNodeVars w sb cb st ct F)) bound

/-- Level 8's check of one row is the case of 612 panels with its stored weights. -/
theorem residualRowCheck_eq_rowCheck (w sb cb : ℕ) (st ct F : ℕ → ℕ) (bound : ℕ) :
    residualRowCheck w sb cb st ct F bound = rowCheck 612 thetaWeight w sb cb st ct F bound :=
  rfl

-- The statement has the power `2 ^ 674`, above 256, the default limit up to which a power is
-- evaluated.
set_option exponentiation.threshold 1024 in
/-- **A passing row check bounds the weighted sum of the squared node formulas.** For every
`P > 0` and every table `weight` with `quarterSinWeight P n ≤ weight n / (P 2^100)` at the nodes
`n ≤ P`, a passing check with the bound `bound` gives
`Σ_n quarterSinWeight P n · (squares at n) ≤ bound / (P 2^100 (968 · 2^674)^2)`. -/
theorem sum_quarterSinWeight_mul_sq_le_of_rowCheck {P : ℕ} (hP : 0 < P) {weight : ℕ → ℕ}
    (hweight : ∀ n < P + 1, quarterSinWeight P n ≤ (weight n : ℝ) / (P * 2 ^ 100))
    {w sb cb : ℕ} {st ct F : ℕ → ℕ} {bound : ℕ}
    (h : rowCheck P weight w sb cb st ct F bound = true) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
      residualNodeSquares (residualNodeVars w sb cb st ct F n) ≤
      (bound : ℝ) / (P * 2 ^ 100 * (968 * 2 ^ 674) ^ 2) := by
  set x := residualNodeVars w sb cb st ct F
  set S : ℕ → ℝ := fun n ↦ residualNodeSquares (x n)
  have hS : ∀ n, 0 ≤ S n := fun n ↦ by simp only [S, residualNodeSquares]; positivity
  have hle : (residualRowSum (P + 1) weight x : ℝ) ≤ bound := by
    exact_mod_cast Nat.le_of_ble_eq_true h
  rw [residualRowSum_eq] at hle
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hP0 : (P : ℝ) ≠ 0 := hPr.ne'
  have hK : (0 : ℝ) < P * 2 ^ 100 * (968 * 2 ^ 674) ^ 2 := by positivity
  rw [le_div_iff₀ hK]
  calc (∑ n : Fin (P + 1), quarterSinWeight P n * S n) *
        (P * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)
      ≤ ∑ n : Fin (P + 1), (weight n : ℝ) / (P * 2 ^ 100) * S n *
          (P * 2 ^ 100 * (968 * 2 ^ 674) ^ 2) := by
        rw [sum_mul]
        exact sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hweight n n.isLt) (hS n)) hK.le
    _ = ∑ n ∈ range (P + 1), (weight n : ℝ) * ((968 * 2 ^ 674) ^ 2 * S n) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun n ↦ (weight n : ℝ) * ((968 * 2 ^ 674) ^ 2 * S n))]
        refine sum_congr rfl fun n _ ↦ ?_
        field_simp
    _ ≤ bound := hle

/-- `rowCheck` with the 26 factor rows computed once, for compiled code: a compiled call
evaluates the factor function again at every node. -/
def rowCheckFast (P : ℕ) (weight : ℕ → ℕ) (w sb cb : ℕ) (st ct F : ℕ → ℕ) (bound : ℕ) :
    Bool :=
  let a := Array.ofFn (n := 26) fun t ↦ F t
  rowCheck P weight w sb cb st ct (fun t ↦ if h : t < a.size then a[t] else F t) bound

/-- Compiled code evaluates `rowCheck` as `rowCheckFast`; proofs and kernel checks are
unchanged. -/
@[csimp] theorem rowCheck_eq_rowCheckFast : @rowCheck = @rowCheckFast := by
  funext P weight w sb cb st ct F bound
  unfold rowCheckFast
  simp only [Array.size_ofFn, Array.getElem_ofFn, dite_eq_ite, ite_self]

end NavierStokes.Nonuniqueness.Exact.Residual
