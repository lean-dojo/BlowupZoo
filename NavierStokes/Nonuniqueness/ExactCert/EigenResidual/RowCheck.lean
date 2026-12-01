/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NodeFormula
public import NavierStokes.Nonuniqueness.Profile.ResidualRowCheck
public import CAS.Numerics.MatrixPositivity

/-!
# The two-sided check of one `β` row of the eigenpair residual

## Motivation

The energy of the eigenpair residual is a sum over the full period in `β`, and 3012 of its
8032 weights are negative. A row sum that carries a negative weight needs a lower bound, one
that carries a positive weight an upper bound. Which finite test on a row gives both bounds, for
each of the four nodes of the orbit of `β` and for the two sums of the mass?

## The idea

At a `θ` node the three parts `a`, `p`, `b` of the residual are evaluated on pairs
(`firstPair0` to `laterPair2`), and the four combinations `±a ± p + b` are squared (`comboSq`).
The pair code reads the variables that are constant along a row (the words of `sin β`, `cos β`
and the ten numbers of column 0) from a map of its own. The integer row sum `comboRowSum` gives
it the map of the node `0` at every node, a term that does not depend on the node, so that the
kernel forms the products of the row constants once in a row. For the variables of the program
this changes nothing (`eigenPick_eigenNodeVars`). The row sum weights the squares with the
stored upper bounds of the sine weights. The test `nearCheck` asks that the sum is within `tol`
of a stored number, in natural numbers. A passing test gives, for the sum with the exact sine
weights, an upper bound from the upper bounds of the weights and a lower bound from a relative
accuracy `ρ` of the stored weights. The mass has two sums, of the squares of `w v₀ + w v₁` and
`-w v₀ + w v₁`, treated in the same way.

## Main results

All for every number `P` of panels, all weights and all node variables (scope: all).

* `eigenNodeVars`: the 53 node variables at a `θ` node from the stored words, the 39 factor rows
  and the ten numbers of column 0.
* `eigenPick_eigenNodeVars`: for these variables, the row constants of the node `0` with the
  other variables of the node `n` are the variables of the node `n`.
* `comboSq`, `comboSquares`, `cast_comboSq`: the square of a sign combination at a node, on
  pairs and at the scaled variables of `eigenPick c x`.
* `massSq`, `massSquares`, `cast_massSq`: the same for the weighted velocity.
* `nearCheck`, `le_and_le_of_nearCheck`, `abs_sub_le_of_nearCheck`: the two-sided test of a
  natural number.
* `sum_quarterSinWeight_mul_le_of_rowSum_le`, `le_sum_quarterSinWeight_mul_of_le_rowSum`: from
  an integer row sum to the sum with the sine weights, above and below.
* `eigenRowCheck`, `comboSum_le_of_eigenRowCheck`, `le_comboSum_of_eigenRowCheck`,
  `massSum_le_of_eigenRowCheck`, `le_massSum_of_eigenRowCheck`: the test of a row and its four
  consequences.

## Relations

This is the twin of `Exact.Residual.rowCheck` and
`Exact.Residual.sum_quarterSinWeight_mul_sq_le_of_rowCheck`, which give an upper bound of one
sum. `NavierStokes.SpectralProfile.pairSq`, `cast_pairSq` and SymLean's `natSum`, `natAll`,
`pairAdd`, `pairMul` are used as they are. `EigenResidual.Chain` uses the four consequences.

## What stays open

The relative accuracy `ρ` of the stored sine weights is a hypothesis here. It follows from the
lower bound `CAS.Numerics.sinWeightUpper_sub_le_quarterSinWeight` (staged in
`Upstream/SymLean/Numerics/SinWeightLower.lean`) and from a check that the stored weights are
not small, which belongs to the instance: for the rule with 1410 panels it is
`one_sub_mul_tables_weight_le` (`EigenResidual.SinWeights`), with `ρ = 2^-47`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics CAS.Analysis Finset NavierStokes.SpectralProfile

/-! ### The node variables -/

/-- The 53 node variables at the `θ` node `n`. The variables `0` to `3` are the words of
`sin β`, `cos β`, `sin θ_n`, `cos θ_n` (offset `2 ^ 63`). The variables `4` to `39` are slot `n`
of the factor rows `F 0` to `F 35` (profile, then later columns), the variables `50` to `52`
slot `n` of the rows `F 36` to `F 38` (pressure), in slots of 352 bits. The variables `40` to
`49` are the ten numbers `c0 0` to `c0 9` of column 0, biased by `slotBias 224`. -/
def eigenNodeVars (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n v : ℕ) : ℕ × ℕ :=
  cond (Nat.blt v 4)
    (cond (Nat.beq v 0) (sb, 2 ^ 63) (cond (Nat.beq v 1) (cb, 2 ^ 63)
      (cond (Nat.beq v 2) (st n, 2 ^ 63) (ct n, 2 ^ 63))))
    (cond (Nat.blt v 40) (slot 352 n (F (v - 4)), slotBias 352)
      (cond (Nat.blt v 50) (c0 (v - 40), slotBias 224)
        (slot 352 n (F (v - 14)), slotBias 352)))

/-- The values of the node variables of a pair map, on their scales. -/
noncomputable def scaledVars (x : ℕ → ℕ × ℕ) (v : ℕ) : ℝ :=
  (pairValue (x v) : ℝ) / 2 ^ eigenScale v

/-- A factor row of the profile or of the later columns gives the variable `t + 4`, for
`t < 36`: its signed slot over `2 ^ 244`. -/
theorem scaledVars_eigenNodeVars_row (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) {t : ℕ}
    (ht : t < 36) :
    scaledVars (eigenNodeVars sb cb st ct F c0 n) (t + 4) =
      (signedSlot 352 n (F t) : ℝ) / 2 ^ 244 := by
  have h4 : Nat.blt (t + 4) 4 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  have h40 : Nat.blt (t + 4) 40 = true := Nat.blt_eq.mpr (by omega)
  have hs : eigenScale (t + 4) = 244 := by
    unfold eigenScale
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [scaledVars, hs, eigenNodeVars, h4, h40]
  simp only [Bool.cond_false, Bool.cond_true, Nat.add_sub_cancel, pairValue, signedSlot]

/-- A factor row of the pressure gives the variable `t + 14`, for `36 ≤ t < 39`: its signed
slot over `2 ^ 244`. -/
theorem scaledVars_eigenNodeVars_pressure (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) {t : ℕ}
    (ht : 36 ≤ t) (ht' : t < 39) :
    scaledVars (eigenNodeVars sb cb st ct F c0 n) (t + 14) =
      (signedSlot 352 n (F t) : ℝ) / 2 ^ 244 := by
  have h4 : Nat.blt (t + 14) 4 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  have h40 : Nat.blt (t + 14) 40 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  have h50 : Nat.blt (t + 14) 50 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  have hs : eigenScale (t + 14) = 244 := by
    unfold eigenScale
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [scaledVars, hs, eigenNodeVars, h4, h40, h50]
  simp only [Bool.cond_false, Nat.add_sub_cancel, pairValue, signedSlot]

/-- A number of column 0 gives the variable `i + 40`, for `i < 10`: its value without the bias,
over `2 ^ 182`. -/
theorem scaledVars_eigenNodeVars_first (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) {i : ℕ}
    (hi : i < 10) :
    scaledVars (eigenNodeVars sb cb st ct F c0 n) (i + 40) =
      (((c0 i : ℤ) - slotBias 224 : ℤ) : ℝ) / 2 ^ 182 := by
  have h4 : Nat.blt (i + 40) 4 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  have h40 : Nat.blt (i + 40) 40 = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  have h50 : Nat.blt (i + 40) 50 = true := Nat.blt_eq.mpr (by omega)
  have hs : eigenScale (i + 40) = 182 := by
    unfold eigenScale
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [scaledVars, hs, eigenNodeVars, h4, h40, h50]
  simp only [Bool.cond_false, Bool.cond_true, Nat.add_sub_cancel, pairValue]

/-- **The row constants of the program do not depend on the node.** For the node variables of
a row, reading the variables that are constant along a row at the node `0` and the others at
the node `n` gives the variables of the node `n`. For all words, rows and nodes. -/
theorem eigenPick_eigenNodeVars (sb cb : ℕ) (st ct F c0 : ℕ → ℕ) (n : ℕ) :
    eigenPick (eigenNodeVars sb cb st ct F c0 0) (eigenNodeVars sb cb st ct F c0 n) =
      eigenNodeVars sb cb st ct F c0 n := by
  funext v
  unfold eigenPick
  by_cases h2 : v < 2
  · rw [ite_eq_left h2]
    interval_cases v <;> rfl
  rw [ite_eq_right h2]
  by_cases h40 : v < 40
  · rw [ite_eq_left h40]
  rw [ite_eq_right h40]
  by_cases h50 : v < 50
  · have b4 : Nat.blt v 4 = false :=
      Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
    have b40 : Nat.blt v 40 = false :=
      Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
    have b50 : Nat.blt v 50 = true := Nat.blt_eq.mpr h50
    rw [ite_eq_left h50, eigenNodeVars, eigenNodeVars, b4, b40, b50]
    simp only [Bool.cond_false, Bool.cond_true]
  · rw [ite_eq_right h50]

/-! ### Signs -/

/-- A pair, or the pair with the opposite value. -/
def signedPair (neg : Bool) (a : ℕ × ℕ) : ℕ × ℕ := cond neg (a.2, a.1) a

/-- The value of `signedPair neg a` is the value of `a` with the sign of `neg`. -/
theorem pairValue_signedPair (neg : Bool) (a : ℕ × ℕ) :
    pairValue (signedPair neg a) = cond neg (-1) 1 * pairValue a := by
  cases neg <;> simp only [signedPair, pairValue, Bool.cond_true, Bool.cond_false] <;> ring

/-- The sign of the part `a` at node `i` of the orbit, in the order `β`, `2π - β`, `π - β`,
`π + β`: negative at the second and the fourth. -/
def comboNegA (i : ℕ) : Bool := Nat.beq i 1 || Nat.beq i 3

/-- The sign of the part `p` at node `i` of the orbit: negative at the second and the third. -/
def comboNegP (i : ℕ) : Bool := Nat.beq i 1 || Nat.beq i 2

/-! ### The squares at a node -/

/-- The sum over the three components of the squares of `±a ± p + b` at a node, on pairs, with
`a` negated if `na` and `p` negated if `np`. The variables that are constant along a row are
read from the map `c`, the others from the map `x` of the node. -/
def comboSq (na np : Bool) (c x : ℕ → ℕ × ℕ) : ℕ :=
  Nat.add (Nat.add
    (pairSq (pairAdd (pairAdd (signedPair na (firstPair0 c x))
      (signedPair np (pressurePair0 c x))) (laterPair0 c x)))
    (pairSq (pairAdd (pairAdd (signedPair na (firstPair1 c x))
      (signedPair np (pressurePair1 c x))) (laterPair1 c x))))
    (pairSq (pairAdd (signedPair na (firstPair2 c x)) (laterPair2 c x)))

/-- The sum over the three components of the squares of `±a ± p + b` at the values `y` of the
node variables, at the scale `22` and the stored eigenvalue. -/
noncomputable def comboSquares (na np : Bool) (y : ℕ → ℝ) : ℝ :=
  (cond na (-1) 1 * firstFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      cond np (-1) 1 * pressureFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      laterFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y) ^ 2 +
    (cond na (-1) 1 * firstFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      cond np (-1) 1 * pressureFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      laterFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y) ^ 2 +
    (cond na (-1) 1 * firstFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
      laterFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y) ^ 2

/-- The squares at a node are nonnegative. -/
theorem comboSquares_nonneg (na np : Bool) (y : ℕ → ℝ) : 0 ≤ comboSquares na np y := by
  unfold comboSquares
  positivity

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The integer squares of a sign combination are `(968 · 2 ^ 55 · 2 ^ 674) ^ 2` times the
squares at the scaled variables of `eigenPick c x`, for both signs and all maps `c`, `x`. -/
theorem cast_comboSq (na np : Bool) (c x : ℕ → ℕ × ℕ) :
    (comboSq na np c x : ℝ) =
      (968 * 2 ^ 55 * 2 ^ 674) ^ 2 * comboSquares na np (scaledVars (eigenPick c x)) := by
  simp only [comboSq, Nat.add_eq, Nat.cast_add, cast_pairSq, pairValue_pairAdd,
    pairValue_signedPair, Int.cast_add, Int.cast_mul, pairValue_firstPair0,
    pairValue_firstPair1, pairValue_firstPair2, pairValue_pressurePair0,
    pairValue_pressurePair1, pairValue_laterPair0, pairValue_laterPair1, pairValue_laterPair2]
  unfold comboSquares scaledVars
  cases na <;> cases np <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring


/-- The sum over the three components of the squares of `±w v₀ + w v₁` at a node, on pairs: the
weighted velocity of column 0 is `sin β (f/cos β) cos θ`, `sin β (g/cos β) sin θ`, `0` and that
of the later columns is `sin β` times the variables `37`, `38`, `39`. -/
def massSq (neg : Bool) (x : ℕ → ℕ × ℕ) : ℕ :=
  Nat.add (Nat.add
    (pairSq (pairMul (x 0) (pairAdd (signedPair neg (pairMul (x 48) (x 3))) (x 37))))
    (pairSq (pairMul (x 0) (pairAdd (signedPair neg (pairMul (x 49) (x 2))) (x 38)))))
    (pairSq (pairMul (x 0) (x 39)))

/-- The sum over the three components of the squares of `±w v₀ + w v₁` at the values `y` of the
node variables. -/
noncomputable def massSquares (neg : Bool) (y : ℕ → ℝ) : ℝ :=
  (y 0 * (cond neg (-1) 1 * (y 48 * y 3) + y 37)) ^ 2 +
    (y 0 * (cond neg (-1) 1 * (y 49 * y 2) + y 38)) ^ 2 + (y 0 * y 39) ^ 2

/-- The squares of the weighted velocity at a node are nonnegative. -/
theorem massSquares_nonneg (neg : Bool) (y : ℕ → ℝ) : 0 ≤ massSquares neg y := by
  unfold massSquares
  positivity

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The integer squares of the weighted velocity are `(2 ^ 306) ^ 2` times the squares at the
scaled variables, for both signs and all pairs. A number of column 0 times a word of `θ` has
the 244 bits of a factor row, and the word of `sin β` adds 62. -/
theorem cast_massSq (neg : Bool) (x : ℕ → ℕ × ℕ) :
    (massSq neg x : ℝ) = (2 ^ 306) ^ 2 * massSquares neg (scaledVars x) := by
  have e0 : eigenScale 0 = 62 := by decide
  have e2 : eigenScale 2 = 62 := by decide
  have e3 : eigenScale 3 = 62 := by decide
  have e37 : eigenScale 37 = 244 := by decide
  have e38 : eigenScale 38 = 244 := by decide
  have e39 : eigenScale 39 = 244 := by decide
  have e48 : eigenScale 48 = 182 := by decide
  have e49 : eigenScale 49 = 182 := by decide
  simp only [massSq, Nat.add_eq, Nat.cast_add, cast_pairSq, pairValue_pairAdd,
    pairValue_pairMul, pairValue_signedPair, Int.cast_add, Int.cast_mul]
  simp only [massSquares, scaledVars, e0, e2, e3, e37, e38, e39, e48, e49]
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring

/-! ### The row sums -/

/-- The weighted sum over the nodes `n < P` of the squares of a sign combination. The row
constants are read from the variables `x 0` of the node `0` at every node: this term is the
same for all nodes, so the kernel forms the products of the row constants once. -/
def comboRowSum (P : ℕ) (weight : ℕ → ℕ) (na np : Bool) (x : ℕ → ℕ → ℕ × ℕ) : ℕ :=
  natSum P fun n ↦ Nat.mul (weight n) (comboSq na np (x 0) (x n))

/-- The weighted sum over the nodes `n < P` of the squares of the weighted velocity. -/
def massRowSum (P : ℕ) (weight : ℕ → ℕ) (neg : Bool) (x : ℕ → ℕ → ℕ × ℕ) : ℕ :=
  natSum P fun n ↦ Nat.mul (weight n) (massSq neg (x n))

/-- The integer row sum of a sign combination as a real sum, for every `P`, all weights and all
pairs. -/
theorem comboRowSum_eq (P : ℕ) (weight : ℕ → ℕ) (na np : Bool) (x : ℕ → ℕ → ℕ × ℕ) :
    (comboRowSum P weight na np x : ℝ) = ∑ n ∈ range P, (weight n : ℝ) *
      ((968 * 2 ^ 55 * 2 ^ 674) ^ 2 *
        comboSquares na np (scaledVars (eigenPick (x 0) (x n)))) := by
  rw [comboRowSum, natSum_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Nat.mul_eq, Nat.cast_mul, cast_comboSq]

/-- The integer row sum of the weighted velocity as a real sum, for every `P`, all weights and
all pairs. -/
theorem massRowSum_eq (P : ℕ) (weight : ℕ → ℕ) (neg : Bool) (x : ℕ → ℕ → ℕ × ℕ) :
    (massRowSum P weight neg x : ℝ) = ∑ n ∈ range P, (weight n : ℝ) *
      ((2 ^ 306) ^ 2 * massSquares neg (scaledVars (x n))) := by
  rw [massRowSum, natSum_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Nat.mul_eq, Nat.cast_mul, cast_massSq]

/-! ### The two-sided test -/

/-- The test that the natural number `S` is within `tol` of `stored`. -/
def nearCheck (S stored tol : ℕ) : Bool :=
  Nat.ble S (Nat.add stored tol) && Nat.ble stored (Nat.add S tol)

/-- A passing test bounds the number from both sides, for all natural numbers. -/
theorem le_and_le_of_nearCheck {S stored tol : ℕ} (h : nearCheck S stored tol = true) :
    (S : ℝ) ≤ stored + tol ∧ (stored : ℝ) - tol ≤ S := by
  simp only [nearCheck, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  have h1 : (S : ℝ) ≤ stored + tol := by exact_mod_cast h.1
  have h2 : (stored : ℝ) ≤ S + tol := by exact_mod_cast h.2
  exact ⟨h1, by linarith⟩

/-- A passing test bounds the distance, for all natural numbers. -/
theorem abs_sub_le_of_nearCheck {S stored tol : ℕ} (h : nearCheck S stored tol = true) :
    |(S : ℝ) - stored| ≤ tol := by
  have h' := le_and_le_of_nearCheck h
  rw [abs_le]
  constructor <;> linarith [h'.1, h'.2]

/-- The test of one row: each of the four sums of the residual is within `tol i` of
`stored i`, `i < 4`, in the order of the nodes `β`, `2π - β`, `π - β`, `π + β`, and each of the
two sums of the mass is within `tol (4 + i)` of `stored (4 + i)`, `i < 2`, first the sum of
`w v₀ + w v₁`, then that of `-w v₀ + w v₁`. -/
def eigenRowCheck (P : ℕ) (weight : ℕ → ℕ) (x : ℕ → ℕ → ℕ × ℕ) (stored tol : ℕ → ℕ) : Bool :=
  (natAll 4 fun i ↦ nearCheck (comboRowSum (P + 1) weight (comboNegA i) (comboNegP i) x)
      (stored i) (tol i)) &&
    natAll 2 fun i ↦ nearCheck (massRowSum (P + 1) weight (Nat.beq i 1) x)
      (stored (4 + i)) (tol (4 + i))

/-! ### From stored weights to the sine weights -/

/-- **An upper bound of a sine-weighted sum from an integer row sum.** For nonnegative node
values `S`, numerators `weight` of upper bounds of the sine weights over `P 2^100`, a positive
unit `U` and a bound `b` of the row sum `∑ weight n · (U · S n)`: the sum of `S` with the sine
weights is at most `b / (P 2^100 U)`. This holds for every `P > 0`. -/
theorem sum_quarterSinWeight_mul_le_of_rowSum_le {P : ℕ} (hP : 0 < P) {weight : ℕ → ℕ}
    (hw : ∀ n < P + 1, quarterSinWeight P n ≤ (weight n : ℝ) / (P * 2 ^ 100))
    {S : ℕ → ℝ} (hS : ∀ n, 0 ≤ S n) {U b : ℝ} (hU : 0 < U)
    (h : ∑ n ∈ range (P + 1), (weight n : ℝ) * (U * S n) ≤ b) :
    ∑ n : Fin (P + 1), quarterSinWeight P n * S n ≤ b / (P * 2 ^ 100 * U) := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hP0 : (P : ℝ) ≠ 0 := hPr.ne'
  have hK : (0 : ℝ) < P * 2 ^ 100 * U := by positivity
  rw [le_div_iff₀ hK]
  calc (∑ n : Fin (P + 1), quarterSinWeight P n * S n) * (P * 2 ^ 100 * U)
      ≤ ∑ n : Fin (P + 1), (weight n : ℝ) / (P * 2 ^ 100) * S n * (P * 2 ^ 100 * U) := by
        rw [sum_mul]
        exact sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hw n n.isLt) (hS n)) hK.le
    _ = ∑ n ∈ range (P + 1), (weight n : ℝ) * (U * S n) := by
        rw [← Fin.sum_univ_eq_sum_range (fun n ↦ (weight n : ℝ) * (U * S n))]
        refine sum_congr rfl fun n _ ↦ ?_
        field_simp
    _ ≤ b := h

/-- **A lower bound of a sine-weighted sum from an integer row sum.** For nonnegative node
values `S` and stored weights of relative accuracy `ρ ≤ 1`, that is,
`(1 - ρ) weight n / (P 2^100) ≤ quarterSinWeight P n`, a positive unit `U` and a lower bound
`b` of the row sum `∑ weight n · (U · S n)`: the sum of `S` with the sine weights is at least
`(1 - ρ) b / (P 2^100 U)`. This holds for every `P > 0`. -/
theorem le_sum_quarterSinWeight_mul_of_le_rowSum {P : ℕ} (hP : 0 < P) {weight : ℕ → ℕ} {ρ : ℝ}
    (hρ : ρ ≤ 1)
    (hw : ∀ n < P + 1, (1 - ρ) * ((weight n : ℝ) / (P * 2 ^ 100)) ≤ quarterSinWeight P n)
    {S : ℕ → ℝ} (hS : ∀ n, 0 ≤ S n) {U b : ℝ} (hU : 0 < U)
    (h : b ≤ ∑ n ∈ range (P + 1), (weight n : ℝ) * (U * S n)) :
    (1 - ρ) * (b / (P * 2 ^ 100 * U)) ≤ ∑ n : Fin (P + 1), quarterSinWeight P n * S n := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hU0 : U ≠ 0 := hU.ne'
  have hK : (0 : ℝ) < P * 2 ^ 100 * U := by positivity
  have h1 : (1 - ρ) * (b / (P * 2 ^ 100 * U)) ≤
      (1 - ρ) * ((∑ n ∈ range (P + 1), (weight n : ℝ) * (U * S n)) / (P * 2 ^ 100 * U)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hK.le) (by linarith)
  refine h1.trans ?_
  rw [sum_div, mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun n ↦ (1 - ρ) * ((weight n : ℝ) * (U * S n) / (P * 2 ^ 100 * U)))]
  refine sum_le_sum fun n _ ↦ ?_
  calc (1 - ρ) * ((weight n : ℝ) * (U * S n) / (P * 2 ^ 100 * U))
      = (1 - ρ) * ((weight n : ℝ) / (P * 2 ^ 100)) * S n := by
        rw [show (weight n : ℝ) * (U * S n) = (weight n : ℝ) * S n * U by ring,
          mul_div_mul_right _ _ hU0]
        ring
    _ ≤ quarterSinWeight P n * S n := mul_le_mul_of_nonneg_right (hw n n.isLt) (hS n)

/-! ### The consequences of a passing row -/

variable {P : ℕ} {weight : ℕ → ℕ} {x : ℕ → ℕ → ℕ × ℕ} {stored tol : ℕ → ℕ}

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The upper bound of a sum of the residual from a passing row.** For `P > 0` and upper
bounds `weight` of the sine weights, the sine-weighted sum of the squares of the combination
`i < 4` at the scaled variables is at most `(stored i + tol i) / (P 2^100 (968 · 2^729)^2)`.
The variables are those of `eigenPick (x 0) (x n)`: the row constants of the node `0`. -/
theorem comboSum_le_of_eigenRowCheck (hP : 0 < P)
    (hw : ∀ n < P + 1, quarterSinWeight P n ≤ (weight n : ℝ) / (P * 2 ^ 100))
    (h : eigenRowCheck P weight x stored tol = true) {i : ℕ} (hi : i < 4) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        comboSquares (comboNegA i) (comboNegP i) (scaledVars (eigenPick (x 0) (x n))) ≤
      ((stored i : ℝ) + tol i) / (P * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2) := by
  rw [eigenRowCheck, Bool.and_eq_true] at h
  have h1 := (le_and_le_of_nearCheck (natAll_spec h.1 hi)).1
  rw [comboRowSum_eq] at h1
  exact sum_quarterSinWeight_mul_le_of_rowSum_le hP hw
    (S := fun n ↦ comboSquares (comboNegA i) (comboNegP i)
      (scaledVars (eigenPick (x 0) (x n))))
    (fun n ↦ comboSquares_nonneg _ _ _)
    (by positivity) h1

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The lower bound of a sum of the residual from a passing row.** For `P > 0` and stored
weights of relative accuracy `ρ ≤ 1`, the sine-weighted sum of the squares of the combination
`i < 4` at the scaled variables is at least
`(1 - ρ) (stored i - tol i) / (P 2^100 (968 · 2^729)^2)`. The variables are those of
`eigenPick (x 0) (x n)`: the row constants of the node `0`. -/
theorem le_comboSum_of_eigenRowCheck (hP : 0 < P) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hw : ∀ n < P + 1, (1 - ρ) * ((weight n : ℝ) / (P * 2 ^ 100)) ≤ quarterSinWeight P n)
    (h : eigenRowCheck P weight x stored tol = true) {i : ℕ} (hi : i < 4) :
    (1 - ρ) * (((stored i : ℝ) - tol i) / (P * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2)) ≤
      ∑ n : Fin (P + 1), quarterSinWeight P n *
        comboSquares (comboNegA i) (comboNegP i) (scaledVars (eigenPick (x 0) (x n))) := by
  rw [eigenRowCheck, Bool.and_eq_true] at h
  have h1 := (le_and_le_of_nearCheck (natAll_spec h.1 hi)).2
  rw [comboRowSum_eq] at h1
  exact le_sum_quarterSinWeight_mul_of_le_rowSum hP hρ hw
    (S := fun n ↦ comboSquares (comboNegA i) (comboNegP i)
      (scaledVars (eigenPick (x 0) (x n))))
    (fun n ↦ comboSquares_nonneg _ _ _)
    (by positivity) h1

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The upper bound of a sum of the mass from a passing row.** For `P > 0` and upper bounds
`weight` of the sine weights, the sine-weighted sum of the squares of the weighted velocity,
with the sign `i < 2` of column 0, is at most
`(stored (4 + i) + tol (4 + i)) / (P 2^100 (2^306)^2)`. -/
theorem massSum_le_of_eigenRowCheck (hP : 0 < P)
    (hw : ∀ n < P + 1, quarterSinWeight P n ≤ (weight n : ℝ) / (P * 2 ^ 100))
    (h : eigenRowCheck P weight x stored tol = true) {i : ℕ} (hi : i < 2) :
    ∑ n : Fin (P + 1), quarterSinWeight P n * massSquares (Nat.beq i 1) (scaledVars (x n)) ≤
      ((stored (4 + i) : ℝ) + tol (4 + i)) / (P * 2 ^ 100 * (2 ^ 306) ^ 2) := by
  rw [eigenRowCheck, Bool.and_eq_true] at h
  have h1 := (le_and_le_of_nearCheck (natAll_spec h.2 hi)).1
  rw [massRowSum_eq] at h1
  exact sum_quarterSinWeight_mul_le_of_rowSum_le hP hw
    (S := fun n ↦ massSquares (Nat.beq i 1) (scaledVars (x n))) (fun n ↦ massSquares_nonneg _ _)
    (by positivity) h1

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- **The lower bound of a sum of the mass from a passing row.** For `P > 0` and stored weights
of relative accuracy `ρ ≤ 1`, the sine-weighted sum of the squares of the weighted velocity,
with the sign `i < 2` of column 0, is at least
`(1 - ρ) (stored (4 + i) - tol (4 + i)) / (P 2^100 (2^306)^2)`. -/
theorem le_massSum_of_eigenRowCheck (hP : 0 < P) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hw : ∀ n < P + 1, (1 - ρ) * ((weight n : ℝ) / (P * 2 ^ 100)) ≤ quarterSinWeight P n)
    (h : eigenRowCheck P weight x stored tol = true) {i : ℕ} (hi : i < 2) :
    (1 - ρ) * (((stored (4 + i) : ℝ) - tol (4 + i)) / (P * 2 ^ 100 * (2 ^ 306) ^ 2)) ≤
      ∑ n : Fin (P + 1), quarterSinWeight P n * massSquares (Nat.beq i 1) (scaledVars (x n)) := by
  rw [eigenRowCheck, Bool.and_eq_true] at h
  have h1 := (le_and_le_of_nearCheck (natAll_spec h.2 hi)).2
  rw [massRowSum_eq] at h1
  exact le_sum_quarterSinWeight_mul_of_le_rowSum hP hρ hw
    (S := fun n ↦ massSquares (Nat.beq i 1) (scaledVars (x n))) (fun n ↦ massSquares_nonneg _ _)
    (by positivity) h1

end NavierStokes.Nonuniqueness.Exact.EigenResidual
