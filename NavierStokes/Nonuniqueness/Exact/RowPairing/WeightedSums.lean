/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
public import CAS.Numerics.PackedSignedRows

/-!
# A weighted sum of values from integer ends of the weights and integers near the values

## Motivation

The exact rules for the pairings of (4.78) and (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) are sums `∑_j W_j I_j` over the nodes of a period. The weights `W_j`
have both signs and are known between two rational ends; the values `I_j` are known within a
radius of an integer over a scale, and have both signs too. Which integers, formed from the
ends and from the integers of the values, enclose the sum?

## The idea

At a node the weight lies between `wl / Dw + c₀` and `wu / Dw + c₁`, and the value is within
`e` of `f / D`. The product of the weight with `f / D` is largest at the upper end when `f ≥ 0`
and at the lower end when `f < 0`. So the sum of the products is at most
`(U / Dw + c₁ P - c₀ M) / D`, where `U` adds `wu f` over the nodes with `f ≥ 0` and `wl f` over
the others, `P` adds the positive parts of `f` and `M` the negative parts; the lower bound
exchanges the ends. The distance of the value of the node `j` costs its radius `e_j` times the
absolute value of the weight, which is at most `A_j / Dw + c₁` with `A_j` the larger absolute
end. With one radius `e` for all nodes the cost is `e (A / Dw + n c₁)`, `A` the sum of the
`A_j`. The five numbers `U`, `L`, `P`, `M`, `A` are integer programs.

When the integer of a value is itself only known between two integers `lo ≤ F ≤ hi` (a kernel
test of `F` against a stored number with a tolerance), the lower product `min (wl F) (wu F)` is
concave in `F` and the upper product convex, so each is extreme at `lo` or at `hi`: the sums
of the smaller of the two lower products and of the larger of the two upper products
(`intervalLower`, `intervalUpper`) enclose `L` and `U`.

The radius of a node of a pairing of two triples of rows is a polynomial in the two caps
`sx_j`, `sy_j` of the rows, `3 (εx sy_j / σy + sx_j εy / σx + 2 εx εy + η sx_j sy_j / (σx σy))`.
So the cost `∑_j e_j A_j / Dw` is a combination of four integer sums, `∑ A_j`, `∑ A_j sx_j`,
`∑ A_j sy_j` and `∑ A_j sx_j sy_j` (three when the two triples are the same), which a kernel
adds up in blocks.

## Main results

* `weightedUpper`, `weightedLower`, `posSum`, `negSum`, `absEndSum`: the five programs, with
  `Nat` and `Int` primitives.
* `mul_mem_of_enclosures` (scope: all real numbers and integers with the stated bounds): one
  node.
* `sum_mul_mem_of_enclosures_radii` (scope: all sequences, all `n`, `D > 0`, `Dw > 0`,
  `0 ≤ c₀ ≤ c₁`, all radii `e j`): the two-sided enclosure of `∑_{j < n} W_j I_j` with the
  cost `∑_{j < n} e_j (A_j / Dw + c₁)`. `sum_mul_mem_of_enclosures` is the case of one radius.
* `intervalLower`, `intervalUpper`: the two programs for integers between two ends.
* `sum_mul_mem_of_intervals_radii` (scope: all sequences, all `n`, `D > 0`, `Dw > 0`, all radii
  `e j`): the two-sided enclosure of `∑_{j < n} W_j I_j` when `I_j` is within `e_j` of
  `F_j / D` for an integer `lo_j ≤ F_j ≤ hi_j`, and `wl_j / Dw ≤ W_j ≤ wu_j / Dw`, with the
  cost `∑_{j < n} e_j A_j / Dw`. `sum_mul_mem_of_intervals` is the case of one radius, by
  `sum_const_mul_absEnd` (the cost of one radius is `e A / Dw`).
* `intervalLower_mul_right`, `intervalUpper_mul_right` (scope: all sequences, all `n`, every
  integer `c > 0`): a common factor `c` of the ends `lo j`, `hi j` comes out of the two
  programs. Stored ends that are multiples of one power of two are added up without it.
* `sum_mul_mem_of_intervals_radii_mul_right` (scope: all sequences, all `n`, every integer
  `c > 0`, all radii): the enclosure for ends `lo j * c`, `hi j * c` and the scale `D c`, with
  the sums of the ends `lo j`, `hi j` and the scale `D`.
* `zSum_blocks`, `natSum_blocks` (scope: all `m`, `b`, all sequences): a sum over `b m`
  indices is the sum over `m` blocks of the sums over the `b` indices of a block. A kernel
  evaluates the plain sum `b m` levels deep and the block form `m + b` levels deep.
* `intervalLowerBlocks`, `intervalUpperBlocks`, `absEndSumBlocks`, `absEndMulSumBlocks` with
  `intervalLowerBlocks_eq`, `intervalUpperBlocks_eq`, `absEndSumBlocks_eq`,
  `absEndMulSumBlocks_eq` (scope: all `m`, `b`, all sequences): the four programs in blocks,
  each equal to its plain program over `b m` indices.
* `absEndMulSum` (the program `∑_{j < n} A_j c_j`), `cast_absEndMulSum`, `absEndMulSum_one`,
  `sum_pairRadius_mul_absEnd` (scope: all sequences of caps, all real `εx`, `εy`, `η`, `σx`,
  `σy`, `Dw`): the cost of the radii of a pairing of two triples of rows as four integer sums;
  `sum_selfRadius_mul_absEnd`: the case of one triple paired with itself, three sums.

## Relations

`zSum`, `natSum` with `zSum_eq`, `natSum_eq_sum`, and `sum_range_mul_eq` for the sums in blocks
(SymLean). The one-sided relative for stored
rows of the even family is `sum_coef_rows_le_opTotal`
(`Exact/InverseResidual/OperatorTotal.lean`), where the coefficients are not negative.
`PeriodPairing.lean` uses the enclosure for the rule on the period, with the ends of
`quarterPeriodWeight` and the constant term `π / (4N)`, and the form with two ends for the
stored numbers of a node family (`NodePrograms.lean`). The radius of a node is the bound of
`abs_integral_sum_mul_sin_sub_pairForm_le` (`NodePairing.lean`). The module is general and is
a candidate for SymLean.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.RowPairing

open CAS.Numerics Finset

/-- The upper sum of the products of integers `f j` with weights between `wl j` and `wu j`:
the upper end against a nonnegative `f j`, the lower end against a negative one. -/
def weightedUpper (n : ℕ) (wl wu f : ℕ → ℤ) : ℤ :=
  zSum n fun j ↦ cond (decide (0 ≤ f j)) (Int.mul (wu j) (f j)) (Int.mul (wl j) (f j))

/-- The lower sum of the products of integers `f j` with weights between `wl j` and `wu j`:
the lower end against a nonnegative `f j`, the upper end against a negative one. -/
def weightedLower (n : ℕ) (wl wu f : ℕ → ℤ) : ℤ :=
  zSum n fun j ↦ cond (decide (0 ≤ f j)) (Int.mul (wl j) (f j)) (Int.mul (wu j) (f j))

/-- The sum of the positive parts of the integers `f j`, `j < n`. -/
def posSum (n : ℕ) (f : ℕ → ℤ) : ℕ := natSum n fun j ↦ Int.toNat (f j)

/-- The sum of the negative parts of the integers `f j`, `j < n`. -/
def negSum (n : ℕ) (f : ℕ → ℤ) : ℕ := natSum n fun j ↦ Int.toNat (Int.neg (f j))

/-- The sum over `j < n` of the larger of the absolute values of the two ends `wl j`, `wu j`. -/
def absEndSum (n : ℕ) (wl wu : ℕ → ℤ) : ℕ :=
  natSum n fun j ↦ max (Int.natAbs (wl j)) (Int.natAbs (wu j))

/-- **One node: a weight between two ends times a value near an integer.** Let
`wl / Dw + c₀ ≤ W ≤ wu / Dw + c₁` with `Dw > 0`, `0 ≤ c₀ ≤ c₁`, and `|I - f / D| ≤ e` with
`D > 0`. Then `W I` lies between `(l / Dw + c₀ f⁺ - c₁ f⁻) / D - e A` and
`(u / Dw + c₁ f⁺ - c₀ f⁻) / D + e A`, where `u` is `wu f` for `f ≥ 0` and `wl f` otherwise, `l`
the other product, `f⁺`, `f⁻` the positive and the negative part of `f`, and
`A = max |wl| |wu| / Dw + c₁`. -/
theorem mul_mem_of_enclosures {W I D Dw c₀ c₁ e : ℝ} {f wl wu : ℤ} (hD : 0 < D) (hDw : 0 < Dw)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (hI : |I - f / D| ≤ e) (hWl : wl / Dw + c₀ ≤ W)
    (hWu : W ≤ wu / Dw + c₁) :
    (((cond (decide (0 ≤ f)) (Int.mul wl f) (Int.mul wu f) : ℤ) : ℝ) / Dw +
            c₀ * (Int.toNat f : ℕ) - c₁ * (Int.toNat (Int.neg f) : ℕ)) / D -
          e * ((max wl.natAbs wu.natAbs : ℕ) / Dw + c₁) ≤ W * I ∧
      W * I ≤ (((cond (decide (0 ≤ f)) (Int.mul wu f) (Int.mul wl f) : ℤ) : ℝ) / Dw +
            c₁ * (Int.toNat f : ℕ) - c₀ * (Int.toNat (Int.neg f) : ℕ)) / D +
          e * ((max wl.natAbs wu.natAbs : ℕ) / Dw + c₁) := by
  -- the absolute value of the weight
  have habs : ∀ w : ℤ, |(w : ℝ)| = (w.natAbs : ℝ) := fun w ↦ by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max wl.natAbs wu.natAbs : ℕ) : ℝ) = max (wl.natAbs : ℝ) (wu.natAbs : ℝ) :=
    Nat.cast_max _ _
  have hA : |W| ≤ (max wl.natAbs wu.natAbs : ℕ) / Dw + c₁ := by
    refine (abs_le_max_abs_abs hWl hWu).trans (max_le ?_ ?_)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hDw, abs_of_nonneg hc₀, habs, hmax]
      exact add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hDw.le) hc
    · refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hDw, abs_of_nonneg (hc₀.trans hc), habs, hmax]
      exact add_le_add (div_le_div_of_nonneg_right (le_max_right _ _) hDw.le) le_rfl
  have he : 0 ≤ e := (abs_nonneg _).trans hI
  -- the distance of the value costs at most `e A`
  have hd : |W * (I - f / D)| ≤ e * ((max wl.natAbs wu.natAbs : ℕ) / Dw + c₁) := by
    rw [abs_mul, mul_comm e]
    exact mul_le_mul hA hI (abs_nonneg _) ((abs_nonneg W).trans hA)
  obtain ⟨dl, du⟩ := abs_le.mp hd
  have hsplit : W * I = W * (f / D) + W * (I - f / D) := by ring
  by_cases hf : 0 ≤ f
  · have ht : (0 : ℝ) ≤ f / D := div_nonneg (by exact_mod_cast hf) hD.le
    have e1 : ((Int.toNat f : ℕ) : ℝ) = f := by exact_mod_cast Int.toNat_of_nonneg hf
    have e2 : Int.toNat (Int.neg f) = 0 := Int.toNat_eq_zero.mpr (Int.neg_nonpos_of_nonneg hf)
    have h1 := mul_le_mul_of_nonneg_right hWl ht
    have h2 := mul_le_mul_of_nonneg_right hWu ht
    have el : ((Int.mul wl f : ℤ) : ℝ) / Dw + c₀ * f = (wl / Dw + c₀) * f := by
      rw [show Int.mul wl f = wl * f from rfl]
      push_cast
      ring
    have eu : ((Int.mul wu f : ℤ) : ℝ) / Dw + c₁ * f = (wu / Dw + c₁) * f := by
      rw [show Int.mul wu f = wu * f from rfl]
      push_cast
      ring
    rw [decide_eq_true hf, Bool.cond_true, Bool.cond_true, e1, e2, Nat.cast_zero, mul_zero,
      mul_zero, sub_zero, sub_zero, el, eu, mul_div_assoc, mul_div_assoc]
    constructor <;> linarith
  · have hf' : f < 0 := not_le.mp hf
    have ht : f / D ≤ (0 : ℝ) := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf'.le) hD.le
    have e1 : Int.toNat f = 0 := Int.toNat_eq_zero.mpr hf'.le
    have e2 : ((Int.toNat (Int.neg f) : ℕ) : ℝ) = -f := by
      have h : ((Int.toNat (-f) : ℕ) : ℤ) = -f := Int.toNat_of_nonneg (by omega)
      rw [show Int.neg f = -f from rfl]
      exact_mod_cast h
    have h1 := mul_le_mul_of_nonpos_right hWu ht
    have h2 := mul_le_mul_of_nonpos_right hWl ht
    have el : ((Int.mul wu f : ℤ) : ℝ) / Dw - c₁ * -f = (wu / Dw + c₁) * f := by
      rw [show Int.mul wu f = wu * f from rfl]
      push_cast
      ring
    have eu : ((Int.mul wl f : ℤ) : ℝ) / Dw - c₀ * -f = (wl / Dw + c₀) * f := by
      rw [show Int.mul wl f = wl * f from rfl]
      push_cast
      ring
    rw [decide_eq_false hf, Bool.cond_false, Bool.cond_false, e1, e2, Nat.cast_zero, mul_zero,
      mul_zero, add_zero, add_zero, el, eu, mul_div_assoc, mul_div_assoc]
    constructor <;> linarith

/-- **A weighted sum from integer ends of the weights and integers near the values, with a
radius for each node.** Let, for every `j < n`, `wl j / Dw + c₀ ≤ W j ≤ wu j / Dw + c₁` and
`|I j - f j / D| ≤ e j`, with `D > 0`, `Dw > 0`, `0 ≤ c₀ ≤ c₁`. Then `∑_{j < n} W j I j` lies
between

`(weightedLower / Dw + c₀ posSum - c₁ negSum) / D - ∑_{j < n} e j (A j / Dw + c₁)` and
`(weightedUpper / Dw + c₁ posSum - c₀ negSum) / D + ∑_{j < n} e j (A j / Dw + c₁)`,

where `A j = max |wl j| |wu j|`. It is `mul_mem_of_enclosures` added up over the nodes. -/
theorem sum_mul_mem_of_enclosures_radii {n : ℕ} {W I e : ℕ → ℝ} {f wl wu : ℕ → ℤ}
    {D Dw c₀ c₁ : ℝ} (hD : 0 < D) (hDw : 0 < Dw) (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (hI : ∀ j < n, |I j - f j / D| ≤ e j)
    (hW : ∀ j < n, wl j / Dw + c₀ ≤ W j ∧ W j ≤ wu j / Dw + c₁) :
    ((weightedLower n wl wu f : ℝ) / Dw + c₀ * posSum n f - c₁ * negSum n f) / D -
          ∑ j ∈ range n, e j * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw + c₁) ≤
        ∑ j ∈ range n, W j * I j ∧
      ∑ j ∈ range n, W j * I j ≤
        ((weightedUpper n wl wu f : ℝ) / Dw + c₁ * posSum n f - c₀ * negSum n f) / D +
          ∑ j ∈ range n, e j * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw + c₁) := by
  have hterm := fun j (hj : j ∈ range n) ↦
    mul_mem_of_enclosures hD hDw hc₀ hc (hI j (mem_range.mp hj)) (hW j (mem_range.mp hj)).1
      (hW j (mem_range.mp hj)).2
  have hl := sum_le_sum fun j hj ↦ (hterm j hj).1
  have hu := sum_le_sum fun j hj ↦ (hterm j hj).2
  -- the four programs as sums over the nodes
  have eL : (weightedLower n wl wu f : ℝ) = ∑ j ∈ range n,
      ((cond (decide (0 ≤ f j)) (Int.mul (wl j) (f j)) (Int.mul (wu j) (f j)) : ℤ) : ℝ) := by
    rw [weightedLower, zSum_eq, Int.cast_sum]
  have eU : (weightedUpper n wl wu f : ℝ) = ∑ j ∈ range n,
      ((cond (decide (0 ≤ f j)) (Int.mul (wu j) (f j)) (Int.mul (wl j) (f j)) : ℤ) : ℝ) := by
    rw [weightedUpper, zSum_eq, Int.cast_sum]
  have eP : (posSum n f : ℝ) = ∑ j ∈ range n, ((Int.toNat (f j) : ℕ) : ℝ) := by
    rw [posSum, natSum_eq_sum, Nat.cast_sum]
  have eM : (negSum n f : ℝ) = ∑ j ∈ range n, ((Int.toNat (Int.neg (f j)) : ℕ) : ℝ) := by
    rw [negSum, natSum_eq_sum, Nat.cast_sum]
  rw [eL, eU, eP, eM]
  constructor
  · refine le_trans (le_of_eq ?_) hl
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum]
  · refine le_trans hu (le_of_eq ?_)
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum]

/-- **A weighted sum from integer ends of the weights and integers near the values.** Let, for
every `j < n`, `wl j / Dw + c₀ ≤ W j ≤ wu j / Dw + c₁` and `|I j - f j / D| ≤ e`, with `D > 0`,
`Dw > 0`, `0 ≤ c₀ ≤ c₁`. Then `∑_{j < n} W j I j` lies between

`(weightedLower / Dw + c₀ posSum - c₁ negSum) / D - e (absEndSum / Dw + n c₁)` and
`(weightedUpper / Dw + c₁ posSum - c₀ negSum) / D + e (absEndSum / Dw + n c₁)`.

It is `sum_mul_mem_of_enclosures_radii` with one radius for all nodes. -/
theorem sum_mul_mem_of_enclosures {n : ℕ} {W I : ℕ → ℝ} {f wl wu : ℕ → ℤ} {D Dw c₀ c₁ e : ℝ}
    (hD : 0 < D) (hDw : 0 < Dw) (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (hI : ∀ j < n, |I j - f j / D| ≤ e)
    (hW : ∀ j < n, wl j / Dw + c₀ ≤ W j ∧ W j ≤ wu j / Dw + c₁) :
    ((weightedLower n wl wu f : ℝ) / Dw + c₀ * posSum n f - c₁ * negSum n f) / D -
          e * (absEndSum n wl wu / Dw + n * c₁) ≤ ∑ j ∈ range n, W j * I j ∧
      ∑ j ∈ range n, W j * I j ≤
        ((weightedUpper n wl wu f : ℝ) / Dw + c₁ * posSum n f - c₀ * negSum n f) / D +
          e * (absEndSum n wl wu / Dw + n * c₁) := by
  have h := sum_mul_mem_of_enclosures_radii (e := fun _ ↦ e) hD hDw hc₀ hc hI hW
  -- the cost of one radius
  have eA : ∑ j ∈ range n, e * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw + c₁) =
      e * (absEndSum n wl wu / Dw + n * c₁) := by
    rw [absEndSum, natSum_eq_sum, Nat.cast_sum]
    simp only [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  simpa only [eA] using h

/-! ### Integers between two ends -/

/-- The lower sum of the products of weights between `wl j` and `wu j` with integers between
`lo j` and `hi j`: at each `j` the smaller of the lower products at `lo j` and at `hi j`. -/
def intervalLower (n : ℕ) (wl wu lo hi : ℕ → ℤ) : ℤ :=
  zSum n fun j ↦
    min (cond (decide (0 ≤ lo j)) (Int.mul (wl j) (lo j)) (Int.mul (wu j) (lo j)))
      (cond (decide (0 ≤ hi j)) (Int.mul (wl j) (hi j)) (Int.mul (wu j) (hi j)))

/-- The upper sum of the products of weights between `wl j` and `wu j` with integers between
`lo j` and `hi j`: at each `j` the larger of the upper products at `lo j` and at `hi j`. -/
def intervalUpper (n : ℕ) (wl wu lo hi : ℕ → ℤ) : ℤ :=
  zSum n fun j ↦
    max (cond (decide (0 ≤ lo j)) (Int.mul (wu j) (lo j)) (Int.mul (wl j) (lo j)))
      (cond (decide (0 ≤ hi j)) (Int.mul (wu j) (hi j)) (Int.mul (wl j) (hi j)))

/-- The lower product of an integer with two ordered ends of a weight is the smaller of the two
products. -/
theorem cond_mul_eq_min {wl wu f : ℤ} (hw : wl ≤ wu) :
    cond (decide (0 ≤ f)) (Int.mul wl f) (Int.mul wu f) = min (wl * f) (wu * f) := by
  by_cases hf : 0 ≤ f
  · rw [decide_eq_true hf, Bool.cond_true]
    exact (min_eq_left (mul_le_mul_of_nonneg_right hw hf)).symm
  · rw [decide_eq_false hf, Bool.cond_false]
    exact (min_eq_right (mul_le_mul_of_nonpos_right hw (not_le.mp hf).le)).symm

/-- The upper product of an integer with two ordered ends of a weight is the larger of the two
products. -/
theorem cond_mul_eq_max {wl wu f : ℤ} (hw : wl ≤ wu) :
    cond (decide (0 ≤ f)) (Int.mul wu f) (Int.mul wl f) = max (wl * f) (wu * f) := by
  by_cases hf : 0 ≤ f
  · rw [decide_eq_true hf, Bool.cond_true]
    exact (max_eq_right (mul_le_mul_of_nonneg_right hw hf)).symm
  · rw [decide_eq_false hf, Bool.cond_false]
    exact (max_eq_left (mul_le_mul_of_nonpos_right hw (not_le.mp hf).le)).symm

/-- **A weighted sum from integer ends of the weights and of the integers near the values, with
a radius for each node.** Let, for every `j < n`, `wl j / Dw ≤ W j ≤ wu j / Dw` and
`|I j - F / D| ≤ e j` for an integer `lo j ≤ F ≤ hi j`, with `D > 0`, `Dw > 0`. Then
`∑_{j < n} W j I j` lies between `intervalLower / Dw / D - ∑_{j < n} e j (A j / Dw)` and
`intervalUpper / Dw / D + ∑_{j < n} e j (A j / Dw)`, where `A j = max |wl j| |wu j|`. It is
`sum_mul_mem_of_enclosures_radii` at the integers `F` with `c₀ = c₁ = 0`; the lower product is
concave in `F` and the upper one convex, so the two programs at the ends enclose its sums. -/
theorem sum_mul_mem_of_intervals_radii {n : ℕ} {W I e : ℕ → ℝ} {lo hi wl wu : ℕ → ℤ}
    {D Dw : ℝ} (hD : 0 < D) (hDw : 0 < Dw)
    (hI : ∀ j < n, ∃ F : ℤ, lo j ≤ F ∧ F ≤ hi j ∧ |I j - F / D| ≤ e j)
    (hW : ∀ j < n, wl j / Dw ≤ W j ∧ W j ≤ wu j / Dw) :
    (intervalLower n wl wu lo hi : ℝ) / Dw / D -
          ∑ j ∈ range n, e j * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw) ≤
        ∑ j ∈ range n, W j * I j ∧
      ∑ j ∈ range n, W j * I j ≤
        (intervalUpper n wl wu lo hi : ℝ) / Dw / D +
          ∑ j ∈ range n, e j * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw) := by
  choose! F hF using hI
  have hW0 : ∀ j < n, wl j / Dw + 0 ≤ W j ∧ W j ≤ wu j / Dw + 0 := fun j hj ↦ by
    rw [add_zero, add_zero]
    exact hW j hj
  have h := sum_mul_mem_of_enclosures_radii (c₀ := 0) (c₁ := 0) hD hDw le_rfl le_rfl
    (fun j hj ↦ (hF j hj).2.2) hW0
  simp only [zero_mul, add_zero, sub_zero] at h
  -- the ends of a weight are ordered
  have hw : ∀ j < n, wl j ≤ wu j := fun j hj ↦ by
    have h2 := mul_le_mul_of_nonneg_right ((hW j hj).1.trans (hW j hj).2) hDw.le
    rw [div_mul_cancel₀ _ hDw.ne', div_mul_cancel₀ _ hDw.ne'] at h2
    exact_mod_cast h2
  -- a product with an integer between two ends is between the products at the ends
  have hmin : ∀ {a x y z : ℤ}, x ≤ z → z ≤ y → min (a * x) (a * y) ≤ a * z := by
    intro a x y z h1 h2
    rcases le_total 0 a with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 ha)
  have hmax : ∀ {a x y z : ℤ}, x ≤ z → z ≤ y → a * z ≤ max (a * x) (a * y) := by
    intro a x y z h1 h2
    rcases le_total 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left h2 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h1 ha).trans (le_max_left _ _)
  have hL : intervalLower n wl wu lo hi ≤ weightedLower n wl wu F := by
    rw [intervalLower, weightedLower, zSum_eq, zSum_eq]
    refine sum_le_sum fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    obtain ⟨h1, h2, -⟩ := hF j hj'
    rw [cond_mul_eq_min (hw j hj'), cond_mul_eq_min (hw j hj'), cond_mul_eq_min (hw j hj')]
    exact le_min ((min_le_min (min_le_left _ _) (min_le_left _ _)).trans (hmin h1 h2))
      ((min_le_min (min_le_right _ _) (min_le_right _ _)).trans (hmin h1 h2))
  have hU : weightedUpper n wl wu F ≤ intervalUpper n wl wu lo hi := by
    rw [intervalUpper, weightedUpper, zSum_eq, zSum_eq]
    refine sum_le_sum fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    obtain ⟨h1, h2, -⟩ := hF j hj'
    rw [cond_mul_eq_max (hw j hj'), cond_mul_eq_max (hw j hj'), cond_mul_eq_max (hw j hj')]
    exact max_le ((hmax h1 h2).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((hmax h1 h2).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
  have hL' : (intervalLower n wl wu lo hi : ℝ) / Dw / D ≤
      (weightedLower n wl wu F : ℝ) / Dw / D :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hL) hDw.le) hD.le
  have hU' : (weightedUpper n wl wu F : ℝ) / Dw / D ≤
      (intervalUpper n wl wu lo hi : ℝ) / Dw / D :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hU) hDw.le) hD.le
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The cost of one radius for all nodes**: `∑_{j < n} e (A j / Dw) = e (A / Dw)` with
`A j = max |wl j| |wu j|` and `A = absEndSum n wl wu`, for all real `e`, `Dw`. -/
theorem sum_const_mul_absEnd (n : ℕ) (wl wu : ℕ → ℤ) (e Dw : ℝ) :
    ∑ j ∈ range n, e * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw) =
      e * (absEndSum n wl wu / Dw) := by
  rw [absEndSum, natSum_eq_sum, Nat.cast_sum, ← mul_sum, ← sum_div]

/-- **A weighted sum from integer ends of the weights and of the integers near the values.**
Let, for every `j < n`, `wl j / Dw ≤ W j ≤ wu j / Dw` and `|I j - F / D| ≤ e` for an integer
`lo j ≤ F ≤ hi j`, with `D > 0`, `Dw > 0`. Then `∑_{j < n} W j I j` lies between
`intervalLower / Dw / D - e absEndSum / Dw` and `intervalUpper / Dw / D + e absEndSum / Dw`.
It is `sum_mul_mem_of_intervals_radii` with one radius for all nodes. -/
theorem sum_mul_mem_of_intervals {n : ℕ} {W I : ℕ → ℝ} {lo hi wl wu : ℕ → ℤ} {D Dw e : ℝ}
    (hD : 0 < D) (hDw : 0 < Dw)
    (hI : ∀ j < n, ∃ F : ℤ, lo j ≤ F ∧ F ≤ hi j ∧ |I j - F / D| ≤ e)
    (hW : ∀ j < n, wl j / Dw ≤ W j ∧ W j ≤ wu j / Dw) :
    (intervalLower n wl wu lo hi : ℝ) / Dw / D - e * (absEndSum n wl wu / Dw) ≤
        ∑ j ∈ range n, W j * I j ∧
      ∑ j ∈ range n, W j * I j ≤
        (intervalUpper n wl wu lo hi : ℝ) / Dw / D + e * (absEndSum n wl wu / Dw) := by
  have h := sum_mul_mem_of_intervals_radii (e := fun _ ↦ e) hD hDw hI hW
  simpa only [sum_const_mul_absEnd] using h

/-! ### Ends with a common factor -/

/-- The product of a weight end chosen by the sign of `x c` is `c` times the product chosen by
the sign of `x`, for `c > 0`. -/
private theorem cond_mul_mul_right (a b x : ℤ) {c : ℤ} (hc : 0 < c) :
    cond (decide (0 ≤ x * c)) (Int.mul a (x * c)) (Int.mul b (x * c)) =
      cond (decide (0 ≤ x)) (Int.mul a x) (Int.mul b x) * c := by
  rw [decide_eq_decide.mpr (mul_nonneg_iff_of_pos_right hc)]
  cases decide (0 ≤ x)
  · exact (mul_assoc b x c).symm
  · exact (mul_assoc a x c).symm

/-- **A common factor of the ends leaves the lower interval sum**: for `c > 0`, the lower sum
with the ends `lo j * c`, `hi j * c` is `c` times the lower sum with the ends `lo j`, `hi j`.
So a kernel adds up the ends without the factor. -/
theorem intervalLower_mul_right (n : ℕ) (wl wu lo hi : ℕ → ℤ) {c : ℤ} (hc : 0 < c) :
    intervalLower n wl wu (fun j ↦ lo j * c) (fun j ↦ hi j * c) =
      intervalLower n wl wu lo hi * c := by
  simp only [intervalLower, zSum_eq, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cond_mul_mul_right _ _ _ hc, cond_mul_mul_right _ _ _ hc, min_mul_of_nonneg _ _ hc.le]

/-- **A common factor of the ends leaves the upper interval sum**: `intervalLower_mul_right`
for `intervalUpper`. -/
theorem intervalUpper_mul_right (n : ℕ) (wl wu lo hi : ℕ → ℤ) {c : ℤ} (hc : 0 < c) :
    intervalUpper n wl wu (fun j ↦ lo j * c) (fun j ↦ hi j * c) =
      intervalUpper n wl wu lo hi * c := by
  simp only [intervalUpper, zSum_eq, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cond_mul_mul_right _ _ _ hc, cond_mul_mul_right _ _ _ hc, max_mul_of_nonneg _ _ hc.le]

/-- A common factor `c > 0` of an integer and of the scale cancels:
`(x c) / Dw / (D c) = x / Dw / D`. -/
private theorem cast_mul_div_div_mul (x : ℤ) {c : ℤ} (hc : 0 < c) (Dw D : ℝ) :
    ((x * c : ℤ) : ℝ) / Dw / (D * c) = (x : ℝ) / Dw / D := by
  rw [div_div, div_div, Int.cast_mul, ← mul_assoc,
    mul_div_mul_right _ _ (Int.cast_pos.mpr hc).ne']

/-- **`sum_mul_mem_of_intervals_radii` with a common factor of the ends.** Let, for every
`j < n`, `wl j / Dw ≤ W j ≤ wu j / Dw` and `|I j - F / (D c)| ≤ e j` for an integer
`lo j * c ≤ F ≤ hi j * c`, with an integer `c > 0`, `D > 0`, `Dw > 0`. Then `∑_{j < n} W j I j`
lies between `intervalLower / Dw / D - ∑_{j < n} e j (A j / Dw)` and
`intervalUpper / Dw / D + ∑_{j < n} e j (A j / Dw)`, with the two programs at the ends `lo j`,
`hi j` and `A j = max |wl j| |wu j|`: the factor `c` of the ends cancels against the scale
(`intervalLower_mul_right`, `intervalUpper_mul_right`). -/
theorem sum_mul_mem_of_intervals_radii_mul_right {n : ℕ} {W I e : ℕ → ℝ}
    {lo hi wl wu : ℕ → ℤ} {c : ℤ} {D Dw : ℝ} (hc : 0 < c) (hD : 0 < D) (hDw : 0 < Dw)
    (hI : ∀ j < n, ∃ F : ℤ, lo j * c ≤ F ∧ F ≤ hi j * c ∧ |I j - F / (D * c)| ≤ e j)
    (hW : ∀ j < n, wl j / Dw ≤ W j ∧ W j ≤ wu j / Dw) :
    (intervalLower n wl wu lo hi : ℝ) / Dw / D -
          ∑ j ∈ range n, e j * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw) ≤
        ∑ j ∈ range n, W j * I j ∧
      ∑ j ∈ range n, W j * I j ≤
        (intervalUpper n wl wu lo hi : ℝ) / Dw / D +
          ∑ j ∈ range n, e j * (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw) := by
  have h := sum_mul_mem_of_intervals_radii (mul_pos hD (Int.cast_pos.mpr hc)) hDw hI hW
  rwa [intervalLower_mul_right _ _ _ _ _ hc, intervalUpper_mul_right _ _ _ _ _ hc,
    cast_mul_div_div_mul _ hc, cast_mul_div_div_mul _ hc] at h

/-! ### Sums in blocks -/

/-- **A sum of integers in blocks**: the sum over `m` blocks of the sums over the `b` indices
`b t, …, b t + b - 1` of a block is the sum over the first `b m` indices
(`CAS.Numerics.sum_range_mul_eq`). The programs `zSum` are recursions on the number of terms, so
a kernel evaluates the left side `m + b` levels deep and the right side `b m` levels deep. -/
theorem zSum_blocks (m b : ℕ) (f : ℕ → ℤ) :
    zSum m (fun t ↦ zSum b fun i ↦ f (b * t + i)) = zSum (b * m) f := by
  simp only [zSum_eq]
  rw [sum_range_mul_eq]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

/-- **A sum of natural numbers in blocks**: `zSum_blocks` for `natSum`. -/
theorem natSum_blocks (m b : ℕ) (f : ℕ → ℕ) :
    natSum m (fun t ↦ natSum b fun i ↦ f (b * t + i)) = natSum (b * m) f := by
  simp only [natSum_eq_sum]
  rw [sum_range_mul_eq]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

/-- `intervalLower` over `b m` indices as a program in `m` blocks of `b` indices. -/
def intervalLowerBlocks (m b : ℕ) (wl wu lo hi : ℕ → ℤ) : ℤ :=
  zSum m fun t ↦ intervalLower b (fun i ↦ wl (b * t + i)) (fun i ↦ wu (b * t + i))
    (fun i ↦ lo (b * t + i)) (fun i ↦ hi (b * t + i))

/-- `intervalUpper` over `b m` indices as a program in `m` blocks of `b` indices. -/
def intervalUpperBlocks (m b : ℕ) (wl wu lo hi : ℕ → ℤ) : ℤ :=
  zSum m fun t ↦ intervalUpper b (fun i ↦ wl (b * t + i)) (fun i ↦ wu (b * t + i))
    (fun i ↦ lo (b * t + i)) (fun i ↦ hi (b * t + i))

/-- `absEndSum` over `b m` indices as a program in `m` blocks of `b` indices. -/
def absEndSumBlocks (m b : ℕ) (wl wu : ℕ → ℤ) : ℕ :=
  natSum m fun t ↦ absEndSum b (fun i ↦ wl (b * t + i)) (fun i ↦ wu (b * t + i))

/-- The block program of `intervalLower` is `intervalLower` over the `b m` indices. -/
theorem intervalLowerBlocks_eq (m b : ℕ) (wl wu lo hi : ℕ → ℤ) :
    intervalLowerBlocks m b wl wu lo hi = intervalLower (b * m) wl wu lo hi :=
  zSum_blocks m b fun j ↦
    min (cond (decide (0 ≤ lo j)) (Int.mul (wl j) (lo j)) (Int.mul (wu j) (lo j)))
      (cond (decide (0 ≤ hi j)) (Int.mul (wl j) (hi j)) (Int.mul (wu j) (hi j)))

/-- The block program of `intervalUpper` is `intervalUpper` over the `b m` indices. -/
theorem intervalUpperBlocks_eq (m b : ℕ) (wl wu lo hi : ℕ → ℤ) :
    intervalUpperBlocks m b wl wu lo hi = intervalUpper (b * m) wl wu lo hi :=
  zSum_blocks m b fun j ↦
    max (cond (decide (0 ≤ lo j)) (Int.mul (wu j) (lo j)) (Int.mul (wl j) (lo j)))
      (cond (decide (0 ≤ hi j)) (Int.mul (wu j) (hi j)) (Int.mul (wl j) (hi j)))

/-- The block program of `absEndSum` is `absEndSum` over the `b m` indices. -/
theorem absEndSumBlocks_eq (m b : ℕ) (wl wu : ℕ → ℤ) :
    absEndSumBlocks m b wl wu = absEndSum (b * m) wl wu :=
  natSum_blocks m b fun j ↦ max (Int.natAbs (wl j)) (Int.natAbs (wu j))

/-! ### The cost of radii that are polynomials in the caps of the nodes -/

/-- The sum over `j < n` of the larger of the absolute values of the two ends `wl j`, `wu j`
times a natural number `c j` (a cap of the node, or a product of two caps). -/
def absEndMulSum (n : ℕ) (wl wu : ℕ → ℤ) (c : ℕ → ℕ) : ℕ :=
  natSum n fun j ↦ Nat.mul (max (Int.natAbs (wl j)) (Int.natAbs (wu j))) (c j)

/-- `absEndSum` is `absEndMulSum` with the factor `1` at every node. -/
theorem absEndMulSum_one (n : ℕ) (wl wu : ℕ → ℤ) :
    absEndMulSum n wl wu (fun _ ↦ 1) = absEndSum n wl wu :=
  congrArg (natSum n)
    (funext fun j ↦ Nat.mul_one (max (Int.natAbs (wl j)) (Int.natAbs (wu j))))

/-- The real value of `absEndMulSum` is the sum over the nodes of the larger absolute end
times the factor of the node. -/
theorem cast_absEndMulSum (n : ℕ) (wl wu : ℕ → ℤ) (c : ℕ → ℕ) :
    (absEndMulSum n wl wu c : ℝ) =
      ∑ j ∈ range n, ((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) * (c j : ℝ) := by
  rw [absEndMulSum, natSum_eq_sum, Nat.cast_sum]
  exact sum_congr rfl fun j _ ↦ by
    rw [show Nat.mul (max (wl j).natAbs (wu j).natAbs) (c j) =
      max (wl j).natAbs (wu j).natAbs * c j from rfl, Nat.cast_mul]

/-- `absEndMulSum` over `b m` indices as a program in `m` blocks of `b` indices. -/
def absEndMulSumBlocks (m b : ℕ) (wl wu : ℕ → ℤ) (c : ℕ → ℕ) : ℕ :=
  natSum m fun t ↦ absEndMulSum b (fun i ↦ wl (b * t + i)) (fun i ↦ wu (b * t + i))
    (fun i ↦ c (b * t + i))

/-- The block program of `absEndMulSum` is `absEndMulSum` over the `b m` indices. -/
theorem absEndMulSumBlocks_eq (m b : ℕ) (wl wu : ℕ → ℤ) (c : ℕ → ℕ) :
    absEndMulSumBlocks m b wl wu c = absEndMulSum (b * m) wl wu c :=
  natSum_blocks m b fun j ↦ Nat.mul (max (Int.natAbs (wl j)) (Int.natAbs (wu j))) (c j)

/-- **The cost of the radii of a pairing of two triples of rows, as four integer sums.** The
radius of the node `j` is `3 (εx sy_j / σy + sx_j / σx εy + 2 εx εy + η (sx_j / σx)(sy_j / σy))`
with natural numbers `sx j`, `sy j` (the caps of the two triples of rows of the node). Its sum
over `j < n` against `A j / Dw`, `A j = max |wl j| |wu j|`, is

`3 (εx / σy ∑ A sy + εy / σx ∑ A sx + 2 εx εy ∑ A + η / σx / σy ∑ A sx sy) / Dw`,

with the four sums as the programs `absEndMulSum` and `absEndSum`. An identity of real
numbers: no sign and no positivity is used. -/
theorem sum_pairRadius_mul_absEnd (n : ℕ) (wl wu : ℕ → ℤ) (sx sy : ℕ → ℕ)
    (εx εy η σx σy Dw : ℝ) :
    ∑ j ∈ range n,
        3 * (εx * (sy j / σy) + sx j / σx * εy + 2 * (εx * εy) +
            η * (sx j / σx * (sy j / σy))) *
          (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw) =
      3 * (εx / σy * absEndMulSum n wl wu sy + εy / σx * absEndMulSum n wl wu sx +
          2 * (εx * εy) * absEndSum n wl wu +
          η / σx / σy * absEndMulSum n wl wu (fun j ↦ Nat.mul (sx j) (sy j))) / Dw := by
  have eA : (absEndSum n wl wu : ℝ) =
      ∑ j ∈ range n, ((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) := by
    rw [absEndSum, natSum_eq_sum, Nat.cast_sum]
  rw [cast_absEndMulSum, cast_absEndMulSum, cast_absEndMulSum, eA, mul_sum, mul_sum, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show Nat.mul (sx j) (sy j) = sx j * sy j from rfl, Nat.cast_mul]
  ring

/-- **The cost of the radii of a triple of rows paired with itself, as three integer sums.**
For one cap `s j`, one scale `σ` and one distance `ε` on both sides the radius of the node `j`
is `3 (2 ε s_j / σ + 2 ε² + η (s_j / σ)²)`, and its sum over `j < n` against `A j / Dw` is

`3 (2 ε / σ ∑ A s + 2 ε² ∑ A + η / σ² ∑ A s²) / Dw`.

It is `sum_pairRadius_mul_absEnd` with equal caps, scales and distances. -/
theorem sum_selfRadius_mul_absEnd (n : ℕ) (wl wu : ℕ → ℤ) (s : ℕ → ℕ) (ε η σ Dw : ℝ) :
    ∑ j ∈ range n,
        3 * (ε * (s j / σ) + s j / σ * ε + 2 * (ε * ε) + η * (s j / σ * (s j / σ))) *
          (((max (wl j).natAbs (wu j).natAbs : ℕ) : ℝ) / Dw) =
      3 * (2 * ε / σ * absEndMulSum n wl wu s + 2 * (ε * ε) * absEndSum n wl wu +
          η / σ / σ * absEndMulSum n wl wu (fun j ↦ Nat.mul (s j) (s j))) / Dw := by
  rw [sum_pairRadius_mul_absEnd n wl wu s s ε ε η σ σ Dw]
  ring

end NavierStokes.Nonuniqueness.Exact.RowPairing
