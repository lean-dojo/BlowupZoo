/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Continuum.Quadrature.GlobalBound
public import Upstream.SymLean.Continuum.Quadrature.PeanoRemainder

/-!
# The seven-point Newton-Cotes rule

## Motivation

The closed Newton-Cotes rule on seven equispaced nodes has the weights
`(41, 216, 27, 272, 27, 216, 41) h/140`. Its classical remainder is `-(9/1400) h⁹ f⁽⁸⁾(ξ)`. Is
that remainder a theorem, with the constant as printed?

## The idea

The rule is exact to degree `7`: degree `6` because it interpolates at seven nodes, and degree
`7` by symmetry. By Peano's remainder (`PeanoRemainder`) its error on a function of class `C⁸` is
the integral of `f⁽⁸⁾` against the Peano kernel `K`. On each of the six cells between the nodes,
`K` is a polynomial of degree `8`. We write that polynomial in the Bernstein basis of the cell:
all `54` coefficients are natural numbers divided by `-2370274099200`, so `K ≤ 0`, and `K < 0`
inside `(0,1)` because the first coefficient of each later cell and the last coefficient of the
first cell are positive. A kernel of one sign gives the remainder in mean value form, and its
integral is the error of the rule on `x⁸/8!`, which is `-1/1567641600` on `[0,1]`. On `[a,b]`
with `h = (b-a)/6` this is `-(9/1400) h⁹`.

## Main results

All of these are about one rule, on every interval `a < b` and for every `f` of class `C⁸`.

* `newtonCotesSevenRule`, `newtonCotesSevenRule.valueOn_eq_formula`: the rule and its formula
  `(h/140)(41 f₀ + 216 f₁ + 27 f₂ + 272 f₃ + 27 f₄ + 216 f₅ + 41 f₆)`.
* `newtonCotesSevenRule.exactUpTo_seven`: exactness to degree `7`.
* `newtonCotesSevenRule.peanoKernel_nonpos`, `newtonCotesSevenRule.peanoKernel_neg`: the sign of
  the Peano kernel on `[0,1]` and on `(0,1)`.
* `newtonCotesSevenRule.exists_integral_eq`: the remainder `-(9/1400) h⁹ f⁽⁸⁾(ξ)` with `ξ` in
  `(a,b)`.
* `newtonCotesSevenRule.norm_integral_sub_valueOn_le`: the bound `(9/1400) h⁹ ‖f⁽⁸⁾‖`.
* `newtonCotesSevenRule.eighthOrder`: the rule as a `PanelRule 8` with denominator
  `1567641600 = 6⁹ · 1400/9`.
* `newtonCotesSevenRule.norm_integral_sub_composite_le`: the composite rule on `N` panels, with
  `h = (b-a)/(6N)`, has error at most `(3/2800) (b-a) h⁸ ‖f⁽⁸⁾‖`.

## Relations

The rule is an instance of `QuadratureRule`, its remainder an instance of
`QuadratureRule.exists_integral_sub_valueOn_eq`, and its panel rule an instance of
`PanelRule.ofPeanoKernel`. `simpsonRule.fourthOrder` (`D = 2880`) is the three-point rule of the
same family, proved there with a kernel written by hand. The composite bound is
`PanelRule.norm_integral_sub_uniformCompositeValue_le` for this rule.

## What stays open

`newtonCotes a b 7` of `NewtonCotes` is the interpolatory rule on the same seven nodes. Both
rules are exact to degree `6` on seven nodes, so they have the same weights, but that equality is
not proved here.

## References

* NIST Digital Library of Mathematical Functions, §3.5 Quadrature, Version 1.2.8 (2026-09-15),
  <https://dlmf.nist.gov/3.5>. §3.5(iv), the closed Newton-Cotes formulas.
* Milton Abramowitz and Irene A. Stegun (eds.), *Handbook of Mathematical Functions*, National
  Bureau of Standards, Washington, 1964. Formula 25.4.16: the seven-point rule with the remainder
  `-(9/1400) h⁹ f⁽⁸⁾(ξ)`.
* Philip J. Davis and Philip Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic
  Press, Orlando, 1984, <https://doi.org/10.1016/C2013-0-10566-1>.
-/

@[expose] public section

open MeasureTheory Set

namespace CAS.Continuum

/-- The closed seven-point Newton-Cotes rule on `[0,1]`: nodes `i/6` and weights
`(41, 216, 27, 272, 27, 216, 41)/840`. -/
noncomputable def newtonCotesSevenRule : QuadratureRule where
  terms :=
    [((41 : ℝ) / 840, 0), ((216 : ℝ) / 840, 1 / 6), ((27 : ℝ) / 840, 2 / 6),
      ((272 : ℝ) / 840, 3 / 6), ((27 : ℝ) / 840, 4 / 6), ((216 : ℝ) / 840, 5 / 6),
      ((41 : ℝ) / 840, 1)]
  nodes_mem_unit := by
    intro term hterm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hterm
    rcases hterm with h | h | h | h | h | h | h <;> subst term <;> norm_num

namespace newtonCotesSevenRule

/-- The seven-point rule has the exact moments of degrees zero through seven. -/
theorem exactUpTo_seven : newtonCotesSevenRule.ExactUpTo 7 := by
  intro k hk
  interval_cases k <;>
    norm_num [QuadratureRule.moment, QuadratureRule.normalizedValue, newtonCotesSevenRule,
      weightedSum]

/-- The moment of degree eight is `4321/38880`, which is `1/9 + 1/38880`: the rule is not exact
to degree eight. -/
theorem moment_eight : newtonCotesSevenRule.moment 8 = 4321 / 38880 := by
  norm_num [QuadratureRule.moment, QuadratureRule.normalizedValue, newtonCotesSevenRule,
    weightedSum]

/-- The rule on `[a,b]` is `(h/140)(41 f₀ + 216 f₁ + 27 f₂ + 272 f₃ + 27 f₄ + 216 f₅ + 41 f₆)`
with `h = (b-a)/6` and `fᵢ = f (a + i h)`. -/
theorem valueOn_eq_formula (f : ℝ → ℝ) (a b : ℝ) :
    newtonCotesSevenRule.valueOn f a b = (b - a) / 6 / 140 *
      (41 * f a + 216 * f (a + (b - a) / 6) + 27 * f (a + 2 * ((b - a) / 6)) +
        272 * f (a + 3 * ((b - a) / 6)) + 27 * f (a + 4 * ((b - a) / 6)) +
        216 * f (a + 5 * ((b - a) / 6)) + 41 * f b) := by
  simp only [QuadratureRule.valueOn, QuadratureRule.termsOn, newtonCotesSevenRule, weightedSum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show a + 0 * (b - a) = a by ring, show a + 1 / 6 * (b - a) = a + (b - a) / 6 by ring,
    show a + 2 / 6 * (b - a) = a + 2 * ((b - a) / 6) by ring,
    show a + 3 / 6 * (b - a) = a + 3 * ((b - a) / 6) by ring,
    show a + 4 / 6 * (b - a) = a + 4 * ((b - a) / 6) by ring,
    show a + 5 / 6 * (b - a) = a + 5 * ((b - a) / 6) by ring,
    show a + 1 * (b - a) = b by ring]
  ring

/-! ### The sign of the Peano kernel -/

/-- The Bernstein coefficients of the Peano kernel of the seven-point rule. On the cell
`[j/6, (j+1)/6]`, with `u = (j + p)/6`, the kernel is
`-(∑ᵢ kernelBernstein j i · pⁱ (1-p)⁸⁻ⁱ)/2370274099200`. Computed in exact rational arithmetic
from the kernel; `peanoKernel_cell` checks every row. -/
def kernelBernstein : Fin 6 → Fin 9 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 82, 47],
    ![47, 670, 4116, 14168, 29680, 38304, 29120, 11824, 1968],
    ![1968, 19664, 84000, 199584, 287280, 255528, 136836, 40392, 5049],
    ![5049, 40392, 136836, 255528, 287280, 199584, 84000, 19664, 1968],
    ![1968, 11824, 29120, 38304, 29680, 14168, 4116, 670, 47],
    ![47, 82, 0, 0, 0, 0, 0, 0, 0]]

/-- The Bernstein polynomial of cell `j` of the kernel, without its sign and denominator. -/
noncomputable def kernelCell (j : Fin 6) (p : ℝ) : ℝ :=
  ∑ i : Fin 9, (kernelBernstein j i : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (8 - (i : ℕ))

/-- **The kernel on a cell.** For `0 ≤ p ≤ 1` and `j = 0, …, 5`, the Peano kernel of the
seven-point rule at `(j + p)/6` is `-kernelCell j p / 2370274099200`. On the cell the truncated
powers of the nodes to the left vanish and the others are powers, so both sides are polynomials
of degree `8` in `p`, and `ring` compares them. -/
theorem peanoKernel_cell (j : Fin 6) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    newtonCotesSevenRule.peanoKernel 7 0 1 (((j : ℕ) + p) / 6) =
      -kernelCell j p / 2370274099200 := by
  rw [QuadratureRule.peanoKernel_zero_one]
  simp only [QuadratureRule.normalizedValue, newtonCotesSevenRule, weightedSum, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, kernelCell, Fin.sum_univ_succ, Fin.sum_univ_zero]
  -- In each cell, decide every truncated power, then compare two polynomials in `p`.
  fin_cases j <;>
  · norm_num [kernelBernstein]
    repeat (first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)])
    norm_num [Nat.factorial]
    ring

/-- The cell polynomials are nonnegative on `[0,1]`: every Bernstein coefficient is a natural
number. -/
theorem kernelCell_nonneg (j : Fin 6) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ kernelCell j p :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- A cell polynomial is positive at `p < 1` when its first coefficient is positive, and at
`p > 0` when its last coefficient is positive. -/
theorem kernelCell_pos (j : Fin 6) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : (p < 1 ∧ 0 < kernelBernstein j 0) ∨ (0 < p ∧ 0 < kernelBernstein j 8)) :
    0 < kernelCell j p := by
  have hterm : ∀ i ∈ Finset.univ, 0 ≤
      (kernelBernstein j i : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (8 - (i : ℕ)) := fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)
  rcases h with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm (Finset.mem_univ 0))
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hc) (by simp)) (pow_pos (sub_pos.mpr hp) _)
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm (Finset.mem_univ 8))
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hc) (pow_pos hp _)) (by simp)

/-- Every point of `[0,1]` lies in a cell: `u = (j + p)/6` with `0 ≤ p ≤ 1`, and `p < 1` unless
`u = 1`. -/
theorem exists_cell {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ (j : Fin 6) (p : ℝ), 0 ≤ p ∧ p ≤ 1 ∧ u = ((j : ℕ) + p) / 6 ∧ (u < 1 → p < 1) := by
  rcases hu1.lt_or_eq with hlt | rfl
  · have h6 : 0 ≤ 6 * u := by positivity
    have hfloor : ⌊6 * u⌋₊ < 6 := (Nat.floor_lt h6).mpr (by push_cast; linarith)
    refine ⟨⟨⌊6 * u⌋₊, hfloor⟩, 6 * u - ⌊6 * u⌋₊, sub_nonneg.mpr (Nat.floor_le h6), ?_, ?_, ?_⟩
    · linarith [Nat.lt_floor_add_one (6 * u)]
    · simp only
      ring
    · intro _
      linarith [Nat.lt_floor_add_one (6 * u)]
  · exact ⟨5, 1, zero_le_one, le_rfl, by norm_num, fun h ↦ absurd h (lt_irrefl _)⟩

/-- **The Peano kernel of the seven-point rule is nonpositive on `[0,1]`.** -/
theorem peanoKernel_nonpos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    newtonCotesSevenRule.peanoKernel 7 0 1 u ≤ 0 := by
  obtain ⟨j, p, hp0, hp1, rfl, -⟩ := exists_cell hu.1 hu.2
  rw [peanoKernel_cell j hp0 hp1]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (kernelCell_nonneg j hp0 hp1))
    (by norm_num)

/-- **The Peano kernel of the seven-point rule is negative on `(0,1)`.** Inside a later cell the
first Bernstein term is positive, and inside the first cell the last one is. -/
theorem peanoKernel_neg {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    newtonCotesSevenRule.peanoKernel 7 0 1 u < 0 := by
  have hfirst : ∀ j : Fin 6, j ≠ 0 → 0 < kernelBernstein j 0 := by decide
  obtain ⟨j, p, hp0, hp1, hup, hlt⟩ := exists_cell hu.1.le hu.2.le
  have hp : p < 1 := hlt hu.2
  rw [hup, peanoKernel_cell j hp0 hp1]
  refine div_neg_of_neg_of_pos (neg_neg_of_pos (kernelCell_pos j hp0 hp1 ?_)) (by norm_num)
  by_cases hj : j = 0
  · subst hj
    refine Or.inr ⟨?_, by decide⟩
    have h := hu.1
    rw [hup] at h
    simpa using h
  · exact Or.inl ⟨hp, hfirst j hj⟩

/-! ### The remainder -/

/-- **The remainder of the seven-point rule.** For `f` of class `C⁸` on `[a,b]`, `a < b`, and
`h = (b-a)/6`, there is `ξ` in `(a,b)` with
`∫ₐᵇ f = (h/140)(41 f₀ + … + 41 f₆) - (9/1400) h⁹ f⁽⁸⁾(ξ)`. This is the mean value form of
Peano's remainder: the kernel is negative on `(0,1)` and its integral is `-1/1567641600`. -/
theorem exists_integral_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 8 f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, ∫ x in a..b, f x = newtonCotesSevenRule.valueOn f a b -
      9 / 1400 * ((b - a) / 6) ^ 9 * iteratedDerivWithin 8 f (Icc a b) ξ := by
  obtain ⟨ξ, hξ, h⟩ := QuadratureRule.exists_integral_sub_valueOn_eq (m := 7) (by norm_num)
    exactUpTo_seven (Or.inl fun u hu ↦ peanoKernel_neg hu) hab hf
  refine ⟨ξ, hξ, ?_⟩
  rw [moment_eight] at h
  norm_num [Nat.factorial] at h
  linear_combination h

/-- The seven-point rule as a panel rule of order `8`. -/
noncomputable def eighthOrder : PanelRule 8 :=
  PanelRule.ofPeanoKernel newtonCotesSevenRule 7 (by norm_num) exactUpTo_seven
    (Or.inl fun _ hu ↦ peanoKernel_nonpos hu) (by rw [moment_eight]; norm_num)

/-- The underlying normalized rule. -/
@[simp]
theorem eighthOrder_rule : eighthOrder.rule = newtonCotesSevenRule :=
  rfl

/-- The one-panel denominator is `1567641600 = 6⁹ · 1400/9`. -/
@[simp]
theorem eighthOrder_denominator : eighthOrder.denominator = 1567641600 := by
  change ((7 + 1).factorial : ℝ) / |newtonCotesSevenRule.moment (7 + 1) - 1 / ((7 : ℕ) + 2 : ℝ)| = _
  rw [moment_eight]
  norm_num [Nat.factorial, abs_of_pos]

/-- **The one-panel bound of the seven-point rule.** For `f` of class `C⁸` on `[a,b]` with
`‖f⁽⁸⁾‖ ≤ M` there, and `h = (b-a)/6`, the error is at most `(9/1400) h⁹ M`. -/
theorem norm_integral_sub_valueOn_le {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 8 f (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖iteratedDerivWithin 8 f (Icc a b) x‖ ≤ M) :
    ‖(∫ x in a..b, f x) - newtonCotesSevenRule.valueOn f a b‖ ≤
      9 / 1400 * ((b - a) / 6) ^ 9 * M := by
  refine (eighthOrder.norm_integral_sub_valueOn_le hab hf hM).trans_eq ?_
  rw [eighthOrder_denominator]
  ring

/-- **The composite seven-point rule.** For `f` of class `C⁸` on `[a,b]` with `‖f⁽⁸⁾‖ ≤ C`
there, the rule on `N ≥ 1` equal panels, that is on `6N` subintervals of width
`h = (b-a)/(6N)`, has error at most `(3/2800) (b-a) h⁸ C`. -/
theorem norm_integral_sub_composite_le {f : ℝ → ℝ} {a b C : ℝ} {N : ℕ} (hab : a < b)
    (hN : 0 < N) (hf : ContDiffOn ℝ 8 f (Icc a b))
    (hC : ∀ x ∈ Icc a b, ‖iteratedDerivWithin 8 f (Icc a b) x‖ ≤ C) :
    ‖(∫ x in a..b, f x) - uniformCompositeValue newtonCotesSevenRule f N a b‖ ≤
      3 / 2800 * (b - a) * ((b - a) / (6 * N)) ^ 8 * C := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine (eighthOrder.norm_integral_sub_uniformCompositeValue_le hab hN hf hC).trans_eq ?_
  rw [eighthOrder_denominator]
  field_simp
  ring

end newtonCotesSevenRule

end CAS.Continuum
