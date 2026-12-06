/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowFinal
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientPartialSums
public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal
public import Upstream.SymLean.Numerics.StoredMultiple

/-!
# The sum of the gradient rows of stored odd fields against the stored values of the batches

## Motivation

The gradient bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)
needs a matrix above the Gram matrix of the gradients of the odd inverse fields. The kernel
checks the gradient rows of `n` stored odd fields in batches of four `β` rows: the partial sum
`gradientPartialOf` of a batch against stored integers (`rowPartialCheckOf`). The bound of the
gradient form has the sum `gradientRowSum` over all the rows `a ≤ N` of the trapezoid rule. How
far is that sum from the stored values, for every rule and every number of batches?

## The idea

The row weight `trapezoidRowWeight N a` is zero for `a > N`. So for every number `nb` of
batches with `N < 4 nb` the sum over the rows `a ≤ N` is the sum over the rows `a < 4 nb`, and
that is the sum of the partial sums of the `nb` batches of four rows. A passing check puts a
partial sum within `2^r` of `2^r` times its stored value, entry by entry. The errors add: the
total is within `nb · 2^r` of `2^r` times the sum of the stored values. For `n` fields an
entrywise error `e` moves the quadratic form by at most `n e |c|²`.

## Main results

* `FiniteRank.storedGram` (definition; scope: all numbers `nb` of batches and `n` of fields,
  all stored values): the sum over the batches of the stored values of an entry.
  `storedGramOf` is the case of 76 batches, by definition; the link is an `example`.
* `FiniteRank.abs_sum_sub_storedGram_le` (all `n`, `r`, `nb`, all partial sums `P t`, all
  stored values that pass the `nb` checks, all entries `i, j < n`): the sum of the partial sums
  is within `nb · 2^r` of `2^r` times the stored matrix. The mass statement
  `abs_rowSumOf_sub_le` is the case of its 76 batches; the link is an `example`.
* `gradientRowSum_eq_sum_gradientPartialOf` (all tables `T`, rules `N`, numbers `M` of radial
  modes, literals, data rows, widths `w`, roundings `r`, all `nb` with `N < 4 nb`, all
  entries): the sum over the rows `a ≤ N` is the sum of the partial sums of the `nb` batches.
* `abs_gradientRowSum_sub_le` (the same scope, all `n`, all stored values that pass the `nb`
  checks at `r = 192`, all entries `i, j < n`): `gradientRowSum` is within `nb · 2¹⁹²` of
  `2¹⁹²` times the stored matrix.
* `gradientRowSum_form_le` (the same scope, all `c`): `cᵀ (gradientRowSum) c ≤
  2¹⁹² (cᵀ G c + n nb |c|²)` with the stored matrix `G = storedGram nb n sums`.

## Relations

Uses `gradientRowSum` and `trapezoidRowWeight_of_lt` (`GradientRowFinal.lean`),
`gradientPartialOf` (`GradientPrograms.lean`), `gradientPartialOf_eq_sum`
(`GradientPartialSums.lean`), `rowPartialCheckOf` (`Exact/Trial/MassRowPrograms.lean`),
`abs_sub_le_of_rowPartialCheckOf` (`Exact/Trial/MassRows.lean`), `storedGramOf` and
`form_le_of_abs_sub_stored_le` (`Exact/Trial/MassFinal.lean`), level 8's
`sum_range_four_mul` (`Profile/FiniteRank/MassBound.lean`) and
`CAS.Numerics.abs_sum_sub_mul_sum_le` (`Upstream/SymLean/Numerics/StoredMultiple.lean`), of
which `abs_sum_sub_storedGram_le` is an instance. The twins are `abs_rowSumOf_sub_le`
and `rowSumOf_form_le` for the mass rows (`Exact/Trial/MassFinal.lean`), and
`abs_gradRowSumOf_sub_le` and `gradRowSumOf_form_le` for the even gradient rows
(`Exact/Trial/GradRowSums.lean`). `Exact/OddFields/GradientFinal.lean` uses
`gradientRowSum_form_le` and `storedGram` for the bound of the gradient form of a family
(`sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored`).

## What stays open

The stored values and their checks are hypotheses: a family of batches provides them. No
statement here says what `gradientRowSum` bounds; that is
`sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram` (`GradientRowFinal.lean`). The
form is bounded from above only. The step that the distances of the batches add up is a
general lemma now, `CAS.Numerics.abs_sum_sub_mul_sum_le`: this module and
`ExactCert/OddFields/CrossFinal.lean` use it. Three statements prove the same step for their
own sums and are kept as they are, so that the released proof stays as published:
`abs_rowSumOf_sub_le` (`Exact/Trial/MassFinal.lean`), `abs_gradRowSumOf_sub_le`
(`Exact/Trial/GradRowSums.lean`) and level 8's `abs_evenMassRowSum_sub_le`
(`Profile/FiniteRank/EvenMass/Final.lean`). The first is
linked with `abs_sum_sub_storedGram_le` by an `example` here. The second is not linked here,
because its module is not imported: its stored matrix `storedGradOf n sums` is
`storedGram 302 n` of the values `sums (a + 1)`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-! ### The stored matrix of any number of batches -/

/-- The stored matrix of `n` fields from `nb` batches: the sum over the batches of the signed
slots of width `128` of the stored values, slot `n i + j`. `storedGramOf` is the case of 76
batches. -/
def storedGram (nb n : ℕ) (sums : ℕ → ℕ) (i j : ℕ) : ℤ :=
  ∑ t ∈ range nb, signedSlot 128 (n * i + j) (sums t)

/-- The stored matrix `storedGramOf` of the mass rows is `storedGram` for 76 batches, by
definition. -/
example (n : ℕ) (sums : ℕ → ℕ) (i j : ℕ) : storedGramOf n sums i j = storedGram 76 n sums i j :=
  rfl

/-- **A sum of checked partial sums against the stored matrix**, for every number `n` of
fields, every `r`, every number `nb` of batches and all partial sums `P t`: if for every batch
`t < nb` the partial sums `P t` pass the check `rowPartialCheckOf n r` against the stored value
`sums t`, then for all `i, j < n` the sum `∑_{t < nb} P t i j` is within `nb · 2^r` of `2^r`
times `storedGram nb n sums i j`. Each batch is within `2^r` by its check
(`abs_sub_le_of_rowPartialCheckOf`), and the errors add
(`CAS.Numerics.abs_sum_sub_mul_sum_le` for the unit `2^r`). -/
theorem abs_sum_sub_storedGram_le {n r nb : ℕ} {sums : ℕ → ℕ} {P : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ t < nb, rowPartialCheckOf n r (fun m ↦ signedSlot 128 m (sums t)) (P t) = true)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    |(∑ t ∈ range nb, P t i j) - 2 ^ r * storedGram nb n sums i j| ≤ nb * 2 ^ r :=
  abs_sum_sub_mul_sum_le (P := fun t ↦ P t i j)
    (s := fun t ↦ signedSlot 128 (n * i + j) (sums t)) (u := 2 ^ r)
    fun t ht ↦ abs_sub_le_of_rowPartialCheckOf (h t ht) hi hj

/-- The mass statement `abs_rowSumOf_sub_le` is `abs_sum_sub_storedGram_le` for the 76 batches
of the mass rows: the rows `1 ≤ a ≤ 303` are the 76 ranges of `sum_range_303_eq_ranges`, and
the sum over a range is `rowPartialOf` (`rowPartialOf_eq_sum`). The type is that of the mass
theorem. -/
example : type_of% @abs_rowSumOf_sub_le := by
  intro n r lit X Mcol sums h i j hi hj
  have hs : rowSumOf lit X Mcol i j =
      ∑ t ∈ range 76, rowPartialOf lit X Mcol (1 + 4 * t) (massRangeCount t) i j := by
    rw [rowSumOf, sum_range_303_eq_ranges (fun a ↦ (massRowWeight lit a : ℤ) *
      rowGramOf (fun j k ↦ X j k a) Mcol i j)]
    exact sum_congr rfl fun t _ ↦
      (rowPartialOf_eq_sum lit X Mcol (1 + 4 * t) (massRangeCount t) i j).symm
  rw [hs]
  exact_mod_cast abs_sum_sub_storedGram_le h hi hj

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank

/-! ### The sum over the rows of the rule is the sum of the batches -/

/-- **The batches of four rows add up to the sum over the rows of the rule**, for every table
`T`, every rule `N`, all data and every number `nb` of batches with `N < 4 nb`:
`gradientRowSum … i j = ∑_{t < nb} gradientPartialOf … (4 t) 4 i j`. The rows `N < a < 4 nb` of
the last batches have the weight `trapezoidRowWeight N a = 0` (`trapezoidRowWeight_of_lt`), the
rows `a < 4 nb` are the `nb` blocks of four (`sum_range_four_mul`), and the sum over a block is
the partial sum of the batch (`gradientPartialOf_eq_sum`). -/
theorem gradientRowSum_eq_sum_gradientPartialOf (T N M lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (w r : ℕ)
    {nb : ℕ} (hnb : N < 4 * nb) (i j : ℕ) :
    gradientRowSum T N M lit rad sw w r i j =
      ∑ t ∈ range nb, gradientPartialOf T N M lit rad sw w r (4 * t) 4 i j := by
  have hsub : range (N + 1) ⊆ range (4 * nb) := Finset.range_subset_range.2 (by omega)
  rw [gradientRowSum]
  refine (Finset.sum_subset hsub fun a _ ha ↦ ?_).trans ?_
  · have hlt : N < a := by
      rw [mem_range] at ha
      omega
    rw [trapezoidRowWeight_of_lt hlt, Nat.cast_zero, zero_mul]
  · rw [sum_range_four_mul]
    exact sum_congr rfl fun t _ ↦
      (gradientPartialOf_eq_sum T N M lit rad sw w r (4 * t) 4 i j).symm

/-! ### The sum over the rows against the stored values -/

/-- **The sum of the gradient rows is within `nb · 2¹⁹²` of the stored values**, for every
table, rule and data, every number `n` of fields and every number `nb` of batches with
`N < 4 nb`: if every batch `t < nb` of the four rows `4t, …, 4t + 3` passes its check
`rowPartialCheckOf n 192` against the stored value `sums t`, then for all `i, j < n`
`|gradientRowSum … i j - 2¹⁹² · storedGram nb n sums i j| ≤ nb · 2¹⁹²`. The sum is the sum of
the batches (`gradientRowSum_eq_sum_gradientPartialOf`), and each batch is within `2¹⁹²` by its
check (`abs_sum_sub_storedGram_le`). -/
theorem abs_gradientRowSum_sub_le {T N M lit : ℕ} {rad sw : ℕ → ℕ → ℕ} {w r n nb : ℕ}
    (hnb : N < 4 * nb) {sums : ℕ → ℕ}
    (h : ∀ t < nb, rowPartialCheckOf n 192 (fun m ↦ signedSlot 128 m (sums t))
      (gradientPartialOf T N M lit rad sw w r (4 * t) 4) = true)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    |gradientRowSum T N M lit rad sw w r i j - 2 ^ 192 * storedGram nb n sums i j| ≤
      (nb : ℤ) * 2 ^ 192 := by
  rw [gradientRowSum_eq_sum_gradientPartialOf T N M lit rad sw w r hnb]
  exact abs_sum_sub_storedGram_le h hi hj

/-- **The form of the sum of the gradient rows from the stored values**, for every table, rule
and data, every number `n` of fields, every number `nb` of batches with `N < 4 nb`, stored
values `sums` that pass the `nb` checks `rowPartialCheckOf n 192` of the batches of four rows,
and every `c`: `∑ cᵢ cⱼ gradientRowSum … i j ≤ 2¹⁹² (∑ G i j cᵢ cⱼ + n nb |c|²)` with the
stored matrix `G = storedGram nb n sums`. The entries are within `nb · 2¹⁹²`
(`abs_gradientRowSum_sub_le`), and there are `n` fields (`form_le_of_abs_sub_stored_le`). The
bound is from above only. -/
theorem gradientRowSum_form_le {T N M lit : ℕ} {rad sw : ℕ → ℕ → ℕ} {w r n nb : ℕ}
    (hnb : N < 4 * nb) {sums : ℕ → ℕ}
    (h : ∀ t < nb, rowPartialCheckOf n 192 (fun m ↦ signedSlot 128 m (sums t))
      (gradientPartialOf T N M lit rad sw w r (4 * t) 4) = true) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * (gradientRowSum T N M lit rad sw w r i j : ℝ) ≤
      2 ^ 192 * (∑ i : Fin n, ∑ j : Fin n, (storedGram nb n sums i j : ℝ) * c i * c j +
        ((n : ℝ) * nb) * ∑ j, c j ^ 2) :=
  form_le_of_abs_sub_stored_le (N := nb)
    (fun _ hi _ hj ↦ abs_gradientRowSum_sub_le hnb h hi hj) rfl c

end NavierStokes.Nonuniqueness.Exact.OddFields
