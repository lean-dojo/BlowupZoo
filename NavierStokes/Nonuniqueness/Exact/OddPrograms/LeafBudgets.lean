/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageBudgets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The frequency budgets of the vectors, the leaves and the rows of a stored odd field

## Motivation

The rows in `θ` of the residual table of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) are row expressions in 27 leaves, and other expressions read
further rows of the same field: its values, derivatives and weighted velocity. The radial rule
of the ball family of (4.78) needs a bound by frequency of each of these rows as functions of
`β`. Which band list is a budget of each exact leaf of a field and of each of its row
functions, in terms of the masses of its data rows?

## The idea

Every such row is a series of a list of terms on a family of angular rows, or the sum of two
such series, and the budget of a series of terms is `hasRowBudget_bandPoly_termSeries`
(`StageBudgets.lean`). What is left is to name the terms and the family of each row.

* The series of an exact vector `v` of scalars is the series of its terms `vecTerms v`
  (`rowCombination_vecExact_eq_sum`), so it has the band list `termListBands` of these terms.
* A leaf of a field is the series of the vector `leafVec i` on the family `leafFam i`, and
  for the leaves `0, 1, 2, 24, 25` a second series, of the vector `leafVec₂ i` on the family
  `leafFam₂ i` (`LeafRows.lean`). Its band list `leafBands` is the sum of the two.
* The rows of the values, of the derivatives in `β` and of the weighted velocity of a source
  of the velocity are series of one term on the rows of the component of the source.

Every exponent of a term is at most `2M + 6`: a mode has degree at most `2M + 2` and a
coefficient function at most `4`. So one condition on the number of bands serves all rows. The
masses are asked of the stored pairs of a source and a family (`massPairs`); that the pairs of
a row are stored is decided for each row.

## Main results

All statements about budgets are for every stored odd field with 150 columns whose radial,
swirl and pressure rows are on one grid (`FieldRows`, `PressureRows`), with masses `RowMasses`
for a property `P` that holds on the stored pairs, column norms `ρ` of the 13 families of
exact angular rows on 601 slots, every `|lam| ≤ Λ`, every band width `Δ > 0` and every number
of bands `nb > bandIndex Δ (2M + 6)`. The identities hold for all fields, `lam` and `β`.

* `lt_of_mem_massPairs`, `vecTerms_source_lt`, `bandIndex_sourceDegree_add_coefDegree_lt`: the
  stored pairs, the sources of the vectors, and the band of every exponent.
* `hasRowBudget_bandPoly_termSeries_of_lt` (all lists of terms with sources below `4` and
  pairs with masses, all rows `R` with the column norms of a family): the series of a list of
  terms, with the one condition on `nb`.
* `rowCombination_vecExact_eq_sum`, `hasRowBudget_bandPoly_vecSeries` (all vectors `v`, all
  families whose pairs with the sources of `v` have masses, all rows `R`): the series of an
  exact vector at the scale `22`.
* `secondTerms`, `leafBands`, `residualLeaves_eq_sum_terms`,
  `hasRowBudget_bandPoly_residualLeaves` (fields of the scale `22`, the leaves `i ≤ 12` and
  `24 ≤ i ≤ 26`, every profile): the exact leaf `i` has the budget `bandPoly Δ (leafBands i)`.
* `hasRowBudget_bandPoly_fieldTerm`, `hasRowBudget_bandPoly_stageValueRow` (the three sources
  of the velocity, all coefficient functions and transforms): the series of one term on the
  rows of its component.
* `hasRowBudget_bandPoly_fieldValueRow`, `hasRowBudget_bandPoly_fieldDerivRow`,
  `hasRowBudget_bandPoly_massRow`, `hasRowBudget_bandPoly_fieldWeightedRow`,
  `hasRowBudget_bandPoly_fieldDθRow`, `hasRowBudget_bandPoly_fieldQuotRow` (the three sources
  of the velocity; the quotient row is one row): the rows of the values, of the derivatives in
  `β`, of the weighted velocity, of the weighted derivative, of the derivative in `θ` and of
  the swirl over `sin θ`.
* `sq_smul_pressureGradientRow_zero`, `sq_smul_pressureGradientRow_one`,
  `hasRowBudget_bandPoly_sq_smul_pressureGradientRow`,
  `hasRowBudget_bandPoly_sq_smul_fieldOnlyRow` (fields of the scale `22`): the two parts of the
  pressure gradient are the series of the vectors `15` and `16` on the families `10` and `12`,
  and the field-only rows are the leaves `0, 1, 2`.

## Relations

`hasRowBudget_bandPoly_termSeries`, `vecExact_eq_sum_vecTerms`, `sourceDegree_le`,
`termListBands`, `RowMasses`, `sourceValue` (`StageBudgets.lean`); `vecTerms`, `massPairs`,
`coefDegree`, `sourceCount`, `sourceDegree` (`BudgetPrograms.lean`); `coefFun`
(`ModeBudgets.lean`); `residualLeaves_eq_add_of_moved`,
`residualLeaves_eq_rowCombination_of_rounded`, `residualLeaves_twentySix_eq`,
`fieldWeightedRow_one_eq_scaled`, `fieldDθRow_zero_eq`, `fieldDθRow_one_eq_scaled`,
`four_mul_angularEigenvalue_ne_zero`, `familyLaurent` (`VectorNear.lean`); `leafVec`,
`leafFam`, `leafVec₂`, `leafFam₂` (`LeafRows.lean`); `residualLeaves`, `fieldValueRow`,
`fieldWeightedRow`, `fieldDθRow`, `fieldQuotRow`, `massRow`, `pressureGradientRow`,
`fieldOnlyRow`, `fieldLaurent`, `stageValue`, `columnSum` (`ExactLeaves.lean`);
`rowCombination_rescale`, `rowCombination_congr_left`, `smul_rowCombination`
(`Exact/InverseResidual/OperatorLeafNear.lean`, `OperatorSeriesNear.lean`);
`bandIndex_le_bandIndex` (`BandIndex.lean`); `HasRowBudget.add`, `HasRowBudget.congr`,
`bandPoly_bandAdd` (staged, `FrequencyBudget.lean`, `RowExprBudget.lean`). The size chain of
`LeafSizes.lean` and `LeafNear.lean` bounds the same leaves at one `β`, without frequencies.
`BandMass.lean` has the statements about the leaves, about one term and about the rows of the
weighted velocity and of the derivative with band lists that are read from a stored row
(`hasRowBudget_bandPoly_residualLeaves_of_check` and the statements after it), proved from
`hasRowBudget_bandPoly_termSeries_of_lt`, `residualLeaves_eq_sum_terms` and
`sum_term_mul_familyLaurent_eq_rowCombination` of this module; the budgets of the tables of
the November data are built on those. `TableBudget.lean` uses `hasRowBudget_bandPoly_massRow`.

## What stays open

The leaves `13` to `22` of the profile and the leaf `23` are not in this module: they are in
`ProfileBudgets.lean` and `TableBudget.lean`. The column norms `ρ` and the masses are
hypotheses. The statement about the field-only rows takes a
profile, which the rows do not read, because it is a case of the statement about the leaves.
The two identities of the pressure gradient are about exact rows only and belong next to
`sq_smul_massRow_add_pressureGradientRow_zero` in `VectorNear.lean`. No module uses the
statements of this file about the leaves and the row functions in terms of the masses
(`hasRowBudget_bandPoly_residualLeaves` and the seven statements about the rows of the
values, the derivatives, the weighted derivative, the derivative in `θ`, the quotient, the
pressure gradient and the field-only rows): the instances read their band lists from stored
rows and go through `BandMass.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis Finset
open NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination polarLaurent pressureLaurent)
open NavierStokes.Nonuniqueness.Determinant (pressureDerivLaurent)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

variable {M N K : ℕ} {B : Eigenpair.CandidateCoefficients M 150} {D w d dp : ℕ}
  {rad sw pr : ℕ → ℕ} {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
  {mass : ℕ → ℕ → ℕ → ℕ} {lam : ℝ} {Λ : ℚ} {Δ nb : ℕ}

/-! ### The stored pairs, the sources of the vectors and the bands -/

/-- Every stored pair of a source and a family of angular rows has a source below `4` and a
family below `13`. -/
theorem lt_of_mem_massPairs {c f : ℕ} (h : (c, f) ∈ massPairs) : c < 4 ∧ f < 13 :=
  (by cega : ∀ p ∈ massPairs, p.1 < 4 ∧ p.2 < 13) (c, f) h

/-- The sources of the terms of every exact vector are below `4`. For all `v`; a vector from
the 17th on has no term. -/
theorem vecTerms_source_lt (v : ℕ) : ∀ τ ∈ vecTerms v, τ.2.1 < 4 := by
  rcases Nat.lt_or_ge v 17 with hv | hv
  · interval_cases v <;> cega
  · rw [← Nat.sub_add_cancel hv, show vecTerms (v - 17 + 17) = [] from rfl]
    intro τ hτ
    cases hτ

/-- **Every exponent of a term is in the bands below `nb`.** If the band of the exponent
`2M + 6` is below `nb`, then for every source `c < 4` of a field with `M` radial modes, every
coefficient function `a`, every transform `t` and every data row `k` of the source, the band
of `sourceDegree M c t k + coefDegree a` is below `nb`: a mode has degree at most `2M + 2` and
a coefficient function at most `4`. For every band width. -/
theorem bandIndex_sourceDegree_add_coefDegree_lt (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ}
    (hc : c < 4) (a t : ℕ) {k : ℕ} (hk : k < sourceCount M c) :
    bandIndex Δ (sourceDegree M c t k + coefDegree a) < nb := by
  have ha : coefDegree a ≤ 4 := by
    rcases Nat.lt_or_ge a 15 with h | h
    · interval_cases a <;> decide
    · have h0 : coefDegree (a - 15 + 15) = 0 := rfl
      rw [← Nat.sub_add_cancel h, h0]
      exact Nat.zero_le 4
  have hd := sourceDegree_le (t := t) hc hk
  exact lt_of_le_of_lt (bandIndex_le_bandIndex (by omega)) hnb

/-! ### The series of a list of terms and of an exact vector -/

/-- **The series of a list of terms on a family of angular rows, with one condition on the
number of bands.** Under the hypotheses of `hasRowBudget_bandPoly_termSeries` on the field,
the masses, the rows `R` and `lam`: if the band of the exponent `2M + 6` is below `nb`, the
series of every list `T` of terms `(a, c, t)` with `c < 4` and `P c f` has the budget
`bandPoly Δ (termListBands Δ nb M D g Λ mass T f)`. -/
theorem hasRowBudget_bandPoly_termSeries_of_lt (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass) {f n : ℕ}
    {R : Fin 150 → ℕ → ℝ} (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb)
    (T : List (ℕ × ℕ × ℕ)) (hT : ∀ τ ∈ T, τ.2.1 < 4 ∧ P τ.2.1 f) :
    HasRowBudget n
      (fun β q ↦ ∑ l, (T.map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q)
      (bandPoly Δ (termListBands Δ nb M D g Λ mass T f)) :=
  hasRowBudget_bandPoly_termSeries hB hP hm hR hΛ hΔ T hT fun τ hτ _ hk ↦
    bandIndex_sourceDegree_add_coefDegree_lt hnb (hT τ hτ).1 τ.1 τ.2.2 hk

/-- **The series of an exact vector is the series of its terms.** For every stored odd field,
all `lam`, `β`, every vector `v`, all rows `R` and every slot `q`: the entry `q` of the
combination of the exact vector `v` at the scale `22` with the rows `R` is the sum over the
columns `l` of the sum of the terms of `vecTerms v` at `l` times `R l q`. -/
theorem rowCombination_vecExact_eq_sum {L : ℕ} (B : Eigenpair.CandidateCoefficients M L)
    (lam β : ℝ) (v : ℕ) (R : Fin L → ℕ → ℝ) (q : ℕ) :
    rowCombination (vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) v) R q =
      ∑ l, ((vecTerms v).map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q := by
  rw [rowCombination]
  exact sum_congr rfl fun l _ ↦ by rw [vecExact_eq_sum_vecTerms]

/-- **The series of an exact vector on a family of angular rows, in bands.** Under the
hypotheses of `hasRowBudget_bandPoly_termSeries_of_lt` on the field, the masses, the rows `R`
with the column norms of a family `f`, `lam` and the bands: for every vector `v` whose sources
have masses with the family `f`, the row of the combination of the exact vector `v` at the
scale `22` with the rows `R`, as functions of `β`, has the budget
`bandPoly Δ (termListBands Δ nb M D g Λ mass (vecTerms v) f)`. -/
theorem hasRowBudget_bandPoly_vecSeries (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass) {f n : ℕ}
    {R : Fin 150 → ℕ → ℝ} (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) (v : ℕ)
    (hv : ∀ τ ∈ vecTerms v, P τ.2.1 f) :
    HasRowBudget n
      (fun β ↦ rowCombination
        (vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) v) R)
      (bandPoly Δ (termListBands Δ nb M D g Λ mass (vecTerms v) f)) :=
  (hasRowBudget_bandPoly_termSeries_of_lt hB hP hm hR hΛ hΔ hnb (vecTerms v) fun τ hτ ↦
    ⟨vecTerms_source_lt v τ hτ, hv τ hτ⟩).congr fun q _ β ↦
      rowCombination_vecExact_eq_sum B lam β v R q

/-! ### The leaves of a field -/

/-- The terms of the second series of the leaves `0, 1, 2, 24, 25` of a field: those of the
vectors `7, 9, 11, 15, 16`. No term for the other leaves. -/
def secondTerms : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => vecTerms 7
  | 1 => vecTerms 9
  | 2 => vecTerms 11
  | 24 => vecTerms 15
  | 25 => vecTerms 16
  | _ => []

/-- The band list of the leaf `i` of a field (`i ≤ 12` or `24 ≤ i ≤ 26`): the sum of the band
lists of its series, the terms of the vector `leafVec i` on the family `leafFam i` and the
terms `secondTerms i` on the family `leafFam₂ i`. -/
def leafBands (Δ nb M D g : ℕ) (Λ : ℚ) (mass : ℕ → ℕ → ℕ → ℕ) (i : ℕ) : List ℚ :=
  bandAdd (termListBands Δ nb M D g Λ mass (vecTerms (leafVec i)) (leafFam i))
    (termListBands Δ nb M D g Λ mass (secondTerms i) (leafFam₂ i))

/-- The two families of angular rows of a leaf of a field are among the 13 families. -/
theorem leafFam_lt_of_field {i : ℕ} (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    leafFam i < 13 ∧ leafFam₂ i < 13 := by
  rcases hi with h | ⟨h₁, h₂⟩ <;> interval_cases i <;> decide

/-- **The pairs of a source and a family that the leaves of a field read are stored pairs**:
for the leaves `i ≤ 12` and `24 ≤ i ≤ 26`, the sources of the terms of the vector `leafVec i`
with the family `leafFam i`, and the sources of the terms `secondTerms i` with the family
`leafFam₂ i`. -/
theorem mem_massPairs_of_leaf {i : ℕ} (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    (∀ τ ∈ vecTerms (leafVec i), (τ.2.1, leafFam i) ∈ massPairs) ∧
      ∀ τ ∈ secondTerms i, (τ.2.1, leafFam₂ i) ∈ massPairs := by
  rcases hi with h | ⟨h₁, h₂⟩ <;> interval_cases i <;> cega

/-- **Every exact leaf of a field is the sum of the two series of its terms.** For a stored
odd field of the scale `22` with 150 columns, every profile `A`, all `lam`, `β`, every leaf
`i ≤ 12` or `24 ≤ i ≤ 26` and every slot `q`: the entry `q` of the exact leaf is the series of
the terms of the vector `leafVec i` on the exact rows of the family `leafFam i` plus the
series of the terms `secondTerms i` on the family `leafFam₂ i`; the second series is zero for
the leaves `3` to `12` and `26`. -/
theorem residualLeaves_eq_sum_terms (hscale : B.scale = 22)
    (A : SpectralProfile.CandidateCoefficients N K) (lam β : ℝ) {i : ℕ}
    (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) (q : ℕ) :
    residualLeaves B A lam β i q =
      ∑ l, ((vecTerms (leafVec i)).map fun τ ↦
          coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum *
            familyLaurent 150 (leafFam i) l q +
        ∑ l, ((secondTerms i).map fun τ ↦
          coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum *
            familyLaurent 150 (leafFam₂ i) l q := by
  have hcases : (i ≤ 2 ∨ i = 24 ∨ i = 25) ∨ (3 ≤ i ∧ i ≤ 12) ∨ i = 26 := by omega
  rcases hcases with h | ⟨h3, h12⟩ | rfl
  · -- two series
    have hsec : secondTerms i = vecTerms (leafVec₂ i) := by
      rcases h with h | rfl | rfl
      · interval_cases i <;> rfl
      · rfl
      · rfl
    rw [residualLeaves_eq_add_of_moved B A hscale lam β h, hscale, Pi.add_apply,
      rowCombination_vecExact_eq_sum, rowCombination_vecExact_eq_sum, hsec]
  · -- one series
    have hsec : secondTerms i = [] := by interval_cases i <;> rfl
    rw [residualLeaves_eq_rowCombination_of_rounded B A lam β h3 h12, hscale,
      rowCombination_vecExact_eq_sum, hsec]
    simp only [List.map_nil, List.sum_nil, zero_mul, sum_const_zero, add_zero]
  · -- the leaf `26`: one series
    rw [residualLeaves_twentySix_eq B A hscale lam β, hscale, rowCombination_vecExact_eq_sum,
      show leafVec 26 = 14 from rfl, show leafFam 26 = 6 from rfl,
      show secondTerms 26 = [] from rfl]
    simp only [List.map_nil, List.sum_nil, zero_mul, sum_const_zero, add_zero]

/-- **The exact leaves of a field, in bands.** Let a stored odd field of the scale `22` with
150 columns have its radial, swirl and pressure rows on one grid `2^-D` and masses `RowMasses`
on the grid `2^-g` for a property `P` that holds on the stored pairs `massPairs`. Let `ρ f l`
bound the sum of the absolute values of the exact row `familyLaurent 150 f l` on its 601
slots, for the 13 families, let `|lam| ≤ Λ`, `Δ > 0`, and let the band of the exponent
`2M + 6` be below `nb`. Then for every profile `A` and every leaf `i ≤ 12` or `24 ≤ i ≤ 26`
the row of the exact leaf `residualLeaves B A lam β i`, as functions of `β`, has the budget
`bandPoly Δ (leafBands Δ nb M D g Λ mass i)` on 601 slots. -/
theorem hasRowBudget_bandPoly_residualLeaves (hscale : B.scale = 22)
    (hB : FieldRows B D w d rad sw) (hP : PressureRows B D w dp pr)
    (hm : RowMasses w M rad sw pr ρ g P mass) (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (A : SpectralProfile.CandidateCoefficients N K) (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ)
    (hnb : bandIndex Δ (2 * M + 6) < nb) {i : ℕ} (hi : i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26) :
    HasRowBudget 601 (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (leafBands Δ nb M D g Λ mass i)) := by
  obtain ⟨hf₁, hf₂⟩ := leafFam_lt_of_field hi
  obtain ⟨hp₁, hp₂⟩ := mem_massPairs_of_leaf hi
  have h₁ := hasRowBudget_bandPoly_termSeries_of_lt hB hP hm (hρ _ hf₁) hΛ hΔ hnb
    (vecTerms (leafVec i)) fun τ hτ ↦
      ⟨(lt_of_mem_massPairs (hp₁ τ hτ)).1, hpairs _ _ (hp₁ τ hτ)⟩
  have h₂ := hasRowBudget_bandPoly_termSeries_of_lt hB hP hm (hρ _ hf₂) hΛ hΔ hnb
    (secondTerms i) fun τ hτ ↦
      ⟨(lt_of_mem_massPairs (hp₂ τ hτ)).1, hpairs _ _ (hp₂ τ hτ)⟩
  rw [leafBands, bandPoly_bandAdd]
  exact (h₁.add h₂).congr fun q _ β ↦ residualLeaves_eq_sum_terms hscale A lam β hi q

/-! ### One term of a source of the velocity on the rows of its component -/

/-- **The series of one term of a source of the velocity on the rows of its component.** For
a source `c < 3` of a stored odd field with 150 columns, every coefficient function `a`,
transform `t`, `lam`, `β` and slot `q`: the series of the term `(a, c, t)` on the exact rows
of the family `0`, `3` or `6` of the component `c` is the combination of
`coefFun 22 lam a β` times the first-stage values of the source under the transform with the
angular rows `fieldLaurent 150 c` of the component. For the polar source the factor `4 μ_l`
of its stage cancels against the rows over `4 μ_l`. -/
theorem sum_term_mul_familyLaurent_eq_rowCombination {c : ℕ} (hc : c < 3) (a t : ℕ)
    (lam β : ℝ) (q : ℕ) :
    ∑ l, ([(a, c, t)].map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum *
          familyLaurent 150 (List.getD [0, 3, 6] c 0) l q =
      rowCombination (fun l ↦ coefFun 22 lam a β * stageValue B c (stageKind t) l β)
        (fieldLaurent 150 c) q := by
  interval_cases c
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show fieldLaurent 150 1 = polarLaurent 150 from rfl,
      rowCombination_rescale (fun l ↦ four_mul_angularEigenvalue_ne_zero l)]
    refine sum_congr rfl fun l _ ↦ ?_
    change coefFun 22 lam a β *
        (4 * angularEigenvalue l * stageValue B 1 (stageKind t) l β) *
          ((1 / (4 * angularEigenvalue l)) • polarLaurent 150 l) q =
      4 * angularEigenvalue l * (coefFun 22 lam a β * stageValue B 1 (stageKind t) l β) *
        ((1 / (4 * angularEigenvalue l)) • polarLaurent 150 l) q
    ring
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl

/-- **One term of a source of the velocity on the rows of its component, in bands.** Under the
hypotheses of `hasRowBudget_bandPoly_residualLeaves` on the field, the masses, the column
norms, `lam` and the bands (any scale of the field): for a source `c < 3`, every coefficient
function `a` and every transform `t`, the row of the combination of `coefFun 22 lam a β` times
the first-stage values `stageValue B c (stageKind t)` with the angular rows of the component
`c`, as functions of `β`, has the budget of the band list of the one term `(a, c, t)` on the
family `0`, `3` or `6` of the component. -/
theorem hasRowBudget_bandPoly_fieldTerm (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ} (hc : c < 3)
    (a t : ℕ) :
    HasRowBudget 601
      (fun β ↦ rowCombination
        (fun l ↦ coefFun 22 lam a β * stageValue B c (stageKind t) l β) (fieldLaurent 150 c))
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(a, c, t)] (List.getD [0, 3, 6] c 0))) := by
  have h : List.getD [0, 3, 6] c 0 < 13 ∧ (c, List.getD [0, 3, 6] c 0) ∈ massPairs := by
    interval_cases c <;> cega
  refine (hasRowBudget_bandPoly_termSeries_of_lt hB hP hm (hρ _ h.1) hΛ hΔ hnb [(a, c, t)]
    fun τ hτ ↦ ?_).congr fun q _ β ↦
      (sum_term_mul_familyLaurent_eq_rowCombination hc a t lam β q).symm
  obtain rfl := List.mem_singleton.mp hτ
  exact ⟨hc.trans (by decide), hpairs _ _ h.2⟩

/-- **The rows of a transform of a source of the velocity, in bands.** Under the hypotheses
of `hasRowBudget_bandPoly_fieldTerm`: for a source `c < 3` and every transform `t`, the row of
the combination of the first-stage values `stageValue B c (stageKind t)` with the angular rows
of the component `c` has the budget of the band list of the term `(0, c, t)` on the family
`0`, `3` or `6`. The transform `0` gives the rows of the values, `1` the rows of the
derivative in `β`. -/
theorem hasRowBudget_bandPoly_stageValueRow (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ} (hc : c < 3)
    (t : ℕ) :
    HasRowBudget 601
      (fun β ↦ rowCombination (stageValue B c (stageKind t) · β) (fieldLaurent 150 c))
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(0, c, t)] (List.getD [0, 3, 6] c 0))) :=
  (hasRowBudget_bandPoly_fieldTerm hB hP hm hpairs hρ hΛ hΔ hnb hc 0 t).congr fun q _ _ ↦
    congrFun (rowCombination_congr_left (fun _ ↦ (one_mul _).symm) _) q

/-! ### The row functions of a field -/

/-- **The rows of the values of a source of the velocity, in bands**: for `c < 3` the row
`fieldValueRow B c β` has the budget of the band list of the term `(0, c, 0)` on the family
`0`, `3` or `6`. Under the hypotheses of `hasRowBudget_bandPoly_fieldTerm`. -/
theorem hasRowBudget_bandPoly_fieldValueRow (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ}
    (hc : c < 3) :
    HasRowBudget 601 (fun β ↦ fieldValueRow B c β)
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(0, c, 0)] (List.getD [0, 3, 6] c 0))) :=
  (hasRowBudget_bandPoly_stageValueRow hB hP hm hpairs hρ hΛ hΔ hnb hc 0).congr
    fun _ _ _ ↦ rfl

/-- **The rows of the derivative in `β` of a source of the velocity, in bands**: for `c < 3`
the row of the combination of the first-stage values of the derivative with the angular rows
of the component has the budget of the band list of the term `(0, c, 1)` on the family `0`,
`3` or `6`. Under the hypotheses of `hasRowBudget_bandPoly_fieldTerm`. -/
theorem hasRowBudget_bandPoly_fieldDerivRow (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ}
    (hc : c < 3) :
    HasRowBudget 601
      (fun β ↦ rowCombination (stageValue B c .deriv · β) (fieldLaurent 150 c))
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(0, c, 1)] (List.getD [0, 3, 6] c 0))) :=
  (hasRowBudget_bandPoly_stageValueRow hB hP hm hpairs hρ hΛ hΔ hnb hc 1).congr
    fun _ _ _ ↦ rfl

/-- **The rows of the weighted velocity of a source, in bands**: for `c < 3` the row
`massRow B c β` of `sin β` times the quotient by `cos β` of the source has the budget of the
band list of the term `(14, c, 4)` on the family `0`, `3` or `6`. Under the hypotheses of
`hasRowBudget_bandPoly_fieldTerm`. -/
theorem hasRowBudget_bandPoly_massRow (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ}
    (hc : c < 3) :
    HasRowBudget 601 (fun β ↦ massRow B c β)
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(14, c, 4)] (List.getD [0, 3, 6] c 0))) :=
  (hasRowBudget_bandPoly_fieldTerm hB hP hm hpairs hρ hΛ hΔ hnb hc 14 4).congr
    fun _ _ _ ↦ rfl

/-- **The rows of the weighted derivative of a source of the velocity, in bands**: for
`c < 3` the row `fieldWeightedRow B c β` of `cos β ∂_β U - sin β U` has the budget of the band
list of the terms of the vector `3 + c` on the family `0`, `3` or `6`. Under the hypotheses of
`hasRowBudget_bandPoly_fieldTerm`. -/
theorem hasRowBudget_bandPoly_fieldWeightedRow (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ}
    (hc : c < 3) :
    HasRowBudget 601 (fun β ↦ fieldWeightedRow B c β)
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass (vecTerms (3 + c)) (List.getD [0, 3, 6] c 0))) := by
  have h : List.getD [0, 3, 6] c 0 < 13 ∧
      ∀ τ ∈ vecTerms (3 + c), (τ.2.1, List.getD [0, 3, 6] c 0) ∈ massPairs := by
    interval_cases c <;> cega
  refine (hasRowBudget_bandPoly_vecSeries hB hP hm (hρ _ h.1) hΛ hΔ hnb (3 + c) fun τ hτ ↦
    hpairs _ _ (h.2 τ hτ)).congr fun q _ β ↦ congrFun ?_ q
  interval_cases c
  · rfl
  · exact fieldWeightedRow_one_eq_scaled B β
  · rfl

/-- **The rows of the derivative in `θ` of a source of the velocity, in bands**: for `c < 3`
the row `fieldDθRow B c β` has the budget of the band list of the term `(0, c, 0)` on the
family `1`, `4` or `7` of the derivatives in `θ` of the angular rows. Under the hypotheses of
`hasRowBudget_bandPoly_fieldTerm`. -/
theorem hasRowBudget_bandPoly_fieldDθRow (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ}
    (hc : c < 3) :
    HasRowBudget 601 (fun β ↦ fieldDθRow B c β)
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(0, c, 0)] (List.getD [1, 4, 7] c 0))) := by
  have h : List.getD [1, 4, 7] c 0 < 13 ∧
      ∀ τ ∈ vecTerms c, (τ.2.1, List.getD [1, 4, 7] c 0) ∈ massPairs := by
    interval_cases c <;> cega
  have hv : vecTerms c = [(0, c, 0)] := by interval_cases c <;> rfl
  rw [← hv]
  refine (hasRowBudget_bandPoly_vecSeries hB hP hm (hρ _ h.1) hΛ hΔ hnb c fun τ hτ ↦
    hpairs _ _ (h.2 τ hτ)).congr fun q _ β ↦ congrFun ?_ q
  interval_cases c
  · exact fieldDθRow_zero_eq B β
  · exact fieldDθRow_one_eq_scaled B β
  · rfl

/-- **The row of the swirl over `sin θ`, in bands**: the row `fieldQuotRow B β` has the budget
of the band list of the term `(0, 2, 0)` on the family `8` of the quotients by `sin θ`. Under
the hypotheses of `hasRowBudget_bandPoly_fieldTerm`. -/
theorem hasRowBudget_bandPoly_fieldQuotRow (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) :
    HasRowBudget 601 (fun β ↦ fieldQuotRow B β)
      (bandPoly Δ (termListBands Δ nb M D g Λ mass [(0, 2, 0)] 8)) :=
  (hasRowBudget_bandPoly_vecSeries hB hP hm (hρ 8 (by decide)) hΛ hΔ hnb 2 fun τ hτ ↦
    hpairs _ _ ((by cega : ∀ τ ∈ vecTerms 2, (τ.2.1, 8) ∈ massPairs) τ hτ)).congr
      fun _ _ _ ↦ rfl

/-! ### The pressure gradient and the field-only rows -/

/-- **The radial pressure gradient as a series of an exact vector.** For a stored odd field of
the scale `22` with 150 columns, all `lam` and `β`: `B.scale ^ 2` times the radial component of
the weighted pressure gradient is the combination of the exact vector `15` with the rows
`cos ((2l+1)θ)` of the family `10`. -/
theorem sq_smul_pressureGradientRow_zero (hscale : B.scale = 22) (lam β : ℝ) :
    B.scale ^ 2 • pressureGradientRow B 0 β =
      rowCombination (vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) 15)
        (familyLaurent 150 10) := by
  have e : pressureGradientRow B 0 β = (1 / B.scale) • rowCombination (fun l ↦
      Real.sin β * Real.cos β * columnSum B.pressure evenModeDeriv l β -
        Real.sin β ^ 2 * columnSum B.pressure evenMode l β) (pressureLaurent 150) := rfl
  have e' : rowCombination (vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) 15)
      (familyLaurent 150 10) = rowCombination (fun l ↦
        Real.sin β * (22 * Real.cos β * columnSum B.pressure evenModeDeriv l β) -
          Real.sin β ^ 2 * (22 * columnSum B.pressure evenMode l β)) (pressureLaurent 150) :=
    rfl
  rw [e, e', smul_smul, smul_rowCombination (B.scale ^ 2 * (1 / B.scale)), hscale]
  exact rowCombination_congr_left (fun l ↦ by ring) _

/-- **The polar pressure gradient as a series of an exact vector.** For a stored odd field of
the scale `22` with 150 columns, all `lam` and `β`: `B.scale ^ 2` times the polar component of
the weighted pressure gradient is the combination of the exact vector `16` with the rows
`-(2l+1) sin ((2l+1)θ)` of the family `12`. -/
theorem sq_smul_pressureGradientRow_one (hscale : B.scale = 22) (lam β : ℝ) :
    B.scale ^ 2 • pressureGradientRow B 1 β =
      rowCombination (vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) 16)
        (familyLaurent 150 12) := by
  have e : pressureGradientRow B 1 β = (1 / B.scale) • rowCombination
      (fun l ↦ columnSum B.pressure evenMode l β) (pressureDerivLaurent 150) := rfl
  have e' : rowCombination (vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) 16)
      (familyLaurent 150 12) = rowCombination
        (fun l ↦ 22 * columnSum B.pressure evenMode l β) (pressureDerivLaurent 150) := rfl
  rw [e, e', smul_smul, smul_rowCombination (B.scale ^ 2 * (1 / B.scale)), hscale]
  exact rowCombination_congr_left (fun l ↦ by ring) _

/-- **The two parts of the pressure gradient, in bands**: for a field of the scale `22` and
`c < 2`, the row `B.scale ^ 2 • pressureGradientRow B c β` has the budget of the band list of
the terms of the vector `15 + c` on the family `10 + 2c`, that is of the vector `15` on the
family `10` for the radial part and of the vector `16` on the family `12` for the polar part.
Under the hypotheses of `hasRowBudget_bandPoly_fieldTerm`. -/
theorem hasRowBudget_bandPoly_sq_smul_pressureGradientRow (hscale : B.scale = 22)
    (hB : FieldRows B D w d rad sw) (hP : PressureRows B D w dp pr)
    (hm : RowMasses w M rad sw pr ρ g P mass) (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ}
    (hc : c < 2) :
    HasRowBudget 601 (fun β ↦ B.scale ^ 2 • pressureGradientRow B c β)
      (bandPoly Δ (termListBands Δ nb M D g Λ mass (vecTerms (15 + c)) (10 + 2 * c))) := by
  have h : 10 + 2 * c < 13 ∧ ∀ τ ∈ vecTerms (15 + c), (τ.2.1, 10 + 2 * c) ∈ massPairs := by
    interval_cases c <;> cega
  refine (hasRowBudget_bandPoly_vecSeries hB hP hm (hρ _ h.1) hΛ hΔ hnb (15 + c) fun τ hτ ↦
    hpairs _ _ (h.2 τ hτ)).congr fun q _ β ↦ congrFun ?_ q
  interval_cases c
  · exact sq_smul_pressureGradientRow_zero hscale lam β
  · exact sq_smul_pressureGradientRow_one hscale lam β

/-- **The field-only rows, in bands**: for a field of the scale `22` and `c < 3`, the row
`B.scale ^ 2 • fieldOnlyRow B c β` of the drift and the Laplacians has the budget
`bandPoly Δ (leafBands Δ nb M D g Λ mass c)`. It is the leaf `c` of every profile `A`, which
the row does not read: the case `i = c` of `hasRowBudget_bandPoly_residualLeaves`. -/
theorem hasRowBudget_bandPoly_sq_smul_fieldOnlyRow (hscale : B.scale = 22)
    (hB : FieldRows B D w d rad sw) (hP : PressureRows B D w dp pr)
    (hm : RowMasses w M rad sw pr ρ g P mass) (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (A : SpectralProfile.CandidateCoefficients N K) (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ)
    (hnb : bandIndex Δ (2 * M + 6) < nb) {c : ℕ} (hc : c < 3) :
    HasRowBudget 601 (fun β ↦ B.scale ^ 2 • fieldOnlyRow B c β)
      (bandPoly Δ (leafBands Δ nb M D g Λ mass c)) := by
  have h := hasRowBudget_bandPoly_residualLeaves hscale hB hP hm hpairs hρ A hΛ hΔ hnb
    (i := c) (Or.inl (by omega))
  interval_cases c <;> exact h

/-! ### The size of a combination of rows as a case -/

/-- `InverseResidual.sum_abs_rowCombination_le` (`Exact/InverseResidual/RowPerturbation.lean`)
from the general statement `sum_abs_sum_mul_le_sum_abs_mul_sum_abs` of
`FrequencyBudgetBands.lean`, at all columns and the first `n` slots. -/
example : type_of% @sum_abs_rowCombination_le := fun H K n ↦
  sum_abs_sum_mul_le_sum_abs_mul_sum_abs Finset.univ (Finset.range n) H K

end NavierStokes.Nonuniqueness.Exact.OddPrograms
