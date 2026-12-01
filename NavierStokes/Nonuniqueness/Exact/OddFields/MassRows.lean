/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.FiniteRank.MassRowForms
public import NavierStokes.Nonuniqueness.Exact.OddFields.AngularMatrix
public import NavierStokes.Nonuniqueness.Exact.OddFields.ColumnSums
public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal

/-!
# The mass form of a family of stored odd fields from rounded first-stage rows

## Motivation

(4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a matrix above
the mass Gram matrix `H i j = ∫ ⟨Φ_i, Φ_j⟩` of the 25 odd inverse fields in the order of
quadratic forms. The kernel computes integer row Gram matrices from rounded first-stage rows
(`Exact/OddFields/StagePrograms.lean`). Which bound of the mass form of a family of stored odd
fields do these matrices give?

## The idea

The mass Gram matrix of the fields is `4π s³` times the node Gram matrix of their six weighted
tables for positive weights (`integral_inner_cartesianVelocity_eq_nodeGramOf`). The node values
of the rounded rows are sums over the columns of rounded slots times scaled angular parts. For
each `β` row and each component, the sine rule in `θ` on the two parts of the component is a
quadratic form of the rounded slots in the Gram numbers of the angular parts, and the integer
matrix of the program is above these numbers (`sum_quarterSinWeight_mul_partPhi_sq_le`). This
is the one fact of this layout. The rest is stated once for the even and the odd layout in
`Exact/FiniteRank/MassRowForms.lean`: the node Gram form is at most the row-weighted form of the
integer row Gram matrices, the forms of these matrices are nonnegative, and the form of a
matrix that is a constant times such a node Gram matrix is at most the constant times the
row-weighted form plus the node errors. The mass form is one case.

The even statements of `Exact/Trial/MassRows.lean` and `MassFinal.lean` follow from the same
general statements with level 8's rounded angular parts `massTheta` and its stored matrix
`massHatPlus`. This module proves them again in that way, as `example`s with the types of the
even theorems.

## Main results

* `FiniteRank.rowSumOf_form_nonneg_of_rowGramOf` (scope: all `n`, all columns `Mcol` whose row
  Gram matrices have nonnegative forms, all literals `lit`, all rows): the form of the summed
  row Gram matrix `rowSumOf` is nonnegative.
* Four `example`s (the scope of the even theorems: all `n`, all rows, all columns that hold
  level 8's `massHatColumn`, all grids `g`): the even statements
  `sum_quarterSinWeight_mul_sq_le_massEntry_grid`, `sum_nodeGram_le_rowGramOf`,
  `rowGramOf_form_nonneg`, `rowSumOf_form_nonneg` are cases of the general statements.
* `sum_quarterSinWeight_mul_partPhi_mul` (all `L`, all `P > 0` with `2L ≤ P`, all three
  components, all pairs of columns): the sine rule on two scaled angular parts, summed over the
  two parts of the component, is the scaled Gram number.
* `sum_quarterSinWeight_mul_partPhi_sq_le`, `sum_filter_quarterSinWeight_mul_partPhi_sq_le`
  (construction: the matrix `angularEntry` of the program on 150 columns and the rule with 612
  intervals; all three components, all vectors): the form of `angularEntry` over `2^193` is
  above the weighted squares of the scaled angular parts, as a sum over parts and nodes and as
  a sum over the tables of the component.
* `sum_quarterSinWeight_mul_sq_le_massEntry` (construction: the same matrix with its packed
  columns `massCol`; all three components, all rows, `n`, `g`): the sine rule on the two parts
  of a component from rounded rows.
* `sum_nodeGramOf_le_rowGramOf` (construction: the same matrix and rule; all rows `X`, all
  numbers `n` of fields, all grids `g`, all nonnegative row weights): the node Gram form of the
  rounded rows is at most the row-weighted form of the row Gram matrices `rowGramOf … massCol`.
* `integral_inner_sum_le_rowGramOf` (all families of `n` stored odd fields with 300 by 150
  modes of one positive scale, all rows whose node values are within `δ j p` of
  `massNodeValue`, the row weights `massOmega lit` of a sound literal of the words of the rule
  606, all `η > 0`): the mass form is at most `4π s³` times the row-weighted form plus the node
  errors.
* `angularEntry_form_nonneg`, `rowGramOf_form_nonneg`, `rowSumOf_form_nonneg` (construction: the
  matrix `angularEntry` on 150 columns and its columns `massCol`; the three components, all
  vectors, all rows): the forms of the integer matrices are nonnegative.

## Relations

The general statements are `sum_mul_sq_le_massEntry_of_form_le`,
`sum_nodeGramOf_le_rowGramOf_of_form_le`, `sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf`,
`rowGramOf_form_nonneg_of_form_nonneg` with `roundedTableV`
(`Exact/FiniteRank/MassRowForms.lean`); `roundedPartV g X` is `roundedTableV Prod.snd` of the
scaled angular parts by unfolding. The Gram identity of the mass form is
`CandidateCoefficients.integral_inner_cartesianVelocity_eq_nodeGramOf`
(`Exact/Candidates/OddGramSplit.lean`), and the tables at the nodes are level 8's factor
`massNodeT` times `massNodeValue` by `partNodeValue_eq_massNodeT_mul` (`ColumnSums.lean`); the
weights `massOmega` are level 8's (`Profile/FiniteRank/MassBound.lean`). The angular step is
`sum_quarterSinWeight_mul_sq_le_massEntry` of this module. It is
`sum_mul_sq_le_massEntry_of_form_le` with `sum_sum_mul_mul_angularGram_le`, `massCol_lt`,
`signedSlot_massCol`, `natAbs_angularEntry_le` (`AngularMatrix.lean`) and
`sum_quarterSinWeight_mul_columnAngular_mul`, `sum_partMask_mul_partMask_mul_angularGram`
(`AngularGram.lean`). `rowGramOf`, `rowSumOf`, `sum_massOmega_mul_form_eq_rowSumOf` are those of
the even family (`Exact/Trial/MassRowPrograms.lean`, `MassFinal.lean`), and the statements here
are the twins of `FiniteRank.sum_nodeGram_le_rowGramOf`,
`integral_norm_sq_sum_smul_le_rowGramOf`, `rowGramOf_form_nonneg`, `rowSumOf_form_nonneg`
there. The hypothesis `hδ` is `abs_massNodeValue_sub_roundedPartV_le` (`StageSound.lean`). The
instance for the 25 odd inverse fields of November is in `ExactCert/OddFields/`.

## What stays open

The bound is from above only; the pairing of two fields from both sides is in
`MassCross.lean`. The gradient form of this layout has its bound from rounded rows in
`GradientRowFinal.lean`. The even
modules keep their own proofs of the four statements that the `example`s prove again, and the
even `integral_norm_sq_sum_smul_le_rowGramOf` (`Exact/Trial/MassRows.lean`) still repeats the
proof of `sum_nodes_sq_le_rowGramOf` of `MassRowForms.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics CAS.Analysis Finset

variable {n : ℕ}

/-! ### The summed form -/

/-- **The form of the summed row Gram matrix is nonnegative** when the forms of the row Gram
matrices are: if the form of `rowGramOf R Mcol` is nonnegative for all rows `R`, the form of
`rowSumOf lit X Mcol` is nonnegative for every literal and all rows `X`. The row-weighted form
is a positive multiple of the summed form (`sum_massOmega_mul_form_eq_rowSumOf`), and the row
weights are nonnegative. -/
theorem rowSumOf_form_nonneg_of_rowGramOf {Mcol : ℕ → ℕ → ℕ}
    (h : ∀ (R : ℕ → ℕ → ℕ) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * (rowGramOf R Mcol i j : ℝ))
    (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (rowSumOf lit X Mcol i j : ℝ) := by
  have he := sum_massOmega_mul_form_eq_rowSumOf lit 1 X Mcol c
  have hpos : 0 < Real.pi / (606 * 2 ^ 65 * 1) := by positivity
  have hnn : 0 ≤ ∑ a : Fin 304, massOmega lit a / 1 * ∑ i, ∑ j, c i * c j *
      (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) :=
    sum_nonneg fun a _ ↦ mul_nonneg (div_nonneg (massOmega_nonneg _ a) (by positivity))
      (h (fun j k ↦ X j k a) c)
  rw [he] at hnn
  exact (mul_nonneg_iff_of_pos_left hpos).mp hnn

/-! ### Three small facts on sums -/

/-- A number `A` is nonnegative if `A / K`, with `K > 0`, is above a sum of squares with
nonnegative weights. -/
private theorem nonneg_of_sum_mul_sq_le_div {ι : Type*} [Fintype ι] {w s : ι → ℝ} {A K : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hK : 0 < K) (h : ∑ x, w x * s x ^ 2 ≤ A / K) : 0 ≤ A := by
  have h0 : 0 ≤ ∑ x, w x * s x ^ 2 := sum_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _)
  exact (div_nonneg_iff.mp (h0.trans h)).elim (fun h1 ↦ h1.1) fun h1 ↦
    absurd h1.2 (not_le.mpr hK)

/-- The sum over the fibre of the identity at `k` is the term `k`. -/
private theorem sum_filter_id_eq {α : Type*} [Fintype α] [DecidableEq α] (k : α)
    (F : α → ℝ) : ∑ p with id p = k, F p = F k := by
  rw [sum_filter]
  exact Fintype.sum_ite_eq' k F

/-- The sum over the pairs with second component `k` is the sum over the first components. -/
private theorem sum_filter_snd_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (k : β) (F : α × β → ℝ) : ∑ p : α × β with p.2 = k, F p = ∑ i : α, F (i, k) := by
  rw [sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ ↦ Fintype.sum_ite_eq' k fun k' ↦ F (i, k')

/-! ### The even statements are cases -/

/-- The form bound of the even layout: level 8's `sum_sum_massTheta_le_massHatPlus` in the shape
of the hypothesis `hform` of `sum_mul_sq_le_massEntry_of_form_le`. The form of `massHatPlus k`
over `2^193` is above the sine-rule squares of the rounded angular parts `massTheta k`. -/
private theorem sum_quarterSinWeight_mul_massTheta_sq_le {k : ℕ} (hk : k < 3) (v : ℕ → ℝ) :
    ∑ b : Fin 613, quarterSinWeight 612 b *
        (∑ l : Fin 150, v l * massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) ^ 2 ≤
      (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (massHatPlus k l l' : ℝ)) / 2 ^ 193 := by
  rw [← sum_sum_mul_mul_sum_eq (fun l : Fin 150 ↦ v l)
    (fun b : Fin 613 ↦ quarterSinWeight 612 b)
    (fun (l : Fin 150) (b : Fin 613) ↦ massTheta k l ((b : ℕ) * Real.pi / (2 * 612))),
    le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (sum_sum_massTheta_le_massHatPlus hk v)
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ ∑ l' : Fin 150, v l * v l' *
    ∑ b : Fin 613, quarterSinWeight 612 b * (massTheta k l ((b : ℕ) * Real.pi / (2 * 612)) *
      massTheta k l' ((b : ℕ) * Real.pi / (2 * 612)))) 150, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun l' ↦ v l * v l' *
    ∑ b : Fin 613, quarterSinWeight 612 b * (massTheta k l ((b : ℕ) * Real.pi / (2 * 612)) *
      massTheta k l' ((b : ℕ) * Real.pi / (2 * 612)))) 150, sum_mul]
  exact sum_congr rfl fun l' _ ↦ by ring

/-- Columns that hold level 8's `massHatColumn` meet the three conditions of `massEntry_eq`
for the matrix `massHatPlus`. -/
private theorem massHatColumn_conditions (hconv : massConvBoundCheck = true)
    {Mcol : ℕ → ℕ → ℕ} (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') :
    (∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150)) ∧
      (∀ k < 3, ∀ l < 150, ∀ l' < 150,
        signedSlot massWidth (149 - l) (Mcol k l') = massHatPlus k l l') ∧
      ∀ k < 3, ∀ l < 150, ∀ l' < 150, (massHatPlus k l l').natAbs ≤ 2 ^ 216 :=
  ⟨fun k hk l' hl' ↦ by
      rw [hcol k hk l' hl']
      exact (massHatColumn_spec hconv hk hl').1,
    fun k hk l hl l' hl' ↦ by
      rw [hcol k hk l' hl']
      exact (massHatColumn_spec hconv hk hl').2 l hl,
    fun k hk l hl l' hl' ↦ natAbs_massHatPlus_le hconv hk hl hl'⟩

/-- **The even angular step is a case**: for the rounded angular parts `massTheta k` at the 613
nodes of the sine rule and level 8's matrix `massHatPlus k` with its stored columns,
`sum_mul_sq_le_massEntry_of_form_le` is `sum_quarterSinWeight_mul_sq_le_massEntry_grid`. -/
example : type_of% @sum_quarterSinWeight_mul_sq_le_massEntry_grid := by
  intro n hconv Mcol k hk hcol g H c
  refine sum_mul_sq_le_massEntry_of_form_le (fun b : Fin 613 ↦ quarterSinWeight 612 b)
    (fun (b : Fin 613) (l : Fin 150) ↦ massTheta k l ((b : ℕ) * Real.pi / (2 * 612)))
    (M := massHatPlus k) (K := 2 ^ 193) (fun l' hl' ↦ ?_) (fun l hl l' hl' ↦ ?_)
    (fun l hl l' hl' ↦ natAbs_massHatPlus_le hconv hk hl hl')
    (fun v ↦ sum_quarterSinWeight_mul_massTheta_sq_le hk v) H c
  · rw [hcol l' hl']
    exact (massHatColumn_spec hconv hk hl').1
  · rw [hcol l' hl']
    exact (massHatColumn_spec hconv hk hl').2 l hl

/-- **The even node Gram form is a case**: with three tables, `comp = id`, the rounded angular
parts `massTheta` and `massHatPlus`, `sum_nodeGramOf_le_rowGramOf_of_form_le` is
`sum_nodeGram_le_rowGramOf`. Level 8's `nodeGram` is `nodeGramOf` for three tables, and
`roundedNodeV g X` is `roundedTableV id` of the rounded angular parts, both by unfolding. -/
example : type_of% @sum_nodeGram_le_rowGramOf := by
  intro n hconv Mcol hcol g ω hω0 X c
  obtain ⟨hMlt, hM, hMb⟩ := massHatColumn_conditions hconv hcol
  exact sum_nodeGramOf_le_rowGramOf_of_form_le (κ := Fin 3) (N := 303) (P := 612) id
    (fun b : Fin 613 ↦ quarterSinWeight 612 b)
    (fun (k : Fin 3) (l : Fin 150) (b : Fin 613) ↦
      massTheta k l ((b : ℕ) * Real.pi / (2 * 612)))
    (Mcol := Mcol) (M := massHatPlus) (K := 2 ^ 193) hMlt hM hMb
    (fun k v ↦ (sum_filter_id_eq k fun p : Fin 3 ↦ ∑ b : Fin 613, quarterSinWeight 612 b *
      (∑ l : Fin 150, v l * massTheta p l ((b : ℕ) * Real.pi / (2 * 612))) ^ 2).le.trans
      (sum_quarterSinWeight_mul_massTheta_sq_le k.isLt v))
    (g := g) ω hω0 X c

/-- **The even row Gram form is a case**: `rowGramOf_form_nonneg_of_form_nonneg` for
`massHatPlus`, whose form over `2^193` is above a sum of squares with positive weights, is the
even `rowGramOf_form_nonneg`. -/
example : type_of% @rowGramOf_form_nonneg := by
  intro n hconv Mcol hcol R c
  obtain ⟨hMlt, hM, hMb⟩ := massHatColumn_conditions hconv hcol
  exact rowGramOf_form_nonneg_of_form_nonneg hMlt hM hMb
    (fun k hk v ↦ nonneg_of_sum_mul_sq_le_div
      (w := fun b : Fin 613 ↦ quarterSinWeight 612 b)
      (s := fun b : Fin 613 ↦
        ∑ l : Fin 150, v l * massTheta k l ((b : ℕ) * Real.pi / (2 * 612)))
      (fun b ↦ (quarterSinWeight_pos (by norm_num) b).le) (by positivity)
      (sum_quarterSinWeight_mul_massTheta_sq_le hk v)) R c

/-- **The even summed form is a case**: `rowSumOf_form_nonneg_of_rowGramOf` with the even
`rowGramOf_form_nonneg` is the even `rowSumOf_form_nonneg`. -/
example : type_of% @rowSumOf_form_nonneg := by
  intro n hconv Mcol hcol lit X c
  exact rowSumOf_form_nonneg_of_rowGramOf
    (fun R c' ↦ rowGramOf_form_nonneg hconv hcol R c') lit X c

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics CAS.Analysis Finset
open NavierStokes.SpectralProfile.Eigenpair NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ### The angular step for this layout -/

/-- **The sine rule on two scaled angular parts of one component, over its two parts**, for
every `L` and every `P > 0` with `2L ≤ P`: the sum over the two parts and the `P + 1` nodes
`b π/(2P)`, with the sine weights `quarterSinWeight P b`, of the products of the scaled angular
parts of the columns `l`, `l'` is the Gram number of the angular parts over the product of the
two scales. Each column belongs to one part, and the rule is exact on the products. -/
theorem sum_quarterSinWeight_mul_partPhi_mul {L P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P)
    (c : Fin 3) (l l' : Fin L) :
    ∑ x : Fin 2 × Fin (P + 1), quarterSinWeight P x.2 *
        (partPhi L (x.1, c) l ((x.2 : ℕ) * Real.pi / (2 * P)) *
          partPhi L (x.1, c) l' ((x.2 : ℕ) * Real.pi / (2 * P))) =
      angularGram c l l' / (stageScale c l * stageScale c l') := by
  have hA := sum_quarterSinWeight_mul_columnAngular_mul hP hLP c l l'
  have hmask := sum_partMask_mul_partMask_mul_angularGram c l l'
  rw [Fintype.sum_prod_type]
  have hi : ∀ i : Fin 2, ∑ b : Fin (P + 1), quarterSinWeight P b *
      (partPhi L (i, c) l ((b : ℕ) * Real.pi / (2 * P)) *
        partPhi L (i, c) l' ((b : ℕ) * Real.pi / (2 * P))) =
      partMask i c l * partMask i c l' * angularGram c l l' /
        (stageScale c l * stageScale c l') := fun i ↦ by
    rw [← hA, mul_sum, sum_div]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [partPhi]
    ring
  rw [sum_congr rfl fun i _ ↦ hi i, ← sum_div, hmask]

/-- **The integer matrix is above the sine-rule squares of the scaled angular parts**, for each
component and every vector on the 150 columns: the sum over the two parts and the 613 nodes of
the weighted squares of `∑ₗ vₗ partPhi (i, c) l` is at most the form of `angularEntry c` over
`2^193`. The weighted squares are the form of the scaled Gram numbers
(`sum_quarterSinWeight_mul_partPhi_mul`), which is below the form of the integer matrix
(`sum_sum_mul_mul_angularGram_le`). This is the hypothesis `hform` of
`sum_mul_sq_le_massEntry_of_form_le` for this layout. -/
theorem sum_quarterSinWeight_mul_partPhi_sq_le (c : Fin 3) (v : ℕ → ℝ) :
    ∑ y : Fin 2 × Fin 613, quarterSinWeight 612 y.2 *
        (∑ l : Fin 150, v l * partPhi 150 (y.1, c) l ((y.2 : ℕ) * Real.pi / (2 * 612))) ^ 2 ≤
      (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (angularEntry c l l' : ℝ)) / 2 ^ 193 := by
  have hpp : ∀ l l' : Fin 150, ∑ x : Fin 2 × Fin 613, quarterSinWeight 612 x.2 *
      (partPhi 150 (x.1, c) l ((x.2 : ℕ) * Real.pi / (2 * 612)) *
        partPhi 150 (x.1, c) l' ((x.2 : ℕ) * Real.pi / (2 * 612))) =
      angularGram c l l' / (stageScale c l * stageScale c l') := fun l l' ↦ by
    have h := sum_quarterSinWeight_mul_partPhi_mul (L := 150) (P := 612) (by norm_num)
      (by norm_num) c l l'
    simp only [Nat.cast_ofNat] at h
    exact h
  refine le_of_eq_of_le ?_ (sum_sum_mul_mul_angularGram_le c v)
  rw [← sum_sum_mul_mul_sum_eq (fun l : Fin 150 ↦ v l)
    (fun y : Fin 2 × Fin 613 ↦ quarterSinWeight 612 y.2)
    (fun (l : Fin 150) (y : Fin 2 × Fin 613) ↦
      partPhi 150 (y.1, c) l ((y.2 : ℕ) * Real.pi / (2 * 612)))]
  simp only [hpp]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ ∑ l' : Fin 150, v l * v l' *
    (angularGram c l l' / (stageScale c l * stageScale c l'))) 150]
  exact sum_congr rfl fun l _ ↦ Fin.sum_univ_eq_sum_range (fun l' ↦ v l * v l' *
    (angularGram c l l' / (stageScale c l * stageScale c l'))) 150

/-- The same bound as a sum over the tables `p = (part, component)` of the component `k`: the
hypothesis `hform` of `sum_nodeGramOf_le_rowGramOf_of_form_le` for this layout, with
`comp = Prod.snd`. The tables of the component `k` are its two parts. -/
theorem sum_filter_quarterSinWeight_mul_partPhi_sq_le (k : Fin 3) (v : ℕ → ℝ) :
    ∑ p : Fin 2 × Fin 3 with p.2 = k, ∑ b : Fin 613, quarterSinWeight 612 b *
        (∑ l : Fin 150, v l * partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612))) ^ 2 ≤
      (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (angularEntry k l l' : ℝ)) / 2 ^ 193 := by
  have e1 := sum_filter_snd_eq k fun p : Fin 2 × Fin 3 ↦ ∑ b : Fin 613,
    quarterSinWeight 612 b *
      (∑ l : Fin 150, v l * partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612))) ^ 2
  have e2 := Fintype.sum_prod_type fun y : Fin 2 × Fin 613 ↦ quarterSinWeight 612 y.2 *
    (∑ l : Fin 150, v l * partPhi 150 (y.1, k) l ((y.2 : ℕ) * Real.pi / (2 * 612))) ^ 2
  exact (e1.trans e2.symm).le.trans (sum_quarterSinWeight_mul_partPhi_sq_le k v)

/-- **The sine rule on the two parts of one component from rounded rows.** For rows `H j` and
every `c`, the sine-rule form of the combination of the node values of the two parts of the
component is at most the form of the integer Gram entries over `2^193 (2^g)²`. Twin of
`FiniteRank.sum_quarterSinWeight_mul_sq_le_massEntry_grid`; both are cases of
`sum_mul_sq_le_massEntry_of_form_le`, here with `sum_quarterSinWeight_mul_partPhi_sq_le`. -/
theorem sum_quarterSinWeight_mul_sq_le_massEntry (c : Fin 3) {g : ℕ} (H : Fin n → ℕ)
    (x : Fin n → ℝ) :
    ∑ i : Fin 2, ∑ b : Fin 613, quarterSinWeight 612 b *
        (∑ j, x j * ((∑ l : Fin 150, (massRounded (H j) l : ℝ) *
          partPhi 150 (i, c) l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ g)) ^ 2 ≤
      (∑ i, ∑ j, x i * x j *
        (massEntry (massSpread (H i)) (massCombined (H j) (massCol c)) : ℝ)) /
        (2 ^ 193 * (2 ^ g) ^ 2) := by
  have h := sum_mul_sq_le_massEntry_of_form_le
    (fun y : Fin 2 × Fin 613 ↦ quarterSinWeight 612 y.2)
    (fun (y : Fin 2 × Fin 613) (l : Fin 150) ↦
      partPhi 150 (y.1, c) l ((y.2 : ℕ) * Real.pi / (2 * 612)))
    (fun l' _ ↦ massCol_lt c l') (fun l hl l' _ ↦ signedSlot_massCol hl l')
    (fun l _ l' _ ↦ natAbs_angularEntry_le c l l')
    (sum_quarterSinWeight_mul_partPhi_sq_le c) (g := g) H x
  rw [Fintype.sum_prod_type] at h
  exact h

/-! ### The node Gram form -/

/-- **The node Gram form of the rounded rows is at most the row-weighted form of the row Gram
matrices**, for any nonnegative row weights `ω`. It is
`sum_nodeGramOf_le_rowGramOf_of_form_le` for the six tables `(part, component)` with
`comp = Prod.snd`, the scaled angular parts `partPhi` and the matrix `angularEntry` with its
packed columns `massCol`; `roundedPartV g X` is `roundedTableV Prod.snd` of the scaled angular
parts by unfolding. Twin of `FiniteRank.sum_nodeGram_le_rowGramOf`. -/
theorem sum_nodeGramOf_le_rowGramOf {g : ℕ} (ω : Fin 304 → ℝ) (hω0 : ∀ a, 0 ≤ ω a)
    (X : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * nodeGramOf ω (fun b : Fin 613 ↦ quarterSinWeight 612 b)
        (roundedPartV g X) i j ≤
      ∑ a : Fin 304, ω a / (2 ^ 193 * (2 ^ g) ^ 2) *
        ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) massCol i j : ℝ) :=
  sum_nodeGramOf_le_rowGramOf_of_form_le (κ := Fin 2 × Fin 3) (N := 303) (P := 612) Prod.snd
    (fun b : Fin 613 ↦ quarterSinWeight 612 b)
    (fun (p : Fin 2 × Fin 3) (l : Fin 150) (b : Fin 613) ↦
      partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612)))
    (Mcol := massCol) (M := angularEntry) (K := 2 ^ 193)
    (fun k _ l' _ ↦ massCol_lt k l')
    (fun k _ l hl l' _ ↦ signedSlot_massCol (c := k) (l := l) hl l')
    (fun k _ l _ l' _ ↦ natAbs_angularEntry_le k l l')
    sum_filter_quarterSinWeight_mul_partPhi_sq_le (g := g) ω hω0 X c

/-- **The mass form of a family of stored odd fields from rounded rows.** For `n` stored odd
fields with 300 by 150 modes of one scale `s > 0`, let the node values `roundedPartV g X` of
rows `X j k a` be within `δ j p` of `massNodeValue`, the six tables at the nodes of the mass
rule without the factor `massNodeT`. Then for every `c`, every `η > 0` and `Ω = massOmega lit`
of a sound literal of the words of the rule 606, `∑ cᵢ cⱼ ∫ ⟨v_i, v_j⟩ ≤
4π s³ ((1 + η) ∑ₐ Ωₐ / (2^193 (2^g)²) · cᵀ rowGramOf(a) c + (1 + 1/η) (∑ₐ Ωₐ)(∑ δ²) |c|²)`. The
proof is one application of `sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf`: the Gram matrix
is `4π s³` times the node Gram matrix of the six weighted tables
(`integral_inner_cartesianVelocity_eq_nodeGramOf`), and the tables at the nodes are `massNodeT`
times `massNodeValue` (`partNodeValue_eq_massNodeT_mul`). Twin of
`FiniteRank.integral_norm_sq_sum_smul_le_rowGramOf`. -/
theorem integral_inner_sum_le_rowGramOf {F : Fin n → CandidateCoefficients 300 150} {s : ℝ}
    (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {g : ℕ} (X : ℕ → ℕ → ℕ → ℕ)
    (δ : Fin n → Fin 2 × Fin 3 → ℝ)
    (hδ : ∀ j p (a : Fin 304) (b : Fin 613),
      |(F j).massNodeValue p a b - roundedPartV g X j p a b| ≤ δ j p)
    {lit : ℕ} (hlit : WordsSound 606 lit) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ x, ⟪(F i).cartesianVelocity x, (F j).cartesianVelocity x⟫ ≤
      4 * Real.pi * s ^ 3 * ((1 + η) * ∑ a : Fin 304,
          massOmega lit a / (2 ^ 193 * (2 ^ g) ^ 2) *
            ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) massCol i j : ℝ) +
        (1 + 1 / η) * ((∑ a : Fin 304, massOmega lit a) * (∑ j, ∑ p, δ j p ^ 2)) *
          ∑ j, c j ^ 2) := by
  have hpos : (0 : ℝ) < 4 * Real.pi * s ^ 3 := by positivity
  exact sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf (κ := Fin 2 × Fin 3) Prod.snd
    (fun (p : Fin 2 × Fin 3) (l : Fin 150) (b : Fin 613) ↦
      partPhi 150 p l ((b : ℕ) * Real.pi / (2 * 612)))
    (Mcol := massCol) (M := angularEntry) (K := 2 ^ 193)
    (fun k _ l' _ ↦ massCol_lt k l')
    (fun k _ l hl l' _ ↦ signedSlot_massCol (c := k) (l := l) hl l')
    (fun k _ l _ l' _ ↦ natAbs_angularEntry_le k l l')
    sum_filter_quarterSinWeight_mul_partPhi_sq_le hpos.le
    (CandidateCoefficients.integral_inner_cartesianVelocity_eq_nodeGramOf F hs hF (N := 303)
      (P := 612) (by norm_num) (by norm_num) (by norm_num))
    (fun j p a b ↦ (F j).massNodeValue p a b)
    (fun j p a b ↦ (F j).partNodeValue_eq_massNodeT_mul p a b) (g := g) X δ hδ hlit hη c

/-! ### The forms are nonnegative -/

/-- The form of the integer matrix `angularEntry k` of a component `k < 3` on the 150 columns is
nonnegative: over `2^193` it is above a sum of squares with positive weights
(`sum_quarterSinWeight_mul_partPhi_sq_le`). -/
theorem angularEntry_form_nonneg {k : ℕ} (hk : k < 3) (v : ℕ → ℝ) :
    0 ≤ ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (angularEntry k l l' : ℝ) :=
  nonneg_of_sum_mul_sq_le_div
    (w := fun y : Fin 2 × Fin 613 ↦ quarterSinWeight 612 y.2)
    (s := fun y : Fin 2 × Fin 613 ↦ ∑ l : Fin 150, v l *
      partPhi 150 (y.1, ⟨k, hk⟩) l ((y.2 : ℕ) * Real.pi / (2 * 612)))
    (fun y ↦ (quarterSinWeight_pos (by norm_num) y.2).le) (by positivity)
    (sum_quarterSinWeight_mul_partPhi_sq_le ⟨k, hk⟩ v)

/-- The form of the integer row Gram matrix of any rows `R j k` is nonnegative. It is
`rowGramOf_form_nonneg_of_form_nonneg` with `angularEntry_form_nonneg`. Twin of
`FiniteRank.rowGramOf_form_nonneg`. -/
theorem rowGramOf_form_nonneg (R : ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (rowGramOf R massCol i j : ℝ) :=
  rowGramOf_form_nonneg_of_form_nonneg (Mcol := massCol) (M := angularEntry)
    (fun k _ l' _ ↦ massCol_lt k l')
    (fun k _ l hl l' _ ↦ signedSlot_massCol (c := k) (l := l) hl l')
    (fun k _ l _ l' _ ↦ natAbs_angularEntry_le k l l')
    (fun _ hk v ↦ angularEntry_form_nonneg hk v) R c

/-- The form of the summed row Gram matrix is nonnegative. It is
`rowSumOf_form_nonneg_of_rowGramOf` with `rowGramOf_form_nonneg`. Twin of
`FiniteRank.rowSumOf_form_nonneg`. -/
theorem rowSumOf_form_nonneg (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (rowSumOf lit X massCol i j : ℝ) :=
  rowSumOf_form_nonneg_of_rowGramOf (fun R c' ↦ rowGramOf_form_nonneg R c') lit X c

end NavierStokes.Nonuniqueness.Exact.OddFields
