/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassBound
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRowPrograms
public import NavierStokes.Nonuniqueness.Exact.Trial.NodeGram

/-!
# The forms of the integer row Gram matrices, for any tables and any integer matrix

## Motivation

(4.79) and (4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) need matrices
above the mass Gram matrices of the even and of the odd inverse fields. Both families take the
kernel programs of level 8 for the angular step: the rounded first-stage rows of two fields are
paired with the packed columns of an integer matrix (`rowGramOf`). The even layout has three
tables with the rounded angular parts `massTheta` and the stored matrix `massHatPlus`; the odd
layout has six tables with the scaled angular parts `partPhi` and the matrix `angularEntry`.
Which statements about the row Gram matrices hold for both, so that each is proved once?

## The idea

A table is a sum over the 150 columns of rounded slots of the row of one component times
numbers `φ` that depend on the table, the column and the node in `θ`. Fix a `β` row and a
component `k`. The weighted squares of a combination of the tables that read this component
are a quadratic form of the combined slots in the Gram numbers of `φ`. If an integer matrix
`M k` over `K` is above these Gram numbers as a quadratic form, the weighted squares are at
most the form of the integer entries `massEntry` over `K (2^g)²`
(`sum_mul_sq_le_massEntry_of_form_le`). The row Gram matrix is the sum of the entries of the
three components (`cast_rowGramOf`). Summed over the components and the rows, the node Gram
form of the tables is at most the row-weighted form of the row Gram matrices
(`sum_nodeGramOf_le_rowGramOf_of_form_le`). With level 8's row weights `massOmega` and the node
bound for approximated tables this is the bound of the node sum of a mass rule
(`sum_nodes_sq_le_rowGramOf`). A layout whose exact rule writes its Gram matrix as a constant
times the node Gram matrix of its tables gets the bound of its mass form in one step
(`sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf`). If the forms of the three matrices `M k`
are nonnegative, the form of every row Gram matrix is nonnegative
(`rowGramOf_form_nonneg_of_form_nonneg`).

## Main results

* `sum_form_massEntry` (scope: all integer matrices whose packed columns meet the three
  conditions of `massEntry_eq`, all rows, all `n`): the form of the entries `massEntry` is the
  form of the matrix at the combined rounded slots.
* `sum_mul_sq_le_massEntry_of_form_le` (all finite sets of nodes with weights, all numbers `φ`
  on the 150 columns, all such integer matrices whose form over `K` is above the weighted
  squares, all rows, all `n`, all grids `g`): the angular step.
* `cast_rowGramOf`, `sum_form_rowGramOf` (all rows, all columns `Mcol`): the row Gram matrix as
  the sum of the entries of the three components.
* `roundedTableV` (a definition, scope: all finite sets of tables with a map to the components,
  all numbers `N + 1` of rows and `P + 1` of nodes, all numbers `φ`, all rows, `n`, `g`): the
  node value of a table from the rounded slots of the row of its component.
* `sum_nodeGramOf_le_rowGramOf_of_form_le` (all such tables, all `N`, `P`, all weights and
  numbers `φ`, all such integer matrices whose forms over `K` are above the weighted squares,
  all nonnegative row weights, all rows, `n`, `g`): the node Gram form.
* `sum_nodes_sq_le_rowGramOf` (the same, for the rule with 303 and 612 intervals, level 8's
  factor `massNodeT` and row weights `massOmega lit` of a sound literal, all `η > 0`): the node
  sum of a mass rule from approximated tables.
* `sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf` (the same, for all matrices that are a
  constant `C ≥ 0` times the node Gram matrix of the tables for the weights of the rule): the
  form of such a matrix, which is the mass form of a layout after its exact rule.
* `rowGramOf_form_nonneg_of_form_nonneg` (all such integer matrices with nonnegative forms, all
  rows, all `n`): the form of a row Gram matrix is nonnegative.

## Relations

Uses level 8's `massEntry_eq` (`Profile/FiniteRank/MassGramRows.lean`),
`sum_sum_mul_mul_sum_sum`, `massOmega`, `massNodeT`, `quarterTrapezoidWeight_mul_massNodeT_sq_le`
(`Profile/FiniteRank/MassBound.lean`), `rowGramOf` (`Exact/Trial/MassRowPrograms.lean`),
`nodeGramOf`, `sum_sum_mul_mul_nodeGramOf`, `sum_nodes_sq_le_nodeGramOf`
(`Exact/Trial/NodeGram.lean`) and Mathlib's `Finset.sum_fiberwise`. The odd statements
`sum_quarterSinWeight_mul_sq_le_massEntry`, `sum_nodeGramOf_le_rowGramOf`,
`integral_inner_sum_le_rowGramOf`, `rowGramOf_form_nonneg` of `Exact/OddFields/MassRows.lean`
are applications; the third is `sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf` with the Gram
identity `integral_inner_cartesianVelocity_eq_nodeGramOf` (`Exact/Candidates/OddGramSplit.lean`).
That module derives
the even statements
`sum_quarterSinWeight_mul_sq_le_massEntry_grid`, `sum_nodeGram_le_rowGramOf`,
`rowGramOf_form_nonneg` of `Exact/Trial/MassRows.lean`, `MassFinal.lean` from the statements
here. This module does not import the even modules, so they can import it.

## What stays open

The even modules still carry their own proofs. The summed form `rowSumOf` is defined in
`Exact/Trial/MassFinal.lean`, so the statement that it is nonnegative is not here: it is
`rowSumOf_form_nonneg_of_rowGramOf` in `Exact/OddFields/MassRows.lean`. The gradient form has
other angular kinds and no statement here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics CAS.Analysis Finset

variable {n : ℕ}

/-! ### The angular step, for any weights, functions and integer matrix -/

/-- **The form of the integer entries.** For an integer matrix `M` whose packed columns `Mcol`
meet the conditions of `massEntry_eq`, rows `H j` and every `c`, the form of the entries
`massEntry` is the form of `M` at the combined rounded slots `vₗ = ∑ⱼ cⱼ massRounded (H j) l`.
It is `massEntry_eq` in each entry and an exchange of the sums. -/
theorem sum_form_massEntry {Mcol : ℕ → ℕ} {M : ℕ → ℕ → ℤ}
    (hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150))
    (hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') = M l l')
    (hMb : ∀ l < 150, ∀ l' < 150, (M l l').natAbs ≤ 2 ^ 216) (H : Fin n → ℕ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ) =
      ∑ l ∈ range 150, ∑ l' ∈ range 150, (∑ j, c j * (massRounded (H j) l : ℝ)) *
        (∑ j, c j * (massRounded (H j) l' : ℝ)) * (M l l' : ℝ) := by
  have hentry : ∀ i j : Fin n, (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ) =
      ∑ l ∈ range 150, (massRounded (H i) l : ℝ) *
        ∑ l' ∈ range 150, (massRounded (H j) l' : ℝ) * (M l l' : ℝ) := fun i j ↦ by
    rw [massEntry_eq hMlt hM hMb]
    push_cast
    rfl
  simp only [hentry]
  exact sum_sum_mul_mul_sum_sum c (fun j l ↦ (massRounded (H j) l : ℝ))
    (fun l l' ↦ (M l l' : ℝ)) 150

/-- **Weighted squares of combinations of rounded rows against an integer matrix.** Let `w x` be
weights and `φ x l` numbers for `x` in a finite set and the 150 columns `l`, and let an integer
matrix `M` with packed columns `Mcol` be above their Gram numbers on the grid `1 / K`:
`∑ₓ wₓ (∑ₗ vₗ φₓₗ)² ≤ (∑ vₗ vₗ' Mₗₗ') / K` for every `v`. Then for rows `H j` and every `c`, the
weighted squares of the combinations `∑ⱼ cⱼ (∑ₗ massRounded (H j) l · φₓₗ) / 2^g` add up to at
most the form of the integer entries `massEntry` over `K (2^g)²`. The even family is the case of
the rounded angular parts `massTheta` at the nodes of the sine rule with `massHatPlus`. The
proof takes `v` to be the combined rounded slots and ends with `sum_form_massEntry`. -/
theorem sum_mul_sq_le_massEntry_of_form_le {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (φ : ι → Fin 150 → ℝ) {Mcol : ℕ → ℕ} {M : ℕ → ℕ → ℤ} {K : ℝ}
    (hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150))
    (hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') = M l l')
    (hMb : ∀ l < 150, ∀ l' < 150, (M l l').natAbs ≤ 2 ^ 216)
    (hform : ∀ v : ℕ → ℝ, ∑ x, w x * (∑ l : Fin 150, v l * φ x l) ^ 2 ≤
      (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (M l l' : ℝ)) / K)
    {g : ℕ} (H : Fin n → ℕ) (c : Fin n → ℝ) :
    ∑ x, w x * (∑ j, c j * ((∑ l : Fin 150, (massRounded (H j) l : ℝ) * φ x l) / 2 ^ g)) ^ 2 ≤
      (∑ i, ∑ j, c i * c j *
        (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ)) / (K * (2 ^ g) ^ 2) := by
  set v : ℕ → ℝ := fun l ↦ ∑ j, c j * (massRounded (H j) l : ℝ) with hv
  have hin : ∀ x, ∑ j, c j * ((∑ l : Fin 150, (massRounded (H j) l : ℝ) * φ x l) / 2 ^ g) =
      (∑ l : Fin 150, v l * φ x l) / 2 ^ g := fun x ↦ by
    have e1 : ∀ j, c j * ((∑ l : Fin 150, (massRounded (H j) l : ℝ) * φ x l) / 2 ^ g) =
        (∑ l : Fin 150, c j * (massRounded (H j) l : ℝ) * φ x l) / 2 ^ g := fun j ↦ by
      rw [mul_div_assoc', mul_sum]
      exact congrArg (· / (2 : ℝ) ^ g) (sum_congr rfl fun l _ ↦ by ring)
    rw [sum_congr rfl fun j _ ↦ e1 j, ← sum_div, sum_comm]
    refine congrArg (· / (2 : ℝ) ^ g) (sum_congr rfl fun l _ ↦ ?_)
    simp only [hv, sum_mul]
  have hsum : ∑ i, ∑ j, c i * c j *
      (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ) =
      ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (M l l' : ℝ) :=
    sum_form_massEntry hMlt hM hMb H c
  calc ∑ x, w x * (∑ j, c j * ((∑ l : Fin 150, (massRounded (H j) l : ℝ) * φ x l) / 2 ^ g)) ^ 2
      = (∑ x, w x * (∑ l : Fin 150, v l * φ x l) ^ 2) / (2 ^ g) ^ 2 := by
        rw [sum_div]
        exact sum_congr rfl fun x _ ↦ by rw [hin x, div_pow, mul_div_assoc]
    _ ≤ (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (M l l' : ℝ)) / K / (2 ^ g) ^ 2 :=
        div_le_div_of_nonneg_right (hform v) (by positivity)
    _ = _ := by rw [hsum, div_div]

/-! ### The row Gram matrix as a sum over the three components -/

/-- The integer row Gram matrix is the sum of the three component entries, for all rows `R` and
all columns `Mcol`. This is the definition of `rowGramOf` with the cast moved inside. -/
theorem cast_rowGramOf (R : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (i j : ℕ) :
    (rowGramOf R Mcol i j : ℝ) =
      ∑ k : Fin 3, (massEntry (massSpread (R i k)) (massCombined (R j k) (Mcol k)) : ℝ) := by
  simp only [rowGramOf, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  rfl

/-- The form of the integer row Gram matrix is the sum of the forms of its three components,
for all rows `R` and all columns `Mcol`: `cast_rowGramOf` and an exchange of the sums. -/
theorem sum_form_rowGramOf (R : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * (rowGramOf R Mcol i j : ℝ) =
      ∑ k : Fin 3, ∑ i, ∑ j, c i * c j *
        (massEntry (massSpread (R i k)) (massCombined (R j k) (Mcol k)) : ℝ) := by
  simp only [cast_rowGramOf, mul_sum]
  exact (sum_congr rfl fun i _ ↦ sum_comm).trans sum_comm

/-! ### The node Gram form of tables read from rounded rows -/

/-- The node value of the table `p` from the rounded slots of the row `X j (comp p) a` of its
component and the numbers `φ p l b`, on the grid `2^-g`, for any numbers `N + 1` of rows and
`P + 1` of nodes. The even `roundedNodeV` is the case of three tables with `comp = id` and
`massTheta`; the odd `roundedPartV` is the case of the six tables `(part, component)` with
`comp = Prod.snd` and `partPhi`; both have `N = 303` and `P = 612`. -/
def roundedTableV {κ : Type*} {N P : ℕ} (comp : κ → Fin 3)
    (φ : κ → Fin 150 → Fin (P + 1) → ℝ) (g : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (j : Fin n) (p : κ)
    (a : Fin (N + 1)) (b : Fin (P + 1)) : ℝ :=
  (∑ l : Fin 150, (massRounded (X j (comp p) a) l : ℝ) * φ p l b) / 2 ^ g

/-- A sum over all pairs of a table and a node, with the weight set to zero off the fibre of
`comp` at `k`, is the sum over the fibre and the nodes. -/
private theorem sum_ite_mul_eq_sum_fiber {κ : Type*} [Fintype κ] {P : ℕ} (comp : κ → Fin 3)
    (k : Fin 3) (w' : Fin (P + 1) → ℝ) (F : κ → Fin (P + 1) → ℝ) :
    ∑ x : κ × Fin (P + 1), (if comp x.1 = k then w' x.2 else 0) * F x.1 x.2 =
      ∑ p with comp p = k, ∑ b, w' b * F p b := by
  rw [Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases h : comp p = k
  · rw [ite_eq_left h]
    exact sum_congr rfl fun b _ ↦ congrArg (fun x : ℝ ↦ x * F p b) (ite_eq_left h)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun b _ ↦
      (congrArg (fun x : ℝ ↦ x * F p b) (ite_eq_right h)).trans (zero_mul _)

/-- **The node Gram form of tables read from rounded rows is at most the row-weighted form of
the row Gram matrices.** The tables `p` of a finite set read the row of their component
`comp p`. For each component `k` let the integer matrix `M k`, with packed columns `Mcol k` that
meet the conditions of `massEntry_eq`, be above the Gram numbers of the tables of the component
on the grid `1 / K`: `∑_{comp p = k} ∑_b w'_b (∑ₗ vₗ φ_p,l,b)² ≤ (∑ vₗ vₗ' M k l l') / K` for
every `v`. Then for any number `N + 1` of rows, any nonnegative row weights `ω`, rows `X` and
every `c`, the form of `nodeGramOf ω w' (roundedTableV comp φ g X)` is at most
`∑ₐ ωₐ / (K (2^g)²) · cᵀ rowGramOf(a) c`. For each row and component this is
`sum_mul_sq_le_massEntry_of_form_le`; the components are joined by `Finset.sum_fiberwise` and
`sum_form_rowGramOf`. -/
theorem sum_nodeGramOf_le_rowGramOf_of_form_le {κ : Type*} [Fintype κ] {N P : ℕ}
    (comp : κ → Fin 3) (w' : Fin (P + 1) → ℝ) (φ : κ → Fin 150 → Fin (P + 1) → ℝ)
    {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ} {K : ℝ}
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hform : ∀ (k : Fin 3) (v : ℕ → ℝ),
      ∑ p with comp p = k, ∑ b, w' b * (∑ l : Fin 150, v l * φ p l b) ^ 2 ≤
        (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (M k l l' : ℝ)) / K)
    {g : ℕ} (ω : Fin (N + 1) → ℝ) (hω0 : ∀ a, 0 ≤ ω a) (X : ℕ → ℕ → ℕ → ℕ)
    (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * nodeGramOf ω w' (roundedTableV comp φ g X) i j ≤
      ∑ a : Fin (N + 1), ω a / (K * (2 ^ g) ^ 2) *
        ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) := by
  rw [sum_sum_mul_mul_nodeGramOf]
  refine sum_le_sum fun a _ ↦ ?_
  have hω := hω0 a
  -- one component: the angular step on the fibre of `comp`
  have hk : ∀ k : Fin 3, ∑ p with comp p = k, ∑ b, w' b *
      (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 ≤
      (∑ i, ∑ j, c i * c j * (massEntry (massSpread (X i k a))
        (massCombined (X j k a) (Mcol k)) : ℝ)) / (K * (2 ^ g) ^ 2) := fun k ↦ by
    have h := sum_mul_sq_le_massEntry_of_form_le
      (fun x : κ × Fin (P + 1) ↦ if comp x.1 = k then w' x.2 else 0)
      (fun (x : κ × Fin (P + 1)) (l : Fin 150) ↦ φ x.1 l x.2)
      (hMlt k k.isLt) (hM k k.isLt) (hMb k k.isLt)
      (fun v ↦ (sum_ite_mul_eq_sum_fiber comp k w'
        fun p b ↦ (∑ l : Fin 150, v l * φ p l b) ^ 2).le.trans (hform k v))
      (g := g) (fun j : Fin n ↦ X j k a) c
    have e := sum_ite_mul_eq_sum_fiber comp k w' fun p b ↦
      (∑ j, c j * ((∑ l : Fin 150, (massRounded (X j k a) l : ℝ) * φ p l b) / 2 ^ g)) ^ 2
    refine le_trans (le_of_eq ?_) (e.symm.le.trans h)
    refine sum_congr rfl fun p hp ↦ ?_
    -- on the fibre the row of the table is the row of the component
    have hpk : comp p = k := (mem_filter.mp hp).2
    subst hpk
    rfl
  -- the tables are split by their components
  have h1 : ∑ b, ω a * w' b * ∑ p, (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 =
      ω a * ∑ k : Fin 3, ∑ p with comp p = k, ∑ b, w' b *
        (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 := by
    have e1 : ∀ b, ω a * w' b * ∑ p, (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 =
        ω a * ∑ p, w' b * (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 := fun b ↦ by
      rw [mul_assoc, mul_sum]
    have e2 : ∑ b, ∑ p, w' b * (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 =
        ∑ p, ∑ b, w' b * (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 := sum_comm
    have e3 := Finset.sum_fiberwise univ comp fun p ↦ ∑ b, w' b *
      (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2
    rw [sum_congr rfl fun b _ ↦ e1 b, ← mul_sum, e2, e3]
  calc ∑ b, ω a * w' b * ∑ p, (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2
      = ω a * ∑ k : Fin 3, ∑ p with comp p = k, ∑ b, w' b *
          (∑ j, c j * roundedTableV comp φ g X j p a b) ^ 2 := h1
    _ ≤ ω a * ∑ k : Fin 3, (∑ i, ∑ j, c i * c j * (massEntry (massSpread (X i k a))
          (massCombined (X j k a) (Mcol k)) : ℝ)) / (K * (2 ^ g) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ hk k) hω
    _ = ω a / (K * (2 ^ g) ^ 2) *
          ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) := by
        rw [← sum_div, sum_form_rowGramOf (fun j k ↦ X j k a) Mcol c]
        ring

/-- **The node sum of a mass rule from approximated tables and rounded rows.** Let the numbers
`E j p a b` at the nodes of the rule with 303 and 612 intervals be level 8's factor `massNodeT a`
times numbers `W`, and let the node values `roundedTableV comp φ g X` of rows `X` be within
`δ j p` of `W`. With integer matrices `M k` above the Gram numbers of `φ` for the sine weights,
as in `sum_nodeGramOf_le_rowGramOf_of_form_le`, and a sound literal `lit` of the words of the
rule 606, the node sum `∑ₐ ∑_b τₐ ω_b ∑_p (∑ⱼ cⱼ E j p a b)²` with the trapezoid weights `τ` and
the sine weights `ω` is at most
`(1 + η) ∑ₐ Ωₐ / (K (2^g)²) · cᵀ rowGramOf(a) c + (1 + 1/η) (∑ₐ Ωₐ)(∑ δ²) |c|²` with
`Ω = massOmega lit`, for every `c` and every `η > 0`. No integral occurs: a layout applies this
after its exact rule. The proof is `sum_nodes_sq_le_nodeGramOf` followed by
`sum_nodeGramOf_le_rowGramOf_of_form_le`. -/
theorem sum_nodes_sq_le_rowGramOf {κ : Type*} [Fintype κ] (comp : κ → Fin 3)
    (φ : κ → Fin 150 → Fin 613 → ℝ) {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ} {K : ℝ}
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hform : ∀ (k : Fin 3) (v : ℕ → ℝ),
      ∑ p with comp p = k, ∑ b : Fin 613, quarterSinWeight 612 b *
          (∑ l : Fin 150, v l * φ p l b) ^ 2 ≤
        (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (M k l l' : ℝ)) / K)
    (E W : Fin n → κ → Fin 304 → Fin 613 → ℝ)
    (hW : ∀ j p a b, E j p a b = massNodeT a * W j p a b) {g : ℕ} (X : ℕ → ℕ → ℕ → ℕ)
    (δ : Fin n → κ → ℝ)
    (hδ : ∀ j p a b, |W j p a b - roundedTableV comp φ g X j p a b| ≤ δ j p)
    {lit : ℕ} (hlit : WordsSound 606 lit) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    ∑ a : Fin 304, ∑ b : Fin 613, quarterTrapezoidWeight 303 a * quarterSinWeight 612 b *
        ∑ p, (∑ j, c j * E j p a b) ^ 2 ≤
      (1 + η) * ∑ a : Fin 304, massOmega lit a / (K * (2 ^ g) ^ 2) *
          ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) +
        (1 + 1 / η) * ((∑ a : Fin 304, massOmega lit a) * (∑ j, ∑ p, δ j p ^ 2)) *
          ∑ j, c j ^ 2 := by
  have hw0 : ∀ a : Fin 304, 0 ≤ quarterTrapezoidWeight 303 a :=
    fun a ↦ (quarterTrapezoidWeight_pos (by norm_num) a).le
  have hw'0 : ∀ b : Fin 613, 0 ≤ quarterSinWeight 612 b :=
    fun b ↦ (quarterSinWeight_pos (by norm_num) b).le
  refine (sum_nodes_sq_le_nodeGramOf (N := 303) (P := 612)
    (fun a ↦ quarterTrapezoidWeight 303 a) (fun b ↦ quarterSinWeight 612 b) hw0 hw'0 E
    (fun a ↦ massNodeT a) W (roundedTableV comp φ g X) hW δ hδ (massOmega lit)
    (fun b ↦ quarterSinWeight 612 b) (quarterTrapezoidWeight_mul_massNodeT_sq_le hlit)
    (fun _ ↦ le_rfl) hη c).trans ?_
  rw [sum_quarterSinWeight (by norm_num), mul_one]
  gcongr
  exact sum_nodeGramOf_le_rowGramOf_of_form_le comp (fun b ↦ quarterSinWeight 612 b) φ hMlt hM
    hMb hform (massOmega lit) (massOmega_nonneg lit) X c

/-- **A form whose matrix is a multiple of the node Gram matrix of a mass rule, from approximated
tables and rounded rows.** Let `G i j = C · nodeGramOf τ ω E i j` with `C ≥ 0`, the trapezoid
weights `τ` of the rule with 303 intervals and the sine weights `ω` of the rule with 612
intervals, and let `E`, `W`, the rows `X`, the matrices `M k` and the literal `lit` be as in
`sum_nodes_sq_le_rowGramOf`. Then for every `c` and every `η > 0`,
`∑ᵢⱼ cᵢ cⱼ G i j ≤ C ((1 + η) ∑ₐ Ωₐ / (K (2^g)²) · cᵀ rowGramOf(a) c +
(1 + 1/η) (∑ₐ Ωₐ)(∑ δ²) |c|²)` with `Ω = massOmega lit`. The form of `G` is `C` times the node sum
of the squares of the combinations (`sum_sum_mul_mul_nodeGramOf`), which
`sum_nodes_sq_le_rowGramOf` bounds. The mass form of a layout is a case: its exact rule gives
`hG` with `C = 4π s³`. -/
theorem sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf {κ : Type*} [Fintype κ]
    (comp : κ → Fin 3) (φ : κ → Fin 150 → Fin 613 → ℝ) {Mcol : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ → ℕ → ℤ} {K : ℝ}
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hform : ∀ (k : Fin 3) (v : ℕ → ℝ),
      ∑ p with comp p = k, ∑ b : Fin 613, quarterSinWeight 612 b *
          (∑ l : Fin 150, v l * φ p l b) ^ 2 ≤
        (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (M k l l' : ℝ)) / K)
    {G : Fin n → Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) {E : Fin n → κ → Fin 304 → Fin 613 → ℝ}
    (hG : ∀ i j, G i j = C * nodeGramOf (fun a : Fin 304 ↦ quarterTrapezoidWeight 303 a)
      (fun b : Fin 613 ↦ quarterSinWeight 612 b) E i j)
    (W : Fin n → κ → Fin 304 → Fin 613 → ℝ)
    (hW : ∀ j p a b, E j p a b = massNodeT a * W j p a b) {g : ℕ} (X : ℕ → ℕ → ℕ → ℕ)
    (δ : Fin n → κ → ℝ)
    (hδ : ∀ j p a b, |W j p a b - roundedTableV comp φ g X j p a b| ≤ δ j p)
    {lit : ℕ} (hlit : WordsSound 606 lit) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * G i j ≤
      C * ((1 + η) * ∑ a : Fin 304, massOmega lit a / (K * (2 ^ g) ^ 2) *
          ∑ i, ∑ j, c i * c j * (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) +
        (1 + 1 / η) * ((∑ a : Fin 304, massOmega lit a) * (∑ j, ∑ p, δ j p ^ 2)) *
          ∑ j, c j ^ 2) := by
  have hfac : ∑ i, ∑ j, c i * c j * G i j =
      C * ∑ i, ∑ j, c i * c j * nodeGramOf (fun a : Fin 304 ↦ quarterTrapezoidWeight 303 a)
        (fun b : Fin 613 ↦ quarterSinWeight 612 b) E i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [hG]; ring
  rw [hfac, sum_sum_mul_mul_nodeGramOf]
  exact mul_le_mul_of_nonneg_left
    (sum_nodes_sq_le_rowGramOf comp φ hMlt hM hMb hform E W hW X δ hδ hlit hη c) hC

/-! ### The forms are nonnegative -/

/-- **The form of a row Gram matrix is nonnegative** when the forms of the three integer
matrices are: for integer matrices `M k` whose packed columns `Mcol k` meet the conditions of
`massEntry_eq` and whose forms on the 150 columns are nonnegative, the form of
`rowGramOf R Mcol` is nonnegative for all rows `R` and every `c`. The form of the component `k`
is the form of `M k` at the combined rounded slots (`sum_form_massEntry`). -/
theorem rowGramOf_form_nonneg_of_form_nonneg {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ}
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hpos : ∀ k < 3, ∀ v : ℕ → ℝ,
      0 ≤ ∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (M k l l' : ℝ))
    (R : ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (rowGramOf R Mcol i j : ℝ) := by
  rw [sum_form_rowGramOf]
  refine sum_nonneg fun k _ ↦ ?_
  exact (hpos k k.isLt fun l ↦ ∑ j, c j * (massRounded (R j k) l : ℝ)).trans
    (sum_form_massEntry (hMlt k k.isLt) (hM k k.isLt) (hMb k k.isLt)
      (fun j : Fin n ↦ R j k) c).symm.le

end NavierStokes.Nonuniqueness.FiniteRank
