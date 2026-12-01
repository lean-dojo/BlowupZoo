/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.FiniteRank.MassRowForms
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSums

/-!
# One entry of a mass Gram matrix from rounded rows, from both sides

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs the numbers
`b_j = ⟨Φ_j, v̄⟩` to be small and a lower bound of a squared norm. Both are single entries of a
mass Gram matrix. The mass programs bound the quadratic form of such a matrix from above
(`sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf`, `Exact/FiniteRank/MassRowForms.lean`). Which
bound of one entry, from both sides, do the same rounded rows give?

## The idea

The exact rule of a layout writes an entry as a constant times a node sum
`∑ wₐ w'_b ∑ₖ Eᵢₖ Eⱼₖ` (`nodeGramOf`), with `E = t · W` at the nodes. A certificate has numbers
`V` within `δ` of `W` and row weights `ω` with `w t² ≤ ω ≤ (1 + ε) w t²`. Write `μ = w t²` and
`e = W - V`. Then

`∑ μ w' Wᵢ Wⱼ - ∑ ω w' Vᵢ Vⱼ = ∑ μ w' (eᵢ Vⱼ + Vᵢ eⱼ + eᵢ eⱼ) - ∑ (ω - μ) w' Vᵢ Vⱼ`.

Each of the four sums is bounded by the inequality of Cauchy and Schwarz for a weighted sum.
The weights `μ w'` are at most `ω w'`, the errors are at most `δ`, and
`0 ≤ ω - μ ≤ ε ω`. With `∑ ω w' Vᵢ² ≤ Bᵢ²`, `∑ₖ δᵢₖ² ≤ Δᵢ²` and `(∑ ω)(∑ w') ≤ S²` the
difference is at most `ε Bᵢ Bⱼ + S (Δᵢ Bⱼ + Δⱼ Bᵢ) + S² Δᵢ Δⱼ`.

The numbers `V` of a program are read from rounded rows (`roundedTableV`): a table of the
component `k` is a sum over the 150 columns of the rounded slots of the row of `k` times
numbers `φ`. At a row `a` the node Gram entry of the tables of the component `k` is the
bilinear form of the two rows in the Gram numbers `Γ k` of `φ`, over `(2^g)²`. The row Gram
entry `rowGramOf` is the sum over the three components of the same bilinear form in the
integer matrices `M k`. If `|K Γ k l l' - M k l l'| ≤ ρ` and the slots are at most `B`, the two
differ by at most `ρ (150 B)² / (K (2^g)²)` for each component, and the row weights `ω` add
this up.

## Main results

* `abs_nodeGramOf_sub_nodeGramOf_le` (all finite sets of tables, all `N`, `P`, all weights and
  numbers that meet the hypotheses, all entries `i`, `j`): the node Gram entry of the exact
  tables is within `ε Bᵢ Bⱼ + S (Δᵢ Bⱼ + Δⱼ Bᵢ) + S² Δᵢ Δⱼ` of the node Gram entry of the
  approximations with the row weights `ω`.
* `nodeGramOf_eq_sum_mul_sum_fiber`, `sum_fiber_mul_roundedTableV_eq`,
  `cast_massEntry_eq_sum_fin`, `abs_sum_fiber_sub_massEntry_le` (all finite sets of tables with
  a map to the three components, all `N`, `P`, all rows, all integer matrices whose packed
  columns meet the conditions of `massEntry_eq`): the steps for one row and one component.
* `abs_nodeGramOf_roundedTableV_sub_le` (the same scope, all nonnegative row weights, all
  entries): the node Gram entry of the tables read from rounded rows is within
  `(∑ ω) / (K (2^g)²) · 3 ρ (150 B)²` of `∑ₐ ωₐ / (K (2^g)²) · rowGramOf(a) i j`.
* `nodeGramOf_roundedTableV_self_le` (the same scope): the diagonal entry from above.
* `abs_sub_rowGramOf_le_of_eq_mul_nodeGramOf` (the same scope, all matrices that are a
  constant `C ≥ 0` times the node Gram matrix of the tables for the weights of the rule): one
  entry of such a matrix from the row Gram entries, from both sides.

## Relations

Uses `nodeGramOf` (`Exact/Trial/NodeGram.lean`), `roundedTableV`, `cast_rowGramOf`
(`Exact/FiniteRank/MassRowForms.lean`), `rowGramOf` (`Exact/Trial/MassRowPrograms.lean`), level
8's `massEntry_eq` and `massRounded` (`Profile/FiniteRank/MassGramRows.lean`), Mathlib's
`Finset.sum_fiberwise` and the statements on weighted finite sums of
`Upstream/PDEAtlas/Analysis/Scalar/WeightedSums.lean`:
`PDE.Analysis.abs_sum_mul_mul_sub_sum_mul_mul_le`, `sum_prod_prod_mul_mul`,
`sum_sum_mul_sum_mul_sum_eq`, `abs_mul_sum_sum_sub_sum_sum_le`, `abs_div_sub_div_mul_le` and
`abs_mul_sub_div_mul_le`. The upper bound of the
quadratic form of the same node Gram matrix is `sum_nodes_sq_le_nodeGramOf`
(`Exact/Trial/NodeGram.lean`), and with rounded rows
`sum_sum_mul_mul_le_rowGramOf_of_eq_mul_nodeGramOf` (`Exact/FiniteRank/MassRowForms.lean`); this
module is for single entries. The even statement `FiniteRank.abs_sum_sum_mul_mul_le`
(`Exact/Trial/GradNodes.lean`) is the case of two ranges of
`PDE.Analysis.abs_sum_sum_mul_mul_le_of_abs_le`, which `abs_mul_sum_sum_sub_sum_sum_le` uses;
that module is not imported here, so the link is not proved in Lean.

## What stays open

The bounds need row weights `ω` that are close to `w t²` from both sides, a bound `B` of the
rounded slots and the distance `ρ` of the integer matrices from `K` times the Gram numbers,
entry by entry; no instance is in this module. The instance for the stored odd layout is
`OddFields.abs_integral_inner_sub_rowGramOf_le` (`Exact/OddFields/MassCross.lean`), which
`ExactCert/OddFields/CrossFinal.lean` applies to the 25 odd inverse fields and the
eigenfunction of November. The bound of the rounding of the matrices uses
`|R i l| ≤ B` for every slot, so it has the factor `(150 B)²`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-! ### The node Gram entry from approximated tables -/

/-- **One entry of the node Gram matrix from approximated tables, from both sides.** Let the
numbers `E j k a b` at the nodes be `t a · W j k a b`, let `V` be within `δ j k` of `W`, and let
the row weights `ω` satisfy `w t² ≤ ω ≤ (1 + ε) w t²` for nonnegative weights `w`, `w'` and
`ε ≥ 0`. For two indices `i`, `j` let `Bᵢ, Bⱼ, Δᵢ, Δⱼ, S ≥ 0` with
`nodeGramOf ω w' V i i ≤ Bᵢ²`, `nodeGramOf ω w' V j j ≤ Bⱼ²`, `∑ₖ δᵢₖ² ≤ Δᵢ²`, `∑ₖ δⱼₖ² ≤ Δⱼ²`
and `(∑ ω)(∑ w') ≤ S²`. Then
`|nodeGramOf w w' E i j - nodeGramOf ω w' V i j| ≤ ε Bᵢ Bⱼ + S (Δᵢ Bⱼ + Δⱼ Bᵢ) + S² Δᵢ Δⱼ`.
It is `PDE.Analysis.abs_sum_mul_mul_sub_sum_mul_mul_le` on the rows, nodes and tables, with the
weights `μ = w t² w'` and `ν = ω w'`. -/
theorem abs_nodeGramOf_sub_nodeGramOf_le {κ : Type*} [Fintype κ] {N P n : ℕ}
    (w : Fin (N + 1) → ℝ) (w' : Fin (P + 1) → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw'0 : ∀ b, 0 ≤ w' b)
    (E : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (W V : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ)
    (hW : ∀ j k a b, E j k a b = t a * W j k a b)
    (δ : Fin n → κ → ℝ) (hδ : ∀ j k a b, |W j k a b - V j k a b| ≤ δ j k)
    (ω : Fin (N + 1) → ℝ) (hω : ∀ a, w a * t a ^ 2 ≤ ω a) {ε : ℝ} (hε : 0 ≤ ε)
    (hωε : ∀ a, ω a ≤ (1 + ε) * (w a * t a ^ 2))
    (i j : Fin n) {Bi Bj Δi Δj S : ℝ} (hBi : 0 ≤ Bi) (hBj : 0 ≤ Bj) (hΔi : 0 ≤ Δi)
    (hΔj : 0 ≤ Δj) (hS : 0 ≤ S)
    (hNi : nodeGramOf ω w' V i i ≤ Bi ^ 2) (hNj : nodeGramOf ω w' V j j ≤ Bj ^ 2)
    (hδi : ∑ k, δ i k ^ 2 ≤ Δi ^ 2) (hδj : ∑ k, δ j k ^ 2 ≤ Δj ^ 2)
    (hSum : (∑ a, ω a) * (∑ b, w' b) ≤ S ^ 2) :
    |nodeGramOf w w' E i j - nodeGramOf ω w' V i j| ≤
      ε * (Bi * Bj) + S * (Δi * Bj + Δj * Bi) + S ^ 2 * (Δi * Δj) := by
  have hE : nodeGramOf w w' E i j = ∑ x : Fin (N + 1) × Fin (P + 1) × κ,
      w x.1 * t x.1 ^ 2 * w' x.2.1 * (W i x.2.2 x.1 x.2.1 * W j x.2.2 x.1 x.2.1) := by
    unfold nodeGramOf
    exact sum_congr rfl fun x _ ↦ by rw [hW i, hW j]; ring
  have hV : nodeGramOf ω w' V i j = ∑ x : Fin (N + 1) × Fin (P + 1) × κ,
      ω x.1 * w' x.2.1 * (V i x.2.2 x.1 x.2.1 * V j x.2.2 x.1 x.2.1) := rfl
  have hVV : ∀ i : Fin n, ∑ x : Fin (N + 1) × Fin (P + 1) × κ,
      ω x.1 * w' x.2.1 * V i x.2.2 x.1 x.2.1 ^ 2 = nodeGramOf ω w' V i i := fun i ↦ by
    unfold nodeGramOf
    exact sum_congr rfl fun x _ ↦ by rw [sq]
  have hD : ∀ (i : Fin n) {Δ : ℝ}, ∑ k, δ i k ^ 2 ≤ Δ ^ 2 →
      ∑ x : Fin (N + 1) × Fin (P + 1) × κ, ω x.1 * w' x.2.1 * δ i x.2.2 ^ 2 ≤
        (S * Δ) ^ 2 := by
    intro i Δ h
    rw [PDE.Analysis.sum_prod_prod_mul_mul ω w' (fun k ↦ δ i k ^ 2), mul_pow]
    exact mul_le_mul hSum h (sum_nonneg fun k _ ↦ sq_nonneg _) (sq_nonneg S)
  have key : |(∑ x : Fin (N + 1) × Fin (P + 1) × κ,
        w x.1 * t x.1 ^ 2 * w' x.2.1 * (W i x.2.2 x.1 x.2.1 * W j x.2.2 x.1 x.2.1)) -
      ∑ x : Fin (N + 1) × Fin (P + 1) × κ,
        ω x.1 * w' x.2.1 * (V i x.2.2 x.1 x.2.1 * V j x.2.2 x.1 x.2.1)| ≤
      ε * (Bi * Bj) + (S * Δi * Bj + S * Δj * Bi) + S * Δi * (S * Δj) :=
    PDE.Analysis.abs_sum_mul_mul_sub_sum_mul_mul_le univ
      (μ := fun x : Fin (N + 1) × Fin (P + 1) × κ ↦ w x.1 * t x.1 ^ 2 * w' x.2.1)
      (ν := fun x ↦ ω x.1 * w' x.2.1)
      (p := fun x ↦ W i x.2.2 x.1 x.2.1) (q := fun x ↦ W j x.2.2 x.1 x.2.1)
      (p' := fun x ↦ V i x.2.2 x.1 x.2.1) (q' := fun x ↦ V j x.2.2 x.1 x.2.1)
      (a := fun x ↦ δ i x.2.2) (b := fun x ↦ δ j x.2.2)
      (fun x _ ↦ mul_nonneg (mul_nonneg (hw0 _) (sq_nonneg _)) (hw'0 _))
      (fun x _ ↦ mul_le_mul_of_nonneg_right (hω _) (hw'0 _)) hε
      (fun x _ ↦ (mul_le_mul_of_nonneg_right (hωε _) (hw'0 _)).trans_eq (mul_assoc _ _ _))
      (fun x _ ↦ hδ i _ _ _) (fun x _ ↦ hδ j _ _ _) hBi hBj (mul_nonneg hS hΔi)
      (mul_nonneg hS hΔj) ((hVV i).trans_le hNi) ((hVV j).trans_le hNj) (hD i hδi) (hD j hδj)
  rw [hE, hV]
  exact key.trans (le_of_eq (by ring))

/-! ### The node Gram entry of tables read from rounded rows -/

/-- **The node Gram entry by rows and components**, for all finite sets of tables with a map
`comp` to the three components, all weights and all node values `V`:
`nodeGramOf ω w' V i j = ∑ₐ ωₐ ∑ₖ ∑_{comp p = k} ∑_b w'_b V i p a b · V j p a b`. The sum over
the rows, nodes and tables is split, and the tables are grouped by their components
(`Finset.sum_fiberwise`). -/
theorem nodeGramOf_eq_sum_mul_sum_fiber {κ : Type*} [Fintype κ] {N P n : ℕ} (comp : κ → Fin 3)
    (ω : Fin (N + 1) → ℝ) (w' : Fin (P + 1) → ℝ)
    (V : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ) (i j : Fin n) :
    nodeGramOf ω w' V i j = ∑ a, ω a * ∑ k : Fin 3, ∑ p with comp p = k, ∑ b,
      w' b * (V i p a b * V j p a b) := by
  unfold nodeGramOf
  rw [Fintype.sum_prod_type' (fun a (y : Fin (P + 1) × κ) ↦
    ω a * w' y.1 * (V i y.2 a y.1 * V j y.2 a y.1))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type' (fun b p ↦ ω a * w' b * (V i p a b * V j p a b)), sum_comm,
    Finset.sum_fiberwise univ comp (fun p ↦ ∑ b, w' b * (V i p a b * V j p a b)), mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ ↦ mul_assoc _ _ _

/-- **The tables of one component at one row, as a bilinear form of their Gram numbers.** For
the tables `p` with `comp p = k`, a row `a` and two fields `i`, `j`, with the rounded slots
`R j l = massRounded (X j k a) l`:
`∑_{comp p = k} ∑_b w'_b V i p a b · V j p a b = (∑ₗ ∑ₗ' R i l · R j l' · Γ k l l') / (2^g)²`
with `V = roundedTableV comp φ g X` and the Gram numbers
`Γ k l l' = ∑_{comp p = k} ∑_b w'_b φ p l b · φ p l' b`. A table of the component `k` reads the
row of `k`; the sums are exchanged by `PDE.Analysis.sum_sum_mul_sum_mul_sum_eq`. -/
theorem sum_fiber_mul_roundedTableV_eq {κ : Type*} [Fintype κ] {N P n : ℕ} (comp : κ → Fin 3)
    (w' : Fin (P + 1) → ℝ) (φ : κ → Fin 150 → Fin (P + 1) → ℝ) (g : ℕ) (X : ℕ → ℕ → ℕ → ℕ)
    (i j : Fin n) (k : Fin 3) (a : Fin (N + 1)) :
    ∑ p with comp p = k, ∑ b, w' b *
        (roundedTableV comp φ g X i p a b * roundedTableV comp φ g X j p a b) =
      (∑ l : Fin 150, ∑ l' : Fin 150,
        (massRounded (X i k a) l : ℝ) * (massRounded (X j k a) l' : ℝ) *
          ∑ p with comp p = k, ∑ b, w' b * (φ p l b * φ p l' b)) / (2 ^ g) ^ 2 := by
  rw [← PDE.Analysis.sum_sum_mul_sum_mul_sum_eq (univ.filter fun p ↦ comp p = k) w' φ
    (fun l : Fin 150 ↦ (massRounded (X i k a) l : ℝ))
    (fun l : Fin 150 ↦ (massRounded (X j k a) l : ℝ)), sum_div]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpk : comp p = k := (mem_filter.mp hp).2
  rw [sum_div]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [roundedTableV, roundedTableV, hpk]
  ring

/-- **The integer entry `massEntry` as a double sum over the 150 columns**, in real numbers:
for an integer matrix `M` whose packed columns `Mcol` meet the conditions of `massEntry_eq`,
`massEntry (massSpread Hi) (massCombined Hj Mcol) = ∑ₗ ∑ₗ' R i l · R j l' · M l l'` with the
rounded slots `R i l = massRounded Hi l`, `R j l' = massRounded Hj l'`, the sums over
`Fin 150`. It is `massEntry_eq` with the cast moved inside. -/
theorem cast_massEntry_eq_sum_fin {Hi Hj : ℕ} {Mcol : ℕ → ℕ} {M : ℕ → ℕ → ℤ}
    (hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150))
    (hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') = M l l')
    (hMb : ∀ l < 150, ∀ l' < 150, (M l l').natAbs ≤ 2 ^ 216) :
    (massEntry (massSpread Hi) (massCombined Hj Mcol) : ℝ) =
      ∑ l : Fin 150, ∑ l' : Fin 150,
        (massRounded Hi l : ℝ) * (massRounded Hj l' : ℝ) * (M l l' : ℝ) := by
  have hentry : (massEntry (massSpread Hi) (massCombined Hj Mcol) : ℝ) =
      ∑ l ∈ range 150, (massRounded Hi l : ℝ) *
        ∑ l' ∈ range 150, (massRounded Hj l' : ℝ) * (M l l' : ℝ) := by
    rw [massEntry_eq hMlt hM hMb]
    push_cast
    rfl
  rw [hentry, ← Fin.sum_univ_eq_sum_range (fun l ↦ (massRounded Hi l : ℝ) *
    ∑ l' ∈ range 150, (massRounded Hj l' : ℝ) * (M l l' : ℝ)) 150]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l' ↦ (massRounded Hj l' : ℝ) * (M l l' : ℝ)) 150,
    mul_sum]
  exact sum_congr rfl fun l' _ ↦ (mul_assoc _ _ _).symm

/-- **One component at one row: the tables against the integer entry.** Let `K > 0`, let the
packed columns `Mcol k` of the integer matrices `M k` meet the conditions of `massEntry_eq`,
let `|K Γ k l l' - M k l l'| ≤ ρ` for the Gram numbers
`Γ k l l' = ∑_{comp p = k} ∑_b w'_b φ p l b · φ p l' b`, and let the rounded slots of the rows
`X j k a` be at most `B` in absolute value. Then for every component `k`, row `a` and fields
`i`, `j`, the sum `∑_{comp p = k} ∑_b w'_b V i p a b · V j p a b` of the tables
`V = roundedTableV comp φ g X` is within `ρ (150 B)² / (K (2^g)²)` of
`massEntry / (K (2^g)²)`. Both are double sums over the 150 columns, and their entries differ
by at most `ρ / K`. -/
theorem abs_sum_fiber_sub_massEntry_le {κ : Type*} [Fintype κ] {N P n : ℕ} (comp : κ → Fin 3)
    (w' : Fin (P + 1) → ℝ) (φ : κ → Fin 150 → Fin (P + 1) → ℝ)
    {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ} {K ρ B : ℝ} (hK : 0 < K)
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hdev : ∀ (k : Fin 3) (l l' : Fin 150),
      |K * (∑ p with comp p = k, ∑ b, w' b * (φ p l b * φ p l' b)) - (M k l l' : ℝ)| ≤ ρ)
    {g : ℕ} (X : ℕ → ℕ → ℕ → ℕ)
    (hB : ∀ (j : Fin n) (k : Fin 3) (a : Fin (N + 1)) (l : Fin 150),
      |(massRounded (X j k a) l : ℝ)| ≤ B)
    (i j : Fin n) (k : Fin 3) (a : Fin (N + 1)) :
    |∑ p with comp p = k, ∑ b, w' b *
          (roundedTableV comp φ g X i p a b * roundedTableV comp φ g X j p a b) -
        (massEntry (massSpread (X i k a)) (massCombined (X j k a) (Mcol k)) : ℝ) /
          (K * (2 ^ g) ^ 2)| ≤
      ρ * (150 * B) ^ 2 / (K * (2 ^ g) ^ 2) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hdev k 0 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i k a 0)
  have hsum : ∀ j : Fin n, ∑ l : Fin 150, |(massRounded (X j k a) l : ℝ)| ≤ 150 * B :=
    fun j ↦ (sum_le_sum fun l _ ↦ hB j k a l).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num)
  rw [sum_fiber_mul_roundedTableV_eq comp w' φ g X i j k a,
    cast_massEntry_eq_sum_fin (hMlt k k.isLt) (hM k k.isLt) (hMb k k.isLt)]
  refine PDE.Analysis.abs_div_sub_div_mul_le hK (by positivity) ?_
  refine (PDE.Analysis.abs_mul_sum_sum_sub_sum_sum_le univ univ
    (fun l : Fin 150 ↦ (massRounded (X i k a) l : ℝ))
    (fun l : Fin 150 ↦ (massRounded (X j k a) l : ℝ)) _ _
    fun l _ l' _ ↦ hdev k l l').trans ?_
  calc ρ * (∑ l : Fin 150, |(massRounded (X i k a) l : ℝ)|) *
        ∑ l' : Fin 150, |(massRounded (X j k a) l' : ℝ)|
      ≤ ρ * (150 * B) * (150 * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hsum i) hρ) (hsum j)
          (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    _ = ρ * (150 * B) ^ 2 := by ring

/-- **One entry of the node Gram matrix of tables read from rounded rows is the row-weighted
row Gram entry, up to the rounding of the integer matrices.** The tables `p` of a finite set
read the row of their component `comp p`. Let `K > 0`, let the packed columns `Mcol k` of the
integer matrices `M k` meet the conditions of `massEntry_eq`, let the entries `M k l l'` be
within `ρ` of `K` times the Gram numbers `∑_{comp p = k} ∑_b w'_b φ p l b · φ p l' b`, and let
the rounded slots of the rows `X j k a` be at most `B` in absolute value. Then for nonnegative
row weights `ω` and all `i`, `j`,
`|nodeGramOf ω w' (roundedTableV comp φ g X) i j - ∑ₐ ωₐ / (K (2^g)²) · rowGramOf(a) i j| ≤
(∑ₐ ωₐ) / (K (2^g)²) · 3 ρ (150 B)²`. For each row and component this is
`abs_sum_fiber_sub_massEntry_le`; there are three components. -/
theorem abs_nodeGramOf_roundedTableV_sub_le {κ : Type*} [Fintype κ] {N P n : ℕ}
    (comp : κ → Fin 3) (w' : Fin (P + 1) → ℝ) (φ : κ → Fin 150 → Fin (P + 1) → ℝ)
    {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ} {K ρ B : ℝ} (hK : 0 < K)
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hdev : ∀ (k : Fin 3) (l l' : Fin 150),
      |K * (∑ p with comp p = k, ∑ b, w' b * (φ p l b * φ p l' b)) - (M k l l' : ℝ)| ≤ ρ)
    {g : ℕ} (ω : Fin (N + 1) → ℝ) (hω0 : ∀ a, 0 ≤ ω a) (X : ℕ → ℕ → ℕ → ℕ)
    (hB : ∀ (j : Fin n) (k : Fin 3) (a : Fin (N + 1)) (l : Fin 150),
      |(massRounded (X j k a) l : ℝ)| ≤ B)
    (i j : Fin n) :
    |nodeGramOf ω w' (roundedTableV comp φ g X) i j -
        ∑ a : Fin (N + 1), ω a / (K * (2 ^ g) ^ 2) *
          (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ)| ≤
      (∑ a, ω a) / (K * (2 ^ g) ^ 2) * (3 * (ρ * (150 * B) ^ 2)) := by
  have hrow : ∀ a : Fin (N + 1),
      |∑ k : Fin 3, ∑ p with comp p = k, ∑ b, w' b *
            (roundedTableV comp φ g X i p a b * roundedTableV comp φ g X j p a b) -
          (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) / (K * (2 ^ g) ^ 2)| ≤
        3 * (ρ * (150 * B) ^ 2) / (K * (2 ^ g) ^ 2) := by
    intro a
    rw [cast_rowGramOf, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun k _ ↦ abs_sum_fiber_sub_massEntry_le comp w' φ hK hMlt hM hMb hdev
      (g := g) X hB i j k a).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [nodeGramOf_eq_sum_mul_sum_fiber comp ω w' (roundedTableV comp φ g X) i j,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_div, sum_mul]
  exact sum_le_sum fun a _ ↦ PDE.Analysis.abs_mul_sub_div_mul_le (hω0 a) (hrow a)

/-- **A diagonal node Gram entry of tables read from rounded rows, from above**: under the
hypotheses of `abs_nodeGramOf_roundedTableV_sub_le`, for every `i`,
`nodeGramOf ω w' (roundedTableV comp φ g X) i i ≤ ∑ₐ ωₐ / (K (2^g)²) · rowGramOf(a) i i +
(∑ₐ ωₐ) / (K (2^g)²) · 3 ρ (150 B)²`. This is a bound `Bᵢ²` for the hypothesis `hNi` of
`abs_nodeGramOf_sub_nodeGramOf_le` from the same row Gram entries. -/
theorem nodeGramOf_roundedTableV_self_le {κ : Type*} [Fintype κ] {N P n : ℕ}
    (comp : κ → Fin 3) (w' : Fin (P + 1) → ℝ) (φ : κ → Fin 150 → Fin (P + 1) → ℝ)
    {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ} {K ρ B : ℝ} (hK : 0 < K)
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hdev : ∀ (k : Fin 3) (l l' : Fin 150),
      |K * (∑ p with comp p = k, ∑ b, w' b * (φ p l b * φ p l' b)) - (M k l l' : ℝ)| ≤ ρ)
    {g : ℕ} (ω : Fin (N + 1) → ℝ) (hω0 : ∀ a, 0 ≤ ω a) (X : ℕ → ℕ → ℕ → ℕ)
    (hB : ∀ (j : Fin n) (k : Fin 3) (a : Fin (N + 1)) (l : Fin 150),
      |(massRounded (X j k a) l : ℝ)| ≤ B)
    (i : Fin n) :
    nodeGramOf ω w' (roundedTableV comp φ g X) i i ≤
      ∑ a : Fin (N + 1), ω a / (K * (2 ^ g) ^ 2) *
          (rowGramOf (fun j k ↦ X j k a) Mcol i i : ℝ) +
        (∑ a, ω a) / (K * (2 ^ g) ^ 2) * (3 * (ρ * (150 * B) ^ 2)) :=
  sub_le_iff_le_add'.mp (le_of_abs_le
    (abs_nodeGramOf_roundedTableV_sub_le comp w' φ hK hMlt hM hMb hdev (g := g) ω hω0 X hB
      i i))

/-! ### One entry of a matrix that is a multiple of a node Gram matrix -/

/-- **One entry of a matrix that is a multiple of the node Gram matrix of a rule, from rounded
rows, from both sides.** Let `G i j = C · nodeGramOf w w' E i j` with `C ≥ 0`, under the
hypotheses of `abs_nodeGramOf_sub_nodeGramOf_le` for the tables `V = roundedTableV comp φ g X`
read from rounded rows and of `abs_nodeGramOf_roundedTableV_sub_le` for the integer matrices.
Then
`|G i j - C ∑ₐ ωₐ / (K (2^g)²) · rowGramOf(a) i j| ≤ C (ε Bᵢ Bⱼ + S (Δᵢ Bⱼ + Δⱼ Bᵢ) + S² Δᵢ Δⱼ +
(∑ₐ ωₐ) / (K (2^g)²) · 3 ρ (150 B)²)`. The two statements are joined by the triangle
inequality; the row weights `ω` are nonnegative because `0 ≤ w t² ≤ ω`. The mass pairing of two
fields of a layout is a case: its exact rule gives `hG`. -/
theorem abs_sub_rowGramOf_le_of_eq_mul_nodeGramOf {κ : Type*} [Fintype κ] {N P n : ℕ}
    (w : Fin (N + 1) → ℝ) (w' : Fin (P + 1) → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw'0 : ∀ b, 0 ≤ w' b)
    (E : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (W : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ)
    (hW : ∀ j k a b, E j k a b = t a * W j k a b)
    (comp : κ → Fin 3) (φ : κ → Fin 150 → Fin (P + 1) → ℝ) {g : ℕ} (X : ℕ → ℕ → ℕ → ℕ)
    (δ : Fin n → κ → ℝ)
    (hδ : ∀ j k a b, |W j k a b - roundedTableV comp φ g X j k a b| ≤ δ j k)
    (ω : Fin (N + 1) → ℝ) (hω : ∀ a, w a * t a ^ 2 ≤ ω a) {ε : ℝ} (hε : 0 ≤ ε)
    (hωε : ∀ a, ω a ≤ (1 + ε) * (w a * t a ^ 2))
    (i j : Fin n) {Bi Bj Δi Δj S : ℝ} (hBi : 0 ≤ Bi) (hBj : 0 ≤ Bj) (hΔi : 0 ≤ Δi)
    (hΔj : 0 ≤ Δj) (hS : 0 ≤ S)
    (hNi : nodeGramOf ω w' (roundedTableV comp φ g X) i i ≤ Bi ^ 2)
    (hNj : nodeGramOf ω w' (roundedTableV comp φ g X) j j ≤ Bj ^ 2)
    (hδi : ∑ k, δ i k ^ 2 ≤ Δi ^ 2) (hδj : ∑ k, δ j k ^ 2 ≤ Δj ^ 2)
    (hSum : (∑ a, ω a) * (∑ b, w' b) ≤ S ^ 2)
    {Mcol : ℕ → ℕ → ℕ} {M : ℕ → ℕ → ℕ → ℤ} {K ρ B : ℝ} (hK : 0 < K)
    (hMlt : ∀ k < 3, ∀ l' < 150, Mcol k l' < 2 ^ (massWidth * 150))
    (hM : ∀ k < 3, ∀ l < 150, ∀ l' < 150,
      signedSlot massWidth (149 - l) (Mcol k l') = M k l l')
    (hMb : ∀ k < 3, ∀ l < 150, ∀ l' < 150, (M k l l').natAbs ≤ 2 ^ 216)
    (hdev : ∀ (k : Fin 3) (l l' : Fin 150),
      |K * (∑ p with comp p = k, ∑ b, w' b * (φ p l b * φ p l' b)) - (M k l l' : ℝ)| ≤ ρ)
    (hB : ∀ (j : Fin n) (k : Fin 3) (a : Fin (N + 1)) (l : Fin 150),
      |(massRounded (X j k a) l : ℝ)| ≤ B)
    {G : Fin n → Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ i j, G i j = C * nodeGramOf w w' E i j) :
    |G i j - C * ∑ a : Fin (N + 1), ω a / (K * (2 ^ g) ^ 2) *
        (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ)| ≤
      C * (ε * (Bi * Bj) + S * (Δi * Bj + Δj * Bi) + S ^ 2 * (Δi * Δj) +
        (∑ a, ω a) / (K * (2 ^ g) ^ 2) * (3 * (ρ * (150 * B) ^ 2))) := by
  have hω0 : ∀ a, 0 ≤ ω a := fun a ↦ (mul_nonneg (hw0 a) (sq_nonneg _)).trans (hω a)
  have ha := abs_nodeGramOf_sub_nodeGramOf_le w w' hw0 hw'0 E t W (roundedTableV comp φ g X)
    hW δ hδ ω hω hε hωε i j hBi hBj hΔi hΔj hS hNi hNj hδi hδj hSum
  have hb := abs_nodeGramOf_roundedTableV_sub_le comp w' φ hK hMlt hM hMb hdev (g := g) ω hω0
    X hB i j
  rw [hG, ← mul_sub, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (nodeGramOf ω w' (roundedTableV comp φ g X) i j) _).trans
      (add_le_add ha hb)) hC

end NavierStokes.Nonuniqueness.FiniteRank
