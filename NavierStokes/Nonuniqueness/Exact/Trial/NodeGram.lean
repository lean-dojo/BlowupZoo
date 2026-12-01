/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GramRules
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassNodes
public import PDE.Analysis.LinearAlgebra.InnerProduct

/-!
# Mass and gradient energies of a combination of decaying fields from node approximations

## Motivation

The exact rules give `∫ |∑ⱼ cⱼ φⱼ|²` and `∑ᵢ ∫ |∑ⱼ cⱼ ∂ᵢφⱼ|²` as sums over nodes of squares of
table values. A certificate does not have the table values. It has rational numbers close to
them. Which upper bound of the two quadratic forms, for all `c` at once, follows from such
numbers?

## The idea

Level 8 answers this for the mass (`integral_norm_sq_sum_smul_le_of_nodes`): if the table value
at a node is `tₐ` times a number `W`, if `V` is within `δ` of `W`, and if `ω ≥ w t²`, `ω' ≥ w'`
bound the weights, then the form is at most
`4π s³ ((1 + η) cᵀ A c + (1 + 1/η) (∑ω)(∑ω')(∑δ²) |c|²)` for fields of scale `s`,
with the node Gram matrix `A` of the numbers `V`. The proof is the inequality
`(x + e)² ≤ (1 + η) x² + (1 + 1/η) e²` at every node and Cauchy and Schwarz for the errors. It
does not use that there are three components. Here it is stated for any finite set of
components (`sum_nodes_sq_le_nodeGramOf`), and applied to the nine weighted gradient tables.
For the gradient the factor is `tₐ = sin βₐ / cos² βₐ` at the interior nodes and `0` at the two
ends, and `W` is the value of level 8's gradient table (`eval_weightedGradientTrig_node`).

## Main results

* `nodeGramOf`, `sum_sum_mul_mul_nodeGramOf` (scope: all finite sets of components).
* `sum_nodes_sq_le_nodeGramOf` (all finite sets of components, all nonnegative weights): the
  bound of a weighted node sum of squares of combinations.
* `gradNodeT`, `DecayingCoefficients.eval_weightedGradientTrig_node` (all decaying fields, all
  `N > 0`): the weighted gradient at a node of the trapezoid rule.
* `sum_nodes_combinedWeightedGradient_sq_le` (all families of decaying fields, all `N, P > 0`):
  the node sum of the gradient rule from node approximations, with no integral in the statement.
* `sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes` (all families of decaying fields of one
  positive scale, all `N`, `P` with `2M+5 < 2N`, `2L+1 ≤ P`): the gradient energy of every
  combination from node approximations.

## Relations

`nodeGram` of level 8 (`Profile/FiniteRank/MassNodes.lean`) is `nodeGramOf` for `Fin 3`
(`nodeGram_eq_nodeGramOf`), and `integral_norm_sq_sum_smul_le_of_nodes` is
`sum_nodes_sq_le_nodeGramOf` after `integral_norm_sq_sum_smul_cartesianVelocity_eq_nodes`: an
`example` with the type of level 8's theorem proves it this way. The
gradient statement uses `sum_integral_norm_sq_sum_smul_fderiv_eq_nodes`
(`Exact/Trial/GramRules.lean`). Its left side is that of the hypothesis `hV` of
`November.even_grad_amplification_le_of_upper`. The inequality at a node is PDEAtlas's
`PDE.Analysis.norm_add_sq_le_young` (`PDE/Analysis/LinearAlgebra/InnerProduct.lean`) for real
numbers.

## What stays open

Lower bounds of the two forms are not stated: Remark 8 needs upper bounds only.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open CAS.Analysis

variable {M L n : ℕ}

/-! ### Node sums for any finite set of components -/

/-- The node Gram matrix `∑ₐ ∑_b ωₐ ω'_b ∑ₖ Vᵢₖ(a, b) Vⱼₖ(a, b)` of node values `V` with
components `k` in a finite type. -/
def nodeGramOf {κ : Type*} [Fintype κ] {N P : ℕ} (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (V : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ) (i j : Fin n) : ℝ :=
  ∑ x : Fin (N + 1) × Fin (P + 1) × κ,
    ω x.1 * ω' x.2.1 * (V i x.2.2 x.1 x.2.1 * V j x.2.2 x.1 x.2.1)

/-- Level 8's node Gram matrix is the case of three components. -/
theorem nodeGram_eq_nodeGramOf {N P : ℕ} (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (V : Fin n → Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ) :
    nodeGram ω ω' V = nodeGramOf ω ω' V := rfl

/-- The quadratic form of the node Gram matrix is the weighted sum of squared combinations. -/
theorem sum_sum_mul_mul_nodeGramOf {κ : Type*} [Fintype κ] {N P : ℕ} (ω : Fin (N + 1) → ℝ)
    (ω' : Fin (P + 1) → ℝ) (V : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * nodeGramOf ω ω' V i j =
      ∑ a, ∑ b, ω a * ω' b * ∑ k, (∑ j, c j * V j k a b) ^ 2 := by
  -- The proof of `sum_sum_mul_mul_nodeGram`, with `κ` for `Fin 3`.
  have h := sum_sum_mul_mul_sum_eq c (fun x : Fin (N + 1) × Fin (P + 1) × κ ↦
    ω x.1 * ω' x.2.1) (fun i x ↦ V i x.2.2 x.1 x.2.1)
  unfold nodeGramOf
  rw [h, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]

/-- **A weighted node sum of squares of combinations from node approximations.** Let `E j k a b`
be numbers with `E = t a · W`, let `V` be within `δ j k` of `W`, and let `ω ≥ w t²`, `ω' ≥ w'`
for nonnegative weights `w`, `w'`. Then for every `c` and every `η > 0`,
`∑ₐ ∑_b wₐ w'_b ∑ₖ (∑ⱼ cⱼ Eⱼₖ(a, b))² ≤ (1 + η) cᵀ A c + (1 + 1/η) (∑ω)(∑ω')(∑δ²) |c|²`, with
`A = nodeGramOf ω ω' V`. -/
theorem sum_nodes_sq_le_nodeGramOf {κ : Type*} [Fintype κ] {N P : ℕ}
    (w : Fin (N + 1) → ℝ) (w' : Fin (P + 1) → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw'0 : ∀ b, 0 ≤ w' b)
    (E : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ) (t : Fin (N + 1) → ℝ)
    (W V : Fin n → κ → Fin (N + 1) → Fin (P + 1) → ℝ)
    (hW : ∀ j k a b, E j k a b = t a * W j k a b)
    (δ : Fin n → κ → ℝ) (hδ : ∀ j k a b, |W j k a b - V j k a b| ≤ δ j k)
    (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (hω : ∀ a, w a * t a ^ 2 ≤ ω a) (hω' : ∀ b, w' b ≤ ω' b) {η : ℝ} (hη : 0 < η)
    (c : Fin n → ℝ) :
    ∑ a, ∑ b, w a * w' b * ∑ k, (∑ j, c j * E j k a b) ^ 2 ≤
      (1 + η) * ∑ i, ∑ j, c i * c j * nodeGramOf ω ω' V i j +
        (1 + 1 / η) * ((∑ a, ω a) * (∑ b, ω' b) * (∑ j, ∑ k, δ j k ^ 2)) * ∑ j, c j ^ 2 := by
  -- The proof of `integral_norm_sq_sum_smul_le_of_nodes` after its first two rewrites, with the
  -- weights `w`, `w'` and the numbers `E` in the place of the rule and the tables.
  rw [sum_sum_mul_mul_nodeGramOf]
  set D := ∑ j, ∑ k, δ j k ^ 2
  set C := ∑ j, c j ^ 2
  have hδ0 : ∀ j k, 0 ≤ δ j k := fun j k ↦ (abs_nonneg _).trans (hδ j k 0 0)
  have hω0 : ∀ a, 0 ≤ ω a := fun a ↦ (mul_nonneg (hw0 a) (sq_nonneg _)).trans (hω a)
  -- the combination at a node
  have hnode : ∀ (a : Fin (N + 1)) (b : Fin (P + 1)),
      ∑ k, (∑ j, c j * E j k a b) ^ 2 ≤
      t a ^ 2 * ((1 + η) * ∑ k, (∑ j, c j * V j k a b) ^ 2 + (1 + 1 / η) * (D * C)) := by
    intro a b
    have hsplit : ∀ k, ∑ j, c j * E j k a b = t a * (∑ j, c j * V j k a b +
          ∑ j, c j * (W j k a b - V j k a b)) := fun k ↦ by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [hW]; ring
    have herr : ∀ k, (∑ j, c j * (W j k a b - V j k a b)) ^ 2 ≤ C * ∑ j, δ j k ^ 2 := fun k ↦ by
      calc (∑ j, c j * (W j k a b - V j k a b)) ^ 2 ≤
            (∑ j, c j ^ 2) * ∑ j, (W j k a b - V j k a b) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ C * ∑ j, δ j k ^ 2 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_)
              (sum_nonneg fun _ _ ↦ sq_nonneg _)
            exact sq_le_sq' (abs_le.mp (hδ j k a b)).1 (abs_le.mp (hδ j k a b)).2
    have hsum : ∑ k, (∑ j, c j * V j k a b + ∑ j, c j * (W j k a b - V j k a b)) ^ 2 ≤
        (1 + η) * ∑ k, (∑ j, c j * V j k a b) ^ 2 + (1 + 1 / η) * (D * C) := by
      calc ∑ k, (∑ j, c j * V j k a b + ∑ j, c j * (W j k a b - V j k a b)) ^ 2 ≤
            ∑ k, ((1 + η) * (∑ j, c j * V j k a b) ^ 2 +
              (1 + 1 / η) * (∑ j, c j * (W j k a b - V j k a b)) ^ 2) :=
            sum_le_sum fun k _ ↦ by
              simpa only [Real.norm_eq_abs, sq_abs, one_div] using
                PDE.Analysis.norm_add_sq_le_young (∑ j, c j * V j k a b)
                  (∑ j, c j * (W j k a b - V j k a b)) hη
        _ ≤ ∑ k, ((1 + η) * (∑ j, c j * V j k a b) ^ 2 + (1 + 1 / η) * (C * ∑ j, δ j k ^ 2)) :=
            sum_le_sum fun k _ ↦ add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (herr k) (by positivity))
        _ = (1 + η) * ∑ k, (∑ j, c j * V j k a b) ^ 2 + (1 + 1 / η) * (D * C) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
            simp only [D]
            rw [sum_comm (s := univ) (t := univ)]
            ring
    simp only [hsplit, mul_pow]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  -- the weights
  set Q : Fin (N + 1) → Fin (P + 1) → ℝ := fun a b ↦ ∑ k, (∑ j, c j * V j k a b) ^ 2
  have hQ0 : ∀ a b, 0 ≤ (1 + η) * Q a b + (1 + 1 / η) * (D * C) := fun a b ↦ by
    have : 0 ≤ D := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    have : 0 ≤ C := sum_nonneg fun _ _ ↦ sq_nonneg _
    have : 0 ≤ Q a b := sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  calc ∑ a : Fin (N + 1), ∑ b : Fin (P + 1), w a * w' b *
        ∑ k, (∑ j, c j * E j k a b) ^ 2 ≤
      ∑ a, ∑ b, ω a * ω' b * ((1 + η) * Q a b + (1 + 1 / η) * (D * C)) := by
        refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
        calc w a * w' b *
              ∑ k, (∑ j, c j * E j k a b) ^ 2 ≤
            w a * w' b *
              (t a ^ 2 * ((1 + η) * Q a b + (1 + 1 / η) * (D * C))) :=
              mul_le_mul_of_nonneg_left (hnode a b) (mul_nonneg (hw0 a) (hw'0 b))
          _ = (w a * t a ^ 2) * w' b *
              ((1 + η) * Q a b + (1 + 1 / η) * (D * C)) := by ring
          _ ≤ ω a * ω' b * ((1 + η) * Q a b + (1 + 1 / η) * (D * C)) := by
              refine mul_le_mul_of_nonneg_right ?_ (hQ0 a b)
              exact mul_le_mul (hω a) (hω' b) (hw'0 b) (hω0 a)
    _ = (1 + η) * ∑ a, ∑ b, ω a * ω' b * Q a b +
        (1 + 1 / η) * ((∑ a, ω a) * (∑ b, ω' b) * D) * C := by
        simp only [mul_add, sum_add_distrib]
        congr 1
        · rw [mul_sum]
          exact sum_congr rfl fun a _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun b _ ↦ by ring
        · have hK : ∀ K : ℝ, ∑ a, ∑ b, ω a * ω' b * K = (∑ a, ω a) * (∑ b, ω' b) * K :=
            fun K ↦ by
              rw [sum_mul_sum, sum_mul]
              exact sum_congr rfl fun a _ ↦ by rw [sum_mul]
          rw [hK]
          ring

/-- Level 8's `integral_norm_sq_sum_smul_le_of_nodes` from its rule of the mass form and
`sum_nodes_sq_le_nodeGramOf` for three components. The type is that of level 8's theorem. -/
example : type_of% @integral_norm_sq_sum_smul_le_of_nodes := by
  intro M L n F s hs hF N P hN hP hLP t W V hW δ hδ ω ω' hω hω' η hη c
  rw [integral_norm_sq_sum_smul_cartesianVelocity_eq_nodes F hs hF c hN hP hLP]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw0 : ∀ a : Fin (N + 1), 0 ≤ quarterTrapezoidWeight N a := fun a ↦ by
    unfold quarterTrapezoidWeight trapezoidFactor
    split_ifs <;> positivity
  have h := sum_nodes_sq_le_nodeGramOf (fun a : Fin (N + 1) ↦ quarterTrapezoidWeight N a)
    (fun b : Fin (P + 1) ↦ quarterSinWeight P b) hw0 (fun b ↦ (quarterSinWeight_pos hP b).le)
    (fun j k (a : Fin (N + 1)) (b : Fin (P + 1)) ↦
      ((F j).weightedVelocityTrig k).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P)))
    t W V hW δ hδ ω ω' hω hω' hη c
  simpa only [eval_combinedWeightedVelocity, nodeGram_eq_nodeGramOf] using h

/-! ### The weighted gradient at the nodes -/

/-- The factor of the weighted gradient tables at the node `a π / (2N)`: `sin β / cos² β`, and
`0` at `β = π/2`. -/
def gradNodeT (N a : ℕ) : ℝ :=
  if a = N then 0
  else Real.sin (a * Real.pi / (2 * N)) / Real.cos (a * Real.pi / (2 * N)) ^ 2

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- **The weighted gradient tables at the nodes of the trapezoid rule**: `gradNodeT N a` times
the gradient tables of level 8. At `β = π/2` both sides are zero. -/
theorem eval_weightedGradientTrig_node {N : ℕ} (hN : 0 < N) (a : Fin (N + 1)) (θ : ℝ)
    (i j : Fin 3) :
    (B.weightedGradientTrig i j).eval (a * Real.pi / (2 * N)) θ =
      gradNodeT N a * (B.gradientTrig i j).eval (a * Real.pi / (2 * N)) θ := by
  have hπ := Real.pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := a.isLt
  by_cases h3 : (a : ℕ) = N
  · have hβ : ((a : ℕ) : ℝ) * Real.pi / (2 * N) = Real.pi / 2 := by
      rw [h3]
      field_simp
    rw [hβ, B.eval_weightedGradientTrig_pi_div_two, gradNodeT, ite_eq_left h3, zero_mul]
  · have hlt : ((a : ℕ) : ℝ) < N := by exact_mod_cast (show (a : ℕ) < N by omega)
    have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hβ0 : 0 ≤ ((a : ℕ) : ℝ) * Real.pi / (2 * N) := by positivity
    have hβ1 : ((a : ℕ) : ℝ) * Real.pi / (2 * N) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hπ (sub_pos.mpr hlt)]
    have hc : Real.cos (((a : ℕ) : ℝ) * Real.pi / (2 * N)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩).ne'
    rw [B.eval_weightedGradientTrig_eq_mul hc θ i j, gradNodeT, ite_eq_right h3]

end DecayingCoefficients

/-! ### The gradient energy of a combination -/

/-- **The node sum of the gradient rule from node approximations.** With the weighted gradient
tables at the nodes equal to `t a · W`, numbers `V` within `δ` of `W` and weights `ω ≥ w t²`,
`ω' ≥ w'`, the node sum of `sum_integral_norm_sq_sum_smul_fderiv_eq_nodes` is at most
`(1 + η) cᵀ A c + (1 + 1/η) (∑ω)(∑ω')(∑δ²) |c|²` for every `c`, with `A = nodeGramOf ω ω' V`
over the nine entries of the frame matrix. No integral occurs in this statement: it is
`sum_nodes_sq_le_nodeGramOf` for the combined tables, whose node values and weights are read
off from the hypotheses. -/
theorem sum_nodes_combinedWeightedGradient_sq_le (F : Fin n → DecayingCoefficients M L)
    {N P : ℕ} (hN : 0 < N) (hP : 0 < P) (t : Fin (N + 1) → ℝ)
    (W V : Fin n → Fin 3 × Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ)
    (hW : ∀ (j : Fin n) (p : Fin 3 × Fin 3) (a : Fin (N + 1)) (b : Fin (P + 1)),
      ((F j).weightedGradientTrig p.1 p.2).eval (a * Real.pi / (2 * N))
        (b * Real.pi / (2 * P)) = t a * W j p a b)
    (δ : Fin n → Fin 3 × Fin 3 → ℝ)
    (hδ : ∀ (j : Fin n) (p : Fin 3 × Fin 3) (a : Fin (N + 1)) (b : Fin (P + 1)),
      |W j p a b - V j p a b| ≤ δ j p)
    (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (hω : ∀ a : Fin (N + 1), quarterTrapezoidWeight N a * t a ^ 2 ≤ ω a)
    (hω' : ∀ b : Fin (P + 1), quarterSinWeight P b ≤ ω' b) {η : ℝ} (hη : 0 < η)
    (c : Fin n → ℝ) :
    ∑ a : Fin (N + 1), ∑ b : Fin (P + 1), quarterTrapezoidWeight N a * quarterSinWeight P b *
        ∑ p : Fin 3 × Fin 3, ((combinedWeightedGradient F c p).eval (a * Real.pi / (2 * N))
          (b * Real.pi / (2 * P))) ^ 2 ≤
      (1 + η) * ∑ i, ∑ j, c i * c j * nodeGramOf ω ω' V i j +
        (1 + 1 / η) * ((∑ a, ω a) * (∑ b, ω' b) * (∑ j, ∑ p, δ j p ^ 2)) * ∑ j, c j ^ 2 := by
  have hw0 : ∀ a : Fin (N + 1), 0 ≤ quarterTrapezoidWeight N a :=
    fun a ↦ (quarterTrapezoidWeight_pos hN a).le
  have hw'0 : ∀ b : Fin (P + 1), 0 ≤ quarterSinWeight P b :=
    fun b ↦ (quarterSinWeight_pos hP b).le
  simp only [eval_combinedWeightedGradient]
  exact sum_nodes_sq_le_nodeGramOf _ _ hw0 hw'0 _ t W V hW δ hδ ω ω' hω hω' hη c

/-- **The gradient energy of a combination from node approximations.** For decaying fields of
one scale `s > 0` and `N`, `P` with `2M + 5 < 2N`, `2L + 1 ≤ P`, with the weighted gradient
tables at the nodes equal to `t a · W`, numbers `V` within `δ` of `W` and weights `ω ≥ w t²`,
`ω' ≥ w'`:
`∑ᵢ ∫ ‖∑ⱼ cⱼ ∂ᵢφⱼ‖² ≤ 4π s³ ((1 + η) cᵀ A c + (1 + 1/η) (∑ω)(∑ω')(∑δ²) |c|²)` for every `c`,
with `A = nodeGramOf ω ω' V` over the nine entries of the frame matrix. The proof is the exact
rule followed by `sum_nodes_combinedWeightedGradient_sq_le`. -/
theorem sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes (F : Fin n → DecayingCoefficients M L)
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {N P : ℕ} (hN : 2 * M + 5 < 2 * N)
    (hLP : 2 * L + 1 ≤ P) (t : Fin (N + 1) → ℝ)
    (W V : Fin n → Fin 3 × Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ)
    (hW : ∀ (j : Fin n) (p : Fin 3 × Fin 3) (a : Fin (N + 1)) (b : Fin (P + 1)),
      ((F j).weightedGradientTrig p.1 p.2).eval (a * Real.pi / (2 * N))
        (b * Real.pi / (2 * P)) = t a * W j p a b)
    (δ : Fin n → Fin 3 × Fin 3 → ℝ)
    (hδ : ∀ (j : Fin n) (p : Fin 3 × Fin 3) (a : Fin (N + 1)) (b : Fin (P + 1)),
      |W j p a b - V j p a b| ≤ δ j p)
    (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (hω : ∀ a : Fin (N + 1), quarterTrapezoidWeight N a * t a ^ 2 ≤ ω a)
    (hω' : ∀ b : Fin (P + 1), quarterSinWeight P b ≤ ω' b) {η : ℝ} (hη : 0 < η)
    (c : Fin n → ℝ) :
    ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (F k).cartesianVelocity y
        (EuclideanSpace.single i 1)‖ ^ 2 ≤
      4 * Real.pi * s ^ 3 * ((1 + η) * ∑ i, ∑ j, c i * c j * nodeGramOf ω ω' V i j +
        (1 + 1 / η) * ((∑ a, ω a) * (∑ b, ω' b) * (∑ j, ∑ p, δ j p ^ 2)) *
          ∑ j, c j ^ 2) := by
  have hnodes := sum_nodes_combinedWeightedGradient_sq_le F (by omega : 0 < N)
    (by omega : 0 < P) t W V hW δ hδ ω ω' hω hω' hη c
  have hpos : (0 : ℝ) < 4 * Real.pi * s ^ 3 := by positivity
  rw [sum_integral_norm_sq_sum_smul_fderiv_eq_nodes F hs hF c hN hLP]
  exact mul_le_mul_of_nonneg_left hnodes hpos.le

end NavierStokes.Nonuniqueness.FiniteRank
