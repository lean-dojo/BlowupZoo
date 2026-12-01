/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassRule

/-!
# The mass of a combination of decaying fields from node approximations

At the node `βₐ = a π / (2N)` the weighted velocity tables are `tₐ Wₖ` with `tₐ = tan βₐ` and
`W = U` for `a < N`, and `t_N = -1`, `W = ∂_β U` at `β = π/2`
(`DecayingCoefficients.eval_weightedVelocityTrig`, `eval_weightedVelocityTrig_pi_div_two`). If
`Vⱼₖ(a, b)` approximates `Wⱼₖ(βₐ, θ_b)` within `δⱼₖ`, and `ωₐ`, `ω'_b` bound the trapezoid weights
times `tₐ²` and the sine weights, the mass of every combination is at most
`4π s³ ((1 + η) cᵀ A c + (1 + 1/η) (∑ ω) (∑ ω') (∑ δ²) |c|²)` with the node Gram matrix
`A = ∑ₐ ∑_b ωₐ ω'_b ∑ₖ Vₖ(a, b) Vₖ(a, b)ᵀ` (`integral_norm_sq_sum_smul_le_of_nodes`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open CAS.Analysis

variable {M L n : ℕ}

/-- A quadratic form of a weighted sum of outer products is the weighted sum of the squared
combinations. -/
theorem sum_sum_mul_mul_sum_eq {ι α : Type*} [Fintype ι] [Fintype α] (c : ι → ℝ) (f : α → ℝ)
    (g : ι → α → ℝ) :
    ∑ i, ∑ j, c i * c j * ∑ x, f x * (g i x * g j x) = ∑ x, f x * (∑ i, c i * g i x) ^ 2 := by
  have h : ∀ x, f x * (∑ i, c i * g i x) ^ 2 = ∑ i, ∑ j, c i * c j * (f x * (g i x * g j x)) := by
    intro x
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  simp only [h, mul_sum]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

/-- The node Gram matrix `∑ₐ ∑_b ωₐ ω'_b ∑ₖ Vᵢₖ(a, b) Vⱼₖ(a, b)` of node values `V`. -/
def nodeGram {N P : ℕ} (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (V : Fin n → Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ) (i j : Fin n) : ℝ :=
  ∑ x : Fin (N + 1) × Fin (P + 1) × Fin 3,
    ω x.1 * ω' x.2.1 * (V i x.2.2 x.1 x.2.1 * V j x.2.2 x.1 x.2.1)

/-- The quadratic form of the node Gram matrix is the weighted sum of squared combinations. -/
theorem sum_sum_mul_mul_nodeGram {N P : ℕ} (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (V : Fin n → Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * nodeGram ω ω' V i j =
      ∑ a, ∑ b, ω a * ω' b * ∑ k, (∑ j, c j * V j k a b) ^ 2 := by
  have h := sum_sum_mul_mul_sum_eq c (fun x : Fin (N + 1) × Fin (P + 1) × Fin 3 ↦
    ω x.1 * ω' x.2.1) (fun i x ↦ V i x.2.2 x.1 x.2.1)
  unfold nodeGram
  rw [h, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]

/-- `(x + e)² ≤ (1 + η) x² + (1 + 1/η) e²` for `η > 0`. -/
private theorem sq_add_le {x e η : ℝ} (hη : 0 < η) :
    (x + e) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + 1 / η) * e ^ 2 := by
  have h : 0 ≤ (η * x - e) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  have e1 : (1 + η) * x ^ 2 + (1 + 1 / η) * e ^ 2 - (x + e) ^ 2 = (η * x - e) ^ 2 / η := by
    field_simp
    ring
  linarith

/-- **The mass of a combination from node approximations.** -/
theorem integral_norm_sq_sum_smul_le_of_nodes (F : Fin n → DecayingCoefficients M L) {s : ℝ}
    (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {N P : ℕ} (hN : 2 * M + 2 < 2 * N) (hP : 0 < P)
    (hLP : 2 * L ≤ P) (t : Fin (N + 1) → ℝ)
    (W V : Fin n → Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ)
    (hW : ∀ j k (a : Fin (N + 1)) (b : Fin (P + 1)),
      ((F j).weightedVelocityTrig k).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P)) =
        t a * W j k a b)
    (δ : Fin n → Fin 3 → ℝ) (hδ : ∀ j k (a : Fin (N + 1)) (b : Fin (P + 1)),
      |W j k a b - V j k a b| ≤ δ j k)
    (ω : Fin (N + 1) → ℝ) (ω' : Fin (P + 1) → ℝ)
    (hω : ∀ a : Fin (N + 1), quarterTrapezoidWeight N a * t a ^ 2 ≤ ω a)
    (hω' : ∀ b : Fin (P + 1), quarterSinWeight P b ≤ ω' b) {η : ℝ} (hη : 0 < η) (c : Fin n → ℝ) :
    ∫ x, ‖∑ j, c j • (F j).cartesianVelocity x‖ ^ 2 ≤
      4 * Real.pi * s ^ 3 * ((1 + η) * ∑ i, ∑ j, c i * c j * nodeGram ω ω' V i j +
        (1 + 1 / η) * ((∑ a, ω a) * (∑ b, ω' b) * (∑ j, ∑ k, δ j k ^ 2)) *
          ∑ j, c j ^ 2) := by
  rw [integral_norm_sq_sum_smul_cartesianVelocity_eq_nodes F hs hF c hN hP hLP,
    sum_sum_mul_mul_nodeGram]
  have hpos : (0 : ℝ) < 4 * Real.pi * s ^ 3 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  set D := ∑ j, ∑ k, δ j k ^ 2
  set C := ∑ j, c j ^ 2
  have hδ0 : ∀ j k, 0 ≤ δ j k := fun j k ↦ (abs_nonneg _).trans (hδ j k 0 0)
  have hw0 : ∀ a : Fin (N + 1), 0 ≤ quarterTrapezoidWeight N a := fun a ↦ by
    unfold quarterTrapezoidWeight trapezoidFactor
    split_ifs <;> positivity
  have hω0 : ∀ a, 0 ≤ ω a := fun a ↦ (mul_nonneg (hw0 a) (sq_nonneg _)).trans (hω a)
  have hw'0 : ∀ b : Fin (P + 1), 0 ≤ quarterSinWeight P b := fun b ↦ (quarterSinWeight_pos hP b).le
  -- the combination at a node
  have hnode : ∀ (a : Fin (N + 1)) (b : Fin (P + 1)),
      ∑ k, ((combinedWeightedVelocity F c k).eval (a * Real.pi / (2 * N))
        (b * Real.pi / (2 * P))) ^ 2 ≤
      t a ^ 2 * ((1 + η) * ∑ k, (∑ j, c j * V j k a b) ^ 2 + (1 + 1 / η) * (D * C)) := by
    intro a b
    have hsplit : ∀ k, (combinedWeightedVelocity F c k).eval (a * Real.pi / (2 * N))
        (b * Real.pi / (2 * P)) = t a * (∑ j, c j * V j k a b +
          ∑ j, c j * (W j k a b - V j k a b)) := fun k ↦ by
      rw [eval_combinedWeightedVelocity, ← sum_add_distrib, mul_sum]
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
            sum_le_sum fun k _ ↦ sq_add_le hη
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
  calc ∑ a : Fin (N + 1), ∑ b : Fin (P + 1), quarterTrapezoidWeight N a * quarterSinWeight P b *
        ∑ k, ((combinedWeightedVelocity F c k).eval (a * Real.pi / (2 * N))
          (b * Real.pi / (2 * P))) ^ 2 ≤
      ∑ a, ∑ b, ω a * ω' b * ((1 + η) * Q a b + (1 + 1 / η) * (D * C)) := by
        refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
        calc quarterTrapezoidWeight N a * quarterSinWeight P b *
              ∑ k, ((combinedWeightedVelocity F c k).eval (a * Real.pi / (2 * N))
                (b * Real.pi / (2 * P))) ^ 2 ≤
            quarterTrapezoidWeight N a * quarterSinWeight P b *
              (t a ^ 2 * ((1 + η) * Q a b + (1 + 1 / η) * (D * C))) :=
              mul_le_mul_of_nonneg_left (hnode a b) (mul_nonneg (hw0 a) (hw'0 b))
          _ = (quarterTrapezoidWeight N a * t a ^ 2) * quarterSinWeight P b *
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

end NavierStokes.Nonuniqueness.FiniteRank
