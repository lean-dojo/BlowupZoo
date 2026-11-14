/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.TimeRates.Core.Propagator

public import BoussinesqBlowup.Original.Layer.TimeRates.NodesB.ModelVelocity.LeadingTerm

/-!
# Node rows of the model velocity

Collects the node rows of the leading part and of the remainder of the model velocity into the node
rows of the model velocity of a layer (`nodeRows_uM_recipe`). The sizes `parANodeSize k` are
geometric in `k`, and the constants of the recipe rows collect into `c ^ k Lg ^ (c ^ k)`. The split
of `uMpres` and the node rows of its parts are in
`BoussinesqBlowup.Layer.TimeRates.NodesB.ModelVelocity.LeadingTerm`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

/-- `parANodeSize k` is at most a geometric expression in `k`. -/
private theorem nodeRows_uM_recipe_aux_size (c : ℝ) {N Λ : ℝ} (hN : 0 ≤ N) (hΛ : 0 ≤ Λ)
    {ag aφ ρr : ℝ → ℝ}
    (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t) (hρr : ∀ t, 0 ≤ ρr t) (K : ℕ) (t : ℝ) :
    ∀ k ≤ K, parANodeSize c N Λ ag aφ ρr k t ≤
      3 * c ^ 6 * ag t * ρr t *
        (6 * c ^ 6 * ρr t * (2 * 4 ^ K * Λ) * (2 * 4 ^ K * Λ + 9 * c ^ 6 * N * aφ t)) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [parANodeSize]
  | succ k ih =>
    intro hk
    have ih' := ih (Nat.le_of_succ_le hk)
    have h4 : (4 : ℝ) ^ k ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hk)
    have hΛk : 2 * 4 ^ k * Λ ≤ 2 * 4 ^ K * Λ := by gcongr
    have := hag t; have := haφ t; have := hρr t
    change 6 * c ^ 6 * ρr t * parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) *
        (2 * 4 ^ k * Λ + 9 * c ^ 6 * N * aφ t) ≤ _
    rw [pow_succ]
    calc 6 * c ^ 6 * ρr t * parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) * (2 * 4 ^ k * Λ +
        9 * c ^ 6 * N * aφ t)
        ≤ 6 * c ^ 6 * ρr t * (3 * c ^ 6 * ag t * ρr t *
          (6 * c ^ 6 * ρr t * (2 * 4 ^ K * Λ) * (2 * 4 ^ K * Λ + 9 * c ^ 6 * N * aφ t)) ^ k) *
            (2 * 4 ^ K * Λ) * (2 * 4 ^ K * Λ + 9 * c ^ 6 * N * aφ t) := by gcongr
      _ = _ := by ring

/-- `Σ_{k < K} F ^ k ≤ K (1 + F) ^ K` for `F ≥ 0`. -/
private theorem nodeRows_uM_recipe_aux_geom {F : ℝ} (hF : 0 ≤ F) (K : ℕ) :
    ∑ k ∈ Finset.range K, F ^ k ≤
    K * (1 + F) ^ K := by
  have h : ∀ k ∈ Finset.range K, F ^ k ≤ (1 + F) ^ K := by
    intro k hk
    exact (pow_le_pow_left₀ hF (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hk).le)
  calc ∑ k ∈ Finset.range K, F ^ k ≤ ∑ k ∈ Finset.range K, (1 + F) ^ K := Finset.sum_le_sum h
    _ = K * (1 + F) ^ K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Node rows give smoothness of every slice on a fixed ball around the node. -/
theorem nodeRows_uM_recipe_aux_slice {J : Set ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows J g jm mt A) :
    ∃ ρ > 0, ∀ t ∈ J, ContDiffOn ℝ ∞ (g t) (Metric.ball 0 ρ) := by
  obtain ⟨ρ, hρ, hs⟩ := hg.1
  refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
  have he : g t = (fun z : ℝ × R2 ↦ g z.1 z.2) ∘ (fun x ↦ (t, x)) := rfl
  rw [he]
  exact hs.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx ↦ ⟨ht, hx⟩

/-- Arithmetic for the remainder rows: the bound of the `uMpresSub` rows is at most
`Bc ^ (7M + 12) a ΛP (N l)⁻²`. -/
private theorem nodeRows_uM_recipe_aux_sub {c Bc a ΛP N l ξ S0 S1 ρ ΛK F : ℝ} {M : ℕ}
    (hc1 : 1 ≤ c) (hB1 : 1 ≤ Bc)
    (h864 : 864 * c ^ 18 ≤ Bc) (h4M : 4 * 4 ^ M ≤ Bc) (hM1 : (M : ℝ) + 1 ≤ Bc) (ha : 0 ≤ a)
    (hΛP : 0 ≤ ΛP) (hN : 0 < N)
    (hl : 1 ≤ l) (hΛN : ΛP ≤ N) (hξ : 0 < ξ) (hξinv : ξ⁻¹ ≤ 2) (hξsq : 1 / 4 ≤ ξ ^ 2)
    (hρ : ρ = (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹) (hΛK : ΛK = 2 * 4 ^ M * (Bc * ΛP))
    (hF : F = 6 * c ^ 6 * ρ * ΛK * (ΛK + 9 * c ^ 6 * N * (l * ξ)))
    (hS0 : S0 ≤ 3 * c ^ 6 * a * ρ * (((M : ℝ) + 1) * (1 + F) ^ (M + 1)))
    (hS1 : S1 ≤ 3 * c ^ 6 * a * ρ * (F * ((M : ℝ) * (1 + F) ^ M))) :
    2 * (S0 * ΛK + 3 * c ^ 6 * N * (l * ξ * S1)) ≤ Bc ^ (7 * M + 12) * a * ΛP * (N * l)⁻¹ ^ 2 := by
  have hB0 : 0 ≤ Bc := by linarith
  have hB4 : 4 ≤ Bc := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hc1 : (1 : ℝ) ≤ c ^ 18)
        (by norm_num : (0 : ℝ) ≤ 864)]
  have hl0 : 0 < l := by linarith
  have hNl0 : 0 < N * l := mul_pos hN hl0
  have hNNl : N ≤ N * l := le_mul_of_one_le_right hN.le hl
  have hΛPNl : ΛP ≤ N * l := hΛN.trans hNNl
  have hu0 : 0 ≤ ΛP * (N * l)⁻¹ := by positivity
  have hu1 : ΛP * (N * l)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hNl0, one_mul]; exact hΛPNl
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hΛK0 : 0 ≤ ΛK := by rw [hΛK]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hc6 : c ^ 6 ≤ c ^ 18 := pow_le_pow_right₀ hc1 (by norm_num)
  have hc12 : c ^ 12 ≤ c ^ 18 := pow_le_pow_right₀ hc1 (by norm_num)
  have h24 : 24 * c ^ 6 ≤ Bc := by
    linarith [mul_le_mul_of_nonneg_left hc6 (by norm_num : (0 : ℝ) ≤ 24)]
  have h108 : 108 * c ^ 12 ≤ Bc := by
    linarith [mul_le_mul_of_nonneg_left hc12 (by norm_num : (0 : ℝ) ≤ 108)]
  have h12 : 12 * c ^ 6 ≤ Bc := by
    linarith [mul_le_mul_of_nonneg_left hc6 (by norm_num : (0 : ℝ) ≤ 12)]
  have h18 : 18 * c ^ 12 ≤ Bc := by
    linarith [mul_le_mul_of_nonneg_left hc12 (by norm_num : (0 : ℝ) ≤ 18)]
  have hρle : ρ ≤ 4 * (N * l)⁻¹ ^ 2 := by
    rw [hρ]
    have h1 : (N * l) ^ 2 / 4 ≤ N ^ 2 * l ^ 2 * ξ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hξsq (sq_nonneg (N * l)); rw [mul_pow] at this ⊢; linarith
    calc (N ^ 2 * l ^ 2 * ξ ^ 2)⁻¹ ≤ ((N * l) ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 4 * (N * l)⁻¹ ^ 2 := by rw [inv_div, inv_pow, div_eq_mul_inv]
  have hρN : ρ * (N * l * ξ) ≤ 2 * (N * l)⁻¹ := by
    have hx : N * l * ξ ≠ 0 := by positivity
    have heq : ρ * (N * l * ξ) = (N * l)⁻¹ * ξ⁻¹ := by grind
    rw [heq]
    calc (N * l)⁻¹ * ξ⁻¹ ≤ (N * l)⁻¹ * 2 := mul_le_mul_of_nonneg_left hξinv (by positivity)
      _ = 2 * (N * l)⁻¹ := by ring
  have hΛKle : ΛK ≤ Bc ^ 2 * ΛP := by
    rw [hΛK]
    have : 2 * 4 ^ M ≤ Bc := by linarith [h4M, show (0 : ℝ) ≤ 4 ^ M by positivity]
    calc 2 * 4 ^ M * (Bc * ΛP) = (2 * 4 ^ M) * Bc * ΛP := by ring
      _ ≤ Bc * Bc * ΛP := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hB0) hΛP
      _ = Bc ^ 2 * ΛP := by ring
  have hFu : F ≤ Bc ^ 6 * (ΛP * (N * l)⁻¹) := by
    have hT1 : 6 * c ^ 6 * ρ * ΛK * ΛK ≤ 24 * c ^ 6 * Bc ^ 4 * (ΛP * (N * l)⁻¹) := by
      have h1 : ρ * ΛK * ΛK ≤ 4 * (N * l)⁻¹ ^ 2 * (Bc ^ 2 * ΛP) * (Bc ^ 2 * ΛP) :=
        mul_le_mul (mul_le_mul hρle hΛKle hΛK0 (by positivity)) hΛKle hΛK0 (by positivity)
      have h2 : 4 * (N * l)⁻¹ ^ 2 * (Bc ^ 2 * ΛP) * (Bc ^ 2 * ΛP) =
          4 * Bc ^ 4 * ((ΛP * (N * l)⁻¹) * (ΛP * (N * l)⁻¹)) := by ring
      have h3 : (ΛP * (N * l)⁻¹) * (ΛP * (N * l)⁻¹) ≤ ΛP * (N * l)⁻¹ := by
        calc (ΛP * (N * l)⁻¹) * (ΛP * (N * l)⁻¹) ≤
              (ΛP * (N * l)⁻¹) * 1 := mul_le_mul_of_nonneg_left hu1 hu0
          _ = _ := mul_one _
      calc 6 * c ^ 6 * ρ * ΛK * ΛK = 6 * c ^ 6 * (ρ * ΛK * ΛK) := by ring
        _ ≤ 6 * c ^ 6 * (4 * Bc ^ 4 * ((ΛP * (N * l)⁻¹) * (ΛP * (N * l)⁻¹))) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 6 * c ^ 6 * (4 * Bc ^ 4 * (ΛP * (N * l)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
        _ = 24 * c ^ 6 * Bc ^ 4 * (ΛP * (N * l)⁻¹) := by ring
    have hT2 : 6 * c ^ 6 * ρ * ΛK * (9 * c ^ 6 * N * (l * ξ)) ≤
        108 * c ^ 12 * Bc ^ 2 * (ΛP * (N * l)⁻¹) := by
      calc 6 * c ^ 6 * ρ * ΛK * (9 * c ^ 6 * N * (l * ξ)) =
            54 * c ^ 12 * ΛK * (ρ * (N * l * ξ)) := by ring
        _ ≤ 54 * c ^ 12 * (Bc ^ 2 * ΛP) * (2 * (N * l)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΛKle (by positivity)) hρN
              (by rw [hρ]; positivity) (by positivity)
        _ = 108 * c ^ 12 * Bc ^ 2 * (ΛP * (N * l)⁻¹) := by ring
    have hB5 : 24 * c ^ 6 * Bc ^ 4 + 108 * c ^ 12 * Bc ^ 2 ≤ Bc ^ 6 := by
      have h1 : 24 * c ^ 6 * Bc ^ 4 ≤ Bc * Bc ^ 4 := mul_le_mul_of_nonneg_right h24 (by positivity)
      have h2 : 108 * c ^ 12 * Bc ^ 2 ≤ Bc * Bc ^ 2 :=
        mul_le_mul_of_nonneg_right h108 (by positivity)
      have h3 : Bc * Bc ^ 2 ≤ Bc * Bc ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by norm_num)) hB0
      have h4 : 2 * (Bc * Bc ^ 4) ≤ Bc ^ 6 := by
        have : (2 : ℝ) * Bc ^ 5 ≤ Bc * Bc ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith only [hB4]) (by positivity)
        calc 2 * (Bc * Bc ^ 4) = 2 * Bc ^ 5 := by ring
          _ ≤ Bc * Bc ^ 5 := this
          _ = Bc ^ 6 := by ring
      linarith
    calc F = 6 * c ^ 6 * ρ * ΛK * ΛK + 6 * c ^ 6 * ρ * ΛK *
          (9 * c ^ 6 * N * (l * ξ)) := by rw [hF]; ring
      _ ≤ 24 * c ^ 6 * Bc ^ 4 * (ΛP * (N * l)⁻¹) + 108 * c ^ 12 * Bc ^ 2 * (ΛP * (N * l)⁻¹) :=
        add_le_add hT1 hT2
      _ = (24 * c ^ 6 * Bc ^ 4 + 108 * c ^ 12 * Bc ^ 2) * (ΛP * (N * l)⁻¹) := by ring
      _ ≤ Bc ^ 6 * (ΛP * (N * l)⁻¹) := mul_le_mul_of_nonneg_right hB5 hu0
  have hB6 : 0 ≤ Bc ^ 6 := by positivity
  have hF6 : F ≤ Bc ^ 6 := hFu.trans (mul_le_of_le_one_right hB6 hu1)
  have h1F : 1 + F ≤ Bc ^ 7 := by
    have h1 : (1 : ℝ) ≤ Bc ^ 6 := one_le_pow₀ hB1
    have h2 : 2 * Bc ^ 6 ≤ Bc ^ 7 := by
      calc 2 * Bc ^ 6 ≤ Bc * Bc ^ 6 := mul_le_mul_of_nonneg_right (by linarith only [hB4]) hB6
        _ = Bc ^ 7 := by ring
    linarith
  have h1F0 : 0 ≤ 1 + F := by linarith
  have hM0 : (M : ℝ) ≤ Bc := by linarith
  have hpow1 : ((M : ℝ) + 1) * (1 + F) ^ (M + 1) ≤ Bc ^ (7 * M + 8) := by
    calc ((M : ℝ) + 1) * (1 + F) ^ (M + 1) ≤ Bc * (Bc ^ 7) ^ (M + 1) :=
          mul_le_mul hM1 (pow_le_pow_left₀ h1F0 h1F _) (by positivity) hB0
      _ = Bc ^ (7 * M + 8) := by ring
  have hpow2 : F * ((M : ℝ) * (1 + F) ^ M) ≤ (Bc ^ 6 * (ΛP * (N * l)⁻¹)) * (Bc * (Bc ^ 7) ^ M) :=
    mul_le_mul hFu (mul_le_mul hM0 (pow_le_pow_left₀ h1F0 h1F _) (by positivity) hB0)
      (by positivity) (by positivity)
  have hpow2' : (Bc ^ 6 * (ΛP * (N * l)⁻¹)) * (Bc * (Bc ^ 7) ^ M) =
      Bc ^ (7 * M + 7) * (ΛP * (N * l)⁻¹) := by
    ring
  have hterm1 : S0 * ΛK ≤ 12 * c ^ 6 * Bc ^ (7 * M + 10) * a * ΛP * (N * l)⁻¹ ^ 2 := by
    calc S0 * ΛK ≤ (3 * c ^ 6 * a * ρ * (((M : ℝ) + 1) * (1 + F) ^ (M + 1))) * (Bc ^ 2 * ΛP) :=
          mul_le_mul hS0 hΛKle hΛK0 (by positivity)
      _ ≤ (3 * c ^ 6 * a * (4 * (N * l)⁻¹ ^ 2) * Bc ^ (7 * M + 8)) * (Bc ^ 2 * ΛP) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hρle (by positivity))
            hpow1 (by positivity)
            (by positivity)) (by positivity)
      _ = 12 * c ^ 6 * Bc ^ (7 * M + 10) * a * ΛP * (N * l)⁻¹ ^ 2 := by ring
  have hterm2 : 3 * c ^ 6 * N * (l * ξ * S1) ≤ 18 * c ^ 12 * Bc ^ (7 * M + 7) * a * ΛP *
      (N * l)⁻¹ ^ 2 := by
    have h1 : 3 * c ^ 6 * N * (l * ξ * S1) ≤
        3 * c ^ 6 * N * (l * ξ * (3 * c ^ 6 * a * ρ * (F * ((M : ℝ) * (1 + F) ^ M)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1 (by positivity)) (by positivity)
    refine h1.trans ?_
    have h2 : 3 * c ^ 6 * N * (l * ξ * (3 * c ^ 6 * a * ρ * (F * ((M : ℝ) * (1 + F) ^ M)))) =
        9 * c ^ 12 * a * (ρ * (N * l * ξ)) * (F * ((M : ℝ) * (1 + F) ^ M)) := by ring
    rw [h2]
    calc 9 * c ^ 12 * a * (ρ * (N * l * ξ)) * (F * ((M : ℝ) * (1 + F) ^ M))
        ≤ 9 * c ^ 12 * a * (2 * (N * l)⁻¹) * ((Bc ^ 6 * (ΛP * (N * l)⁻¹)) * (Bc * (Bc ^ 7) ^ M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρN (by positivity)) hpow2 (by positivity)
            (by positivity)
      _ = 9 * c ^ 12 * a * (2 * (N * l)⁻¹) * (Bc ^ (7 * M + 7) * (ΛP * (N * l)⁻¹)) := by rw [hpow2']
      _ = 18 * c ^ 12 * Bc ^ (7 * M + 7) * a * ΛP * (N * l)⁻¹ ^ 2 := by ring
  have hA : 12 * c ^ 6 * Bc ^ (7 * M + 10) ≤ Bc ^ (7 * M + 11) := by
    calc 12 * c ^ 6 * Bc ^ (7 * M + 10) ≤
          Bc * Bc ^ (7 * M + 10) := mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = Bc ^ (7 * M + 11) := by ring
  have hBB : 18 * c ^ 12 * Bc ^ (7 * M + 7) ≤ Bc ^ (7 * M + 11) := by
    calc 18 * c ^ 12 * Bc ^ (7 * M + 7) ≤
          Bc * Bc ^ (7 * M + 7) := mul_le_mul_of_nonneg_right h18 (by positivity)
      _ = Bc ^ (7 * M + 8) := by ring
      _ ≤ Bc ^ (7 * M + 11) := pow_le_pow_right₀ hB1 (by omega)
  have hX0 : 0 ≤ a * ΛP * (N * l)⁻¹ ^ 2 := by positivity
  have h4 : 4 * Bc ^ (7 * M + 11) ≤ Bc ^ (7 * M + 12) := by
    calc 4 * Bc ^ (7 * M + 11) ≤
          Bc * Bc ^ (7 * M + 11) := mul_le_mul_of_nonneg_right hB4 (by positivity)
      _ = Bc ^ (7 * M + 12) := by ring
  calc 2 * (S0 * ΛK + 3 * c ^ 6 * N * (l * ξ * S1))
      ≤ 2 * (12 * c ^ 6 * Bc ^ (7 * M + 10) * a * ΛP * (N * l)⁻¹ ^ 2 +
        18 * c ^ 12 * Bc ^ (7 * M + 7) * a * ΛP * (N * l)⁻¹ ^ 2) := by
        linarith
    _ = 2 * ((12 * c ^ 6 * Bc ^ (7 * M + 10) + 18 * c ^ 12 * Bc ^ (7 * M + 7)) *
        (a * ΛP * (N * l)⁻¹ ^ 2)) := by ring
    _ ≤ 2 * ((Bc ^ (7 * M + 11) + Bc ^ (7 * M + 11)) * (a * ΛP * (N * l)⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add hA hBB) hX0) (by norm_num)
    _ = (4 * Bc ^ (7 * M + 11)) * (a * ΛP * (N * l)⁻¹ ^ 2) := by ring
    _ ≤ Bc ^ (7 * M + 12) * (a * ΛP * (N * l)⁻¹ ^ 2) := mul_le_mul_of_nonneg_right h4 hX0
    _ = _ := by ring

/-- Collecting the constants of the recipe rows into `c ^ k Lg ^ (c ^ k)`. -/
theorem nodeRows_uM_recipe_aux_Bpow {c Lg Cg : ℝ} {E eS kC k : ℕ} (hc2 : 2 ≤ c) (hLg1 : 1 ≤ Lg)
    (hkC1 : 1 ≤ kC)
    (hCgk : |Cg| ≤ kC) (hk : k = 3 * (28 + 2 * E) * eS * kC) :
    ∀ e ≤ eS, (864 * c ^ 18 * 4 ^ E * (Lg ^ Cg) ^ 3) ^ e ≤ c ^ k * Lg ^ (c ^ k) := by
  intro e he
  have hc1 : 1 ≤ c := by linarith
  have hLg0 : 0 ≤ Lg := by linarith
  have hkk : (k : ℝ) ≤ c ^ k := by
    have hn : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
    have h1 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast hn
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hc2 k)
  have hB' : 864 * c ^ 18 * 4 ^ E * (Lg ^ Cg) ^ 3 ≤ c ^ (28 + 2 * E) * (Lg ^ Cg) ^ 3 := by
    have h2_10 : (2 : ℝ) ^ 10 ≤ c ^ 10 := pow_le_pow_left₀ (by norm_num) hc2 10
    have h864 : (864 : ℝ) ≤ c ^ 10 := le_trans (by norm_num) h2_10
    have hc4 : (4 : ℝ) ≤ c ^ 2 := by nlinarith
    have h4c : (4 : ℝ) ^ E ≤ c ^ (2 * E) := by
      calc (4 : ℝ) ^ E ≤ (c ^ 2) ^ E := pow_le_pow_left₀ (by norm_num) hc4 E
        _ = c ^ (2 * E) := (pow_mul c 2 E).symm
    have hx : 864 * c ^ 18 * 4 ^ E ≤ c ^ 10 * c ^ 18 * c ^ (2 * E) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h864 (by positivity)) h4c (by positivity)
        (by positivity)
    calc 864 * c ^ 18 * 4 ^ E * (Lg ^ Cg) ^ 3 ≤ (c ^ 10 * c ^ 18 * c ^ (2 * E)) * (Lg ^ Cg) ^ 3 :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = c ^ (28 + 2 * E) * (Lg ^ Cg) ^ 3 := by rw [← pow_add, ← pow_add]
  have h1 : (864 * c ^ 18 * 4 ^ E * (Lg ^ Cg) ^ 3) ^ e ≤
      c ^ ((28 + 2 * E) * e) * (Lg ^ Cg) ^ (3 * e) := by
    calc (864 * c ^ 18 * 4 ^ E * (Lg ^ Cg) ^ 3) ^ e ≤
          (c ^ (28 + 2 * E) * (Lg ^ Cg) ^ 3) ^ e := pow_le_pow_left₀ (by positivity) hB' e
      _ = c ^ ((28 + 2 * E) * e) * (Lg ^ Cg) ^ (3 * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have h2 : c ^ ((28 + 2 * E) * e) ≤ c ^ k := by
    refine pow_le_pow_right₀ hc1 ?_
    rw [hk]
    calc (28 + 2 * E) * e ≤ (28 + 2 * E) * eS := Nat.mul_le_mul_left _ he
      _ = 1 * ((28 + 2 * E) * eS) * 1 := by ring
      _ ≤ 3 * ((28 + 2 * E) * eS) * kC := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hkC1
      _ = 3 * (28 + 2 * E) * eS * kC := by ring
  have h3 : (Lg ^ Cg) ^ (3 * e) ≤ Lg ^ (c ^ k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLg0]
    refine Real.rpow_le_rpow_of_exponent_le hLg1 ?_
    have hnat : kC * (3 * eS) ≤ k := by nlinarith
    have hA : Cg * ((3 * e : ℕ) : ℝ) ≤ |Cg| * ((3 * e : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hB : |Cg| * ((3 * e : ℕ) : ℝ) ≤ (kC : ℝ) * ((3 * eS : ℕ) : ℝ) :=
      mul_le_mul hCgk (by exact_mod_cast (by omega : 3 * e ≤ 3 * eS)) (by positivity)
        (by positivity)
    have hC : (kC : ℝ) * ((3 * eS : ℕ) : ℝ) ≤ k := by exact_mod_cast hnat
    exact hA.trans (hB.trans (hC.trans hkk))
  calc (864 * c ^ 18 * 4 ^ E * (Lg ^ Cg) ^ 3) ^ e ≤
        c ^ ((28 + 2 * E) * e) * (Lg ^ Cg) ^ (3 * e) := h1
    _ ≤ c ^ k * Lg ^ (c ^ k) := mul_le_mul h2 h3 (by positivity) (by positivity)

/-- Node rows of the model velocity of a layer. Above a threshold, after the ramp, for a
presentation whose coefficients on harmonic `l` have node rows `aP ΛP ^ m rowG c j RP ^ j`, the
leading coefficient `uMleadCoef` has node rows of size `c ^ k (log N) ^ (c ^ k)/N`, its deviation
from the frozen value vanishes in orders `m ≤ 1`, `uMpresLead` and `uMpres` have node rows
`c ^ k (log N) ^ (c ^ k) aP/N`, and `uMpresSub` has an extra factor `ΛP/N`. -/
theorem nodeRows_uM_recipe (Pr : Profiles) (β Cg : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → ∀ (P : Analysis.Pres) (jm : ℕ), jm ≤ i + 1 →
      ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) →
      ∀ (l : ℕ) (aP : ℝ → ℝ), (∀ t, 0 ≤ aP t) → ∀ (ΛP RP : ℝ), lamPow p 1 ≤ ΛP → ΛP ≤ p.N →
      L + K.P ^ 2 ≤ RP →
      (∀ q : Fin 2, NodeTimeRows (Icc t₁ B.τ) (P.g l q) jm (mt + 1 + 2 * p.M)
        (fun j m t ↦ aP t * ΛP ^ m * (rowG c j * RP ^ j))) →
      ∀ (d : Fin 2) (s : Fin 2),
        NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ uMleadCoef p.N (fun y ↦ (l : ℝ) * R.X t y) d x) jm mt
          (fun j m _ ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹) *
            (c ^ k * Real.log p.N ^ (c ^ k)) ^ m *
            (rowG (c ^ k) j * (c ^ k * RP) ^ j)) ∧
        NodeTimeRows (Icc t₁ B.τ)
          (fun t x ↦ uMleadCoef p.N (fun y ↦ (l : ℝ) * R.X t y) d x -
            perp ((l : ℝ) • R.xi p.N t) d / ‖(l : ℝ) • R.xi p.N t‖ ^ 2)
          jm mt
          (fun j m _ ↦
            if 2 ≤
            m then (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹) * (c ^ k * Real.log p.N ^ (c ^ k)) ^ m *
            (rowG (c ^ k) j * (c ^ k * RP) ^ j) else 0) ∧
        NodeTimeRows (Icc t₁ B.τ) ((uMpresLead R.X p.N P d).g l s) jm mt
          (fun j m t ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aP t) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m *
            (rowG (c ^ k) j * (c ^ k * RP) ^ j)) ∧
        NodeTimeRows (Icc t₁ B.τ) ((uMpresSub p.M R.X p.N P d).g l s) jm mt
          (fun j m t ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * (ΛP * p.N⁻¹) * aP t) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m * (rowG (c ^ k) j * (c ^ k * RP) ^ j)) ∧
        NodeTimeRows (Icc t₁ B.τ) ((uMpres p.M R.X p.N P d).g l s) jm mt
          (fun j m t ↦ (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aP t) *
            (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m *
            (rowG (c ^ k) j * (c ^ k * RP) ^ j)) := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (2 * M₀ + 3 + M₀ * (2 * M₀ + 2)) + 1 + 2 * M₀ := ⟨_, rfl⟩
  obtain ⟨eS, heS⟩ : ∃ eS : ℕ, eS = 7 * M₀ + 14 := ⟨_, rfl⟩
  obtain ⟨kC, hkC⟩ : ∃ kC : ℕ, kC = Nat.ceil |Cg| + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 3 * (28 + 2 * E) * eS * kC := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁, N₁, hT₁⟩ := nodeRows_dX_recipe_split Pr β Cg
  obtain ⟨c₂, hc₂, N₂, hT₂⟩ := nodeRows_gradSqInv_recipe_split Pr β Cg
  have hkC1 : 1 ≤ kC := by rw [hkC]; omega
  have heS1 : 14 ≤ eS := by rw [heS]; omega
  have hk17 : 17 ≤ k := by
    rw [hk]
    calc 17 ≤ 3 * (28 + 2 * E) * 1 * 1 := by omega
      _ ≤ 3 * (28 + 2 * E) * eS * kC := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hkC1
  have hk1 : 1 ≤ k := by omega
  refine ⟨k, hk1, max (max c₁ c₂) 2, le_max_right _ _, max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA i L hBT t₁ bbar ht₁ ht₁τ hamp c hc P jm hjm mt hmt l aP haP
      ΛP RP hΛP hΛN hRP hP d s
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hc
  have hcc₁ : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcc₂ : c₂ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hc₁1 : 1 ≤ c₁ := by linarith
  have hc₂1 : 1 ≤ c₂ := by linarith
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hN₁ : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN₂ : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hKP : K.P ≤ p.gauge Cg := hG.P
  have hKP1 : 1 ≤ K.P := K.P_one
  have hNprev : 0 < Nprev := lt_of_lt_of_le one_pos hG.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev).le) ht₁
  have hera : ∀ {t}, t ∈ Icc t₁ B.τ → t ∈ Icc B.tIn B.τ := fun ht ↦ ⟨ht₁in.trans ht.1, ht.2⟩
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hΛP1 : 1 ≤ ΛP := by
    refine le_trans ?_ hΛP
    unfold lamPow
    exact Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ)])
        (by have := p.β_pos; positivity)
  have hΛP0 : 0 ≤ ΛP := by linarith
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hRP1 : 1 ≤ RP := hL1.trans ((le_add_of_nonneg_right (sq_nonneg K.P)).trans hRP)
  have hRP0 : 0 ≤ RP := by linarith
  have hMX := Xt_le_gauge p R K hS hG
  have hMX1 : (1 : ℝ) ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
  have hξ : ∀ t ∈ Icc t₁ B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ p.gauge Cg := by
    intro t ht
    obtain ⟨h1, h2⟩ := hS.stretch t (hera ht)
    refine ⟨h1, h2.trans ?_⟩
    have hγ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
    unfold LayerParams.gammaStar at hγ
    have hψ := hG.psi0_pos
    rw [div_le_iff₀ hψ] at hγ ⊢
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  have hξpos : ∀ t ∈ Icc t₁ B.τ, 0 < ‖R.xiN t‖ :=
    fun t ht ↦ lt_of_lt_of_le (by norm_num) (hhalf.trans (hξ t ht).1)
  have hξinv : ∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖⁻¹ ≤ 2 := by
    intro t ht
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hhalf.trans (hξ t ht).1)
    norm_num at this; exact this
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = 864 * c ^ 18 * 4 ^ E * p.gauge Cg ^ 3 := ⟨_, rfl⟩
  have hc18 : (1 : ℝ) ≤ c ^ 18 := one_le_pow₀ hc1
  have h4E : (1 : ℝ) ≤ 4 ^ E := one_le_pow₀ (by norm_num)
  have hg3 : (1 : ℝ) ≤ p.gauge Cg ^ 3 := one_le_pow₀ hg1
  have h864 : (1 : ℝ) ≤ 864 := by norm_num
  have hB864 : 864 ≤ Bc := by
    have h1 : (1 : ℝ) ≤ c ^ 18 * 4 ^ E * p.gauge Cg ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc18 h4E) hg3
    have h2 : Bc = 864 * (c ^ 18 * 4 ^ E * p.gauge Cg ^ 3) := by rw [hBc]; ring
    rw [h2]; linarith only [h1]
  have hB1 : 1 ≤ Bc := by linarith
  have hB0 : 0 ≤ Bc := by linarith
  have h4EB : (4 : ℝ) ^ E ≤ Bc := by
    have h2 : Bc = 4 ^ E * (864 * c ^ 18 * p.gauge Cg ^ 3) := by rw [hBc]; ring
    rw [h2]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h864 hc18) hg3)
  have hE1 : mt + 1 + 2 * p.M ≤ E := by rw [hE, ← hMp]; omega
  have hME : p.M + 1 ≤ E := by omega
  have h4ME : (4 : ℝ) * 4 ^ p.M ≤ Bc := by
    calc (4 : ℝ) * 4 ^ p.M = 4 ^ (p.M + 1) := by ring
      _ ≤ 4 ^ E := pow_le_pow_right₀ (by norm_num) hME
      _ ≤ Bc := h4EB
  have hM1B : ((p.M : ℝ) + 1) ≤ Bc := by
    have hn : p.M + 1 ≤ 2 ^ (p.M + 1) := (Nat.lt_two_pow_self (n := p.M + 1)).le
    have h1 : ((p.M : ℝ) + 1) ≤ 2 ^ (p.M + 1) := by exact_mod_cast hn
    have h2 : (2 : ℝ) ^ (p.M + 1) ≤ 4 ^ (p.M + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact h1.trans (h2.trans ((pow_le_pow_right₀ (by norm_num) hME).trans h4EB))
  have hCc1 : 1 ≤ c ^ k * Real.log p.N ^ (c ^ k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (Real.one_le_rpow hlog1 (by positivity))
  have hCc0 : 0 ≤ c ^ k * Real.log p.N ^ (c ^ k) := by linarith
  have hCgk : |Cg| ≤ kC := by rw [hkC]; push_cast; linarith [Nat.le_ceil |Cg|]
  have hBpow : ∀ e ≤ eS, Bc ^ e ≤ c ^ k * Real.log p.N ^ (c ^ k) := by
    intro e he
    rw [hBc]
    exact nodeRows_uM_recipe_aux_Bpow hc2 hlog1 hkC1 hCgk hk e he
  have hBCc : Bc ≤ c ^ k * Real.log p.N ^ (c ^ k) := by simpa using hBpow 1 (by omega)
  have hB2Cc : Bc ^ 2 ≤ c ^ k * Real.log p.N ^ (c ^ k) := hBpow 2 (by omega)
  have h4B : 4 * Bc ≤ Bc ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hB864]) hB0
  have h2B : 2 * Bc ≤ Bc ^ 2 := by linarith only [h4B, hB0]
  have hck : c ≤ c ^ k := le_self_pow₀ hc1 (by omega)
  have h18 : 18 * c ^ 12 ≤ c ^ k := by
    have h5 : (18 : ℝ) ≤ c ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc2 5)
    calc 18 * c ^ 12 ≤ c ^ 5 * c ^ 12 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = c ^ 17 := by ring
      _ ≤ c ^ k := pow_le_pow_right₀ hc1 hk17
  have hrate : ∀ j : ℕ, rowG c j * (18 * c ^ 12 * RP) ^ j ≤ rowG (c ^ k) j * (c ^ k * RP) ^ j := by
    intro j
    have h1 : rowG c j ≤ rowG (c ^ k) j := timeRows_solOp_aux_rowG_mono hc1 hck j
    have h2 : (18 * c ^ 12 * RP) ^ j ≤ (c ^ k * RP) ^ j :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h18 hRP0) j
    have : 0 ≤ rowG (c ^ k) j := by unfold rowG; positivity
    exact mul_le_mul h1 h2 (by positivity) this
  obtain ⟨RS, hRS⟩ : ∃ RS : ℝ, RS = 18 * c ^ 12 * RP := ⟨_, rfl⟩
  have h18c : (1 : ℝ) ≤ 18 * c ^ 12 :=
    le_trans (one_le_pow₀ hc1 : (1 : ℝ) ≤ c ^ 12)
        (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hRS0 : 0 ≤ RS := by rw [hRS]; positivity
  have hRPRS : RP ≤ RS := by rw [hRS]; exact le_mul_of_one_le_left hRP0 h18c
  have hLRS : L + K.P ^ 2 ≤ RS := hRP.trans hRPRS
  have hNinv0 : 0 ≤ p.N⁻¹ := by positivity
  have hfin : ∀ {a₁ a₂ G₁ G₂ : ℝ}, 0 ≤ a₂ → a₁ ≤ a₂ → 0 ≤ G₁ → G₁ ≤ G₂ → ∀ (j m : ℕ),
      a₁ * G₁ ^ m * (rowG c j * RS ^ j) ≤ a₂ * G₂ ^ m * (rowG (c ^ k) j * (c ^ k * RP) ^ j) := by
    intro a₁ a₂ G₁ G₂ ha2 ha hG1 hG j m
    have h1 : G₁ ^ m ≤ G₂ ^ m := pow_le_pow_left₀ hG1 hG m
    have h2 := hrate j
    rw [← hRS] at h2
    have hr1 : 0 ≤ rowG c j * RS ^ j := by unfold rowG; positivity
    have ha2G : 0 ≤ a₂ * G₂ ^ m := mul_nonneg ha2 (pow_nonneg (hG1.trans hG) m)
    exact mul_le_mul (mul_le_mul ha h1 (pow_nonneg hG1 m) ha2) h2 hr1 ha2G
  rcases Nat.eq_zero_or_pos l with hlz | hl1
  · subst hlz
    have hφ0 : ∀ t, (fun y ↦ ((0 : ℕ) : ℝ) * R.X t y) = fun _ ↦ (0 : ℝ) := fun t ↦ by funext y; simp
    have hpd0 : ∀ i' x, pd i' (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by intro i' x; unfold pd; simp
    have hgs0 : ∀ x, gradSq (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by
      intro x; unfold gradSq; rw [hpd0, hpd0]; ring
    have hcf0 : ∀ t x, uMleadCoef p.N (fun y ↦ ((0 : ℕ) : ℝ) * R.X t y) d x = 0 := by
      intro t x; rw [hφ0 t]; unfold uMleadCoef; rw [hgs0, hpd0, hpd0]; simp
    have hfr0 : ∀ t, perp (((0 : ℕ) : ℝ) • R.xi p.N t) d / ‖((0 : ℕ) : ℝ) • R.xi p.N t‖ ^ 2 =
        0 := by intro t; simp
    have hA0 : ∀ (g' : R2 → ℝ) (k' : ℕ) (x : R2), parA p.N (fun _ : R2 ↦ (0 : ℝ)) g' k' x = 0 := by
      intro g' k' x
      cases k' with
      | zero => simp only [parA]; rw [hgs0]; simp
      | succ k' => simp only [parA]; rw [hgs0]; simp
    have hAK0 : ∀ g' : R2 → ℝ, parAK p.N (fun _ : R2 ↦ (0 : ℝ)) g' p.M = fun _ ↦ 0 := by
      intro g'; funext x; unfold parAK; exact Finset.sum_eq_zero fun k' _ ↦ hA0 g' k' x
    have henv0 : ∀ (g' : R2 → ℝ) (i' : Fin 2) (x : R2),
        uMenvC p.M p.N (fun _ : R2 ↦ (0 : ℝ)) g' i' x = 0 ∧
        uMenvCSub p.M p.N (fun _ : R2 ↦ (0 : ℝ)) g' i' x = 0 := by
      intro g' i' x
      have hpdC : pdC i' (parAK p.N (fun _ : R2 ↦ (0 : ℝ)) g' p.M) x = 0 := by
        rw [hAK0]; unfold pdC; simp
      constructor
      · unfold uMenvC; rw [hpdC, hpd0]; simp
      · unfold uMenvCSub; rw [hpdC, hpd0]; simp
    have hpk0 : ∀ (g' : R2 → ℝ) (x : R2), uMpacket p.M p.N (fun _ : R2 ↦ (0 : ℝ)) g' d x = (0, 0) ∧
        uMpacketSub p.M p.N (fun _ : R2 ↦ (0 : ℝ)) g' d x = (0, 0) := by
      intro g' x
      constructor
      · unfold uMpacket; simp [(henv0 g' 0 x).1, (henv0 g' 1 x).1]
      · unfold uMpacketSub; simp [(henv0 g' 0 x).2, (henv0 g' 1 x).2]
    have hrq : ∀ q : Fin 2, requad q 0 0 s = 0 := by intro q; unfold requad; split_ifs <;> simp
    have hL0 : (uMpresLead R.X p.N P d).g 0 s = fun _ _ ↦ (0 : ℝ) := by
      rw [nodeRows_uMpresLead_aux_g]; funext t x; rw [hcf0, mul_zero]
    have hS0 : (uMpresSub p.M R.X p.N P d).g 0 s = fun _ _ ↦ (0 : ℝ) := by
      funext t x; simp only [uMpresSub]; rw [hφ0 t]
      exact Finset.sum_eq_zero fun q _ ↦ by rw [(hpk0 (P.g 0 q t) x).2]; exact hrq q
    have hU0 : (uMpres p.M R.X p.N P d).g 0 s = fun _ _ ↦ (0 : ℝ) := by
      funext t x; simp only [uMpres]; rw [hφ0 t]
      exact Finset.sum_eq_zero fun q _ ↦ by rw [(hpk0 (P.g 0 q t) x).1]; exact hrq q
    have hc0fun : (fun t x ↦ uMleadCoef p.N (fun y ↦ ((0 : ℕ) : ℝ) * R.X t y) d x) =
        fun _ _ ↦ (0 : ℝ) := by
      unfold uMleadCoef; cas
    have hfrfun : (fun t x ↦ uMleadCoef p.N (fun y ↦ ((0 : ℕ) : ℝ) * R.X t y) d x -
        perp (((0 : ℕ) : ℝ) • R.xi p.N t) d / ‖((0 : ℕ) : ℝ) • R.xi p.N t‖ ^ 2) =
          fun _ _ ↦ (0 : ℝ) := by
      funext t x; rw [hcf0, hfr0, sub_zero]
    have hr0 : ∀ j, 0 ≤ rowG (c ^ k) j * (c ^ k * RP) ^ j := fun j ↦ by unfold rowG; positivity
    rw [hc0fun, hfrfun, hL0, hS0, hU0]
    refine ⟨nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_, nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_,
      nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_, nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_,
      nodeRows_zero_le _ fun j _ m _ t _ ↦ ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg hCc0 hNinv0) (pow_nonneg hCc0 m)) (hr0 j)
    · split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg hCc0 hNinv0) (pow_nonneg hCc0 m)) (hr0 j)
      · exact le_rfl
    · have := haP t
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hCc0 hΛP0) m)) (hr0 j)
    · have := haP t
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hCc0 hΛP0) m)) (hr0 j)
    · have := haP t
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hCc0 hΛP0) m)) (hr0 j)
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast hl1
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hNl0 : 0 < p.N * l := by positivity
  have hNNl : p.N ≤ p.N * l := le_mul_of_one_le_right hNpos.le hl1'
  have hNlinv : (p.N * l)⁻¹ ≤ p.N⁻¹ := inv_anti₀ hNpos hNNl
  have hu0 : ΛP * (p.N * l)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hNl0, one_mul]; exact hΛN.trans hNNl
  obtain ⟨-, -, -, -, hdX⟩ :=
    hT₁ p hpβ hN₁ R K Nprev hG hS hA i L hBT t₁ bbar ht₁ ht₁τ hamp (p.gauge Cg ^ 2) hMX hMX1
  obtain ⟨-, hneX, hrl⟩ := hT₂ p hpβ hN₂ R K Nprev hG hS hA i L hBT t₁ bbar ht₁ ht₁τ hamp
      (p.gauge Cg ^ 2) hMX hMX1
  have hab : t₁ < B.τ := ht₁τ
  have hφfun : ∀ i' : Fin 2, (fun t x ↦ pd i' (fun y ↦ (l : ℝ) * R.X t y) x) = fun t x ↦
      (l : ℝ) * pd i' (R.X t) x := by
    intro i'; funext t x; exact pd_const_mul _ _ _ _
  have hBg3 : 864 * p.gauge Cg ^ 3 ≤ Bc := by
    have h1 : (864 : ℝ) ≤ 864 * (c ^ 18 * 4 ^ E) :=
      le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hc18 h4E)
    calc 864 * p.gauge Cg ^ 3 ≤ (864 * (c ^ 18 * 4 ^ E)) * p.gauge Cg ^
          3 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Bc := by rw [hBc]; ring
  have h864c18 : 864 * c ^ 18 ≤ Bc := by
    have h1 : 864 * c ^ 18 ≤ 864 * c ^ 18 * (4 ^ E * p.gauge Cg ^ 3) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h4E hg3)
    calc 864 * c ^ 18 ≤ 864 * c ^ 18 * (4 ^ E * p.gauge Cg ^ 3) := h1
      _ = Bc := by rw [hBc]; ring
  have hgr1 : 2 * p.gauge Cg ^ 2 * K.P ≤ Bc := by
    calc 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 2 * p.gauge Cg := mul_le_mul_of_nonneg_left hKP
          (by positivity)
      _ = 2 * p.gauge Cg ^ 3 := by ring
      _ ≤ Bc := by linarith only [hBg3, hg3]
  have hgr2 : ∀ mt' ≤ E, 432 * c₂ ^ 18 * 4 ^ mt' * (2 * p.gauge Cg ^ 2 * K.P) ≤ Bc := by
    intro mt' hmt'
    have h1 : c₂ ^ 18 ≤ c ^ 18 := pow_le_pow_left₀ hc₂0 hcc₂ 18
    have h2 : (4 : ℝ) ^ mt' ≤ 4 ^ E := pow_le_pow_right₀ (by norm_num) hmt'
    have h3 : 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 2 * p.gauge Cg :=
      mul_le_mul_of_nonneg_left hKP (by positivity)
    calc 432 * c₂ ^ 18 * 4 ^ mt' * (2 * p.gauge Cg ^ 2 * K.P)
        ≤ 432 * c ^ 18 * 4 ^ E * (2 * p.gauge Cg ^ 2 * p.gauge Cg) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
            (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
      _ = Bc := by rw [hBc]; ring
  obtain ⟨ΛS, hΛS⟩ : ∃ ΛS : ℝ, ΛS = Bc * ΛP := ⟨_, rfl⟩
  have hΛS1 : 1 ≤ ΛS := by rw [hΛS]; exact one_le_mul_of_one_le_of_one_le hB1 hΛP1
  have hΛS0 : 0 ≤ ΛS := by linarith
  have hBΛS : Bc ≤ ΛS := by rw [hΛS]; exact le_mul_of_one_le_right hB0 hΛP1
  have hΛPΛS : ΛP ≤ ΛS := by rw [hΛS]; exact le_mul_of_one_le_left hΛP0 hB1
  have hL2RS : 18 * c₂ ^ 12 * (L + K.P ^ 2) ≤ RS := by
    rw [hRS]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₂0 hcc₂ 12) (by norm_num)) hRP
        (by positivity) (by positivity)
  have hmxE : mt + 1 + 2 * p.M ≤ E := hE1
  have hmtE : mt ≤ E := by omega
  have hφG : ∀ (G : ℝ) (mt' : ℕ), 2 * p.gauge Cg ^ 2 * K.P ≤ G → ∀ i' : Fin 2,
      NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd i' (fun y ↦ (l : ℝ) * R.X t y) x) jm mt'
        (fun j m t ↦ ((l : ℝ) * ‖R.xiN t‖) * G ^ m * (rowG c j * RS ^ j)) := by
    intro G mt' hG i'
    have hG0 : 0 ≤ G := le_trans (by positivity) hG
    rw [hφfun i']
    refine nodeRows_mono (nodeRows_const_mul hab (hdX mt' i') (l : ℝ)) hjm le_rfl
        fun j _ m _ t ht ↦ ?_
    show |(l : ℝ)| * (‖R.xiN t‖ * (2 * p.gauge Cg ^ 2 * K.P) ^ m *
        (rowG c₁ j * (L + K.P ^ 2) ^ j)) ≤
      (l : ℝ) * ‖R.xiN t‖ * G ^ m * (rowG c j * RS ^ j)
    rw [abs_of_pos hl0]
    have hξ0 := (hξpos t ht).le
    have e1 : (2 * p.gauge Cg ^ 2 * K.P) ^ m ≤ G ^ m := pow_le_pow_left₀ (by positivity) hG m
    have e2 : rowG c₁ j * (L + K.P ^ 2) ^ j ≤ rowG c j * RS ^ j :=
      mul_le_mul (timeRows_solOp_aux_rowG_mono hc₁1 hcc₁ j)
        (pow_le_pow_left₀ (by positivity) hLRS j) (by positivity)
        (by unfold rowG; positivity)
    have hr0 : 0 ≤ rowG c₁ j * (L + K.P ^ 2) ^ j := by unfold rowG; positivity
    calc (l : ℝ) * (‖R.xiN t‖ * (2 * p.gauge Cg ^ 2 * K.P) ^ m * (rowG c₁ j * (L + K.P ^ 2) ^ j))
        ≤ (l : ℝ) * (‖R.xiN t‖ * G ^ m * (rowG c j * RS ^ j)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left e1 hξ0) e2 hr0 (by positivity)) hl0.le
      _ = (l : ℝ) * ‖R.xiN t‖ * G ^ m * (rowG c j * RS ^ j) := by ring
  have hrG : ∀ (G : ℝ) (mt' : ℕ), mt' ≤ E → Bc ≤ G →
      NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (p.N ^ 2 * gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) jm mt'
        (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ * G ^ m * (rowG c j * RS ^ j)) := by
    intro G mt' hmt' hG
    have hG0 : 0 ≤ G := hB0.trans hG
    refine nodeRows_mono (hrl l hl1 mt') hjm le_rfl fun j _ m _ t _ ↦ ?_
    show (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
        (432 * c₂ ^ 18 * 4 ^ mt' * (2 * p.gauge Cg ^ 2 * K.P)) ^ m *
        (rowG c₂ j * (18 * c₂ ^ 12 * (L + K.P ^ 2)) ^ j) ≤
          (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ * G ^ m * (rowG c j * RS ^ j)
    have e1 : (432 * c₂ ^ 18 * 4 ^ mt' * (2 * p.gauge Cg ^ 2 * K.P)) ^ m ≤ G ^ m :=
      pow_le_pow_left₀ (by positivity) ((hgr2 mt' hmt').trans hG) m
    have e2 : rowG c₂ j * (18 * c₂ ^ 12 * (L + K.P ^ 2)) ^ j ≤ rowG c j * RS ^ j :=
      mul_le_mul (timeRows_solOp_aux_rowG_mono hc₂1 hcc₂ j)
        (pow_le_pow_left₀ (by positivity) hL2RS j)
        (by positivity) (by unfold rowG; positivity)
    have : 0 ≤ rowG c₂ j * (18 * c₂ ^ 12 * (L + K.P ^ 2)) ^ j := by unfold rowG; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (by positivity)) e2 (by positivity)
        (by positivity)
  have hPq : ∀ q : Fin 2, NodeTimeRows (Icc t₁ B.τ) (P.g l q) jm (mt + 1 + 2 * p.M) (fun j m t ↦
      aP t * ΛS ^ m * (rowG c j * RS ^ j)) :=
    fun q ↦ nodeRows_shp_regrade hc2 haP (fun t _ ↦ le_rfl) hΛP0 hΛPΛS hRP0 hRPRS (hP q)
  obtain ⟨ρ0, hρ0, hs0⟩ := nodeRows_uM_recipe_aux_slice (hP 0)
  obtain ⟨ρ1, hρ1, hs1⟩ := nodeRows_uM_recipe_aux_slice (hP 1)
  have hγ : 0 < p.gammaStar := by
    unfold LayerParams.gammaStar; exact div_pos (by norm_num) hG.psi0_pos
  have hℓ : 0 < p.ell := p.ell_pos
  have hγℓ : 0 < 2 * (p.gammaStar * p.ell) := by positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min ρ0 ρ1) (2 * (p.gammaStar * p.ell)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min (lt_min hρ0 hρ1) hγℓ
  have hρ0' : Metric.ball (0 : R2) ρ ⊆ Metric.ball 0 ρ0 :=
    Metric.ball_subset_ball (by rw [hρdef]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hρ1' : Metric.ball (0 : R2) ρ ⊆ Metric.ball 0 ρ1 :=
    Metric.ball_subset_ball (by rw [hρdef]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hργ : Metric.ball (0 : R2) ρ ⊆ Metric.ball 0 (2 * (p.gammaStar * p.ell)) :=
    Metric.ball_subset_ball (by rw [hρdef]; exact min_le_right _ _)
  have hXs : ∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * R.X t y) (Metric.ball 0 ρ) :=
    fun t _ ↦
    (contDiff_const.mul (poly_eval_high_deriv_eq_zero (R.Xt t)).1).contDiffOn
  have hPs : ∀ q : Fin 2, ∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞ (P.g l q t) (Metric.ball 0 ρ) := by
    intro q t ht
    fin_cases q
    · exact (hs0 t ht).mono hρ0'
    · exact (hs1 t ht).mono hρ1'
  have hgradl : ∀ t x, gradSq (fun y ↦ (l : ℝ) * R.X t y) x = (l : ℝ) ^ 2 * gradSq (R.X t) x := by
    intro t x; unfold gradSq; rw [pd_const_mul, pd_const_mul]; ring
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ,
      p.N ^ 2 * gradSq (fun y ↦ (l : ℝ) * R.X t y) x ≠ 0 := by
    intro t ht x hx
    rw [hgradl]
    exact mul_ne_zero (pow_ne_zero _ hNpos.ne')
        (mul_ne_zero (pow_ne_zero _ hl0.ne') (hneX t ht x (hργ hx)))
  have haφ0 : ∀ t, 0 ≤ (l : ℝ) * ‖R.xiN t‖ := fun t ↦ by positivity
  have hρr0 : ∀ t, 0 ≤ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ := fun t ↦ by positivity
  obtain ⟨-, hlead, hsub, huM⟩ :=
    nodeRows_uMparts_of_rows hab hc2 p.M R.X hNpos.le P l hΛS1 hRS0 haP haφ0 hρr0 hρ hXs hPs hne
    hPq (hφG ΛS (mt + 1 + 2 * p.M) (hgr1.trans hBΛS)) (hrG ΛS (mt + 1 + 2 * p.M) hmxE hBΛS) d s
  have hcm := nodeRows_uMleadCoef hab hc2 (fun t ↦ fun y ↦ (l : ℝ) * R.X t y) hNpos.le d haφ0 hρr0
      hB0 le_rfl hB0 le_rfl
    hRS0 le_rfl hRS0 le_rfl (hφG Bc mt hgr1) (hrG Bc mt hmtE le_rfl)
  have hnode : ∀ t ∈ Icc t₁ B.τ, uMleadCoef p.N (fun y ↦ (l : ℝ) * R.X t y) d 0 =
      perp ((l : ℝ) • R.xi p.N t) d / ‖(l : ℝ) • R.xi p.N t‖ ^ 2 := by
    intro t ht
    obtain ⟨hpd, hGr, -, -⟩ := nodeFacts_X p R K hS t (hera ht)
    exact uMleadCoef_node p.N hpd hGr l d
  have heven : ∀ t ∈ Icc t₁ B.τ, ∀ y, uMleadCoef p.N (fun z ↦ (l : ℝ) * R.X t z) d (-y) =
      uMleadCoef p.N (fun z ↦ (l : ℝ) * R.X t z) d y := by
    intro t ht y
    obtain ⟨-, -, -, hodd⟩ := nodeFacts_X p R K hS t (hera ht)
    exact uMleadCoef_even p.N hodd (fun z ↦
        ((poly_eval_high_deriv_eq_zero (R.Xt t)).1.differentiable (by simp)).differentiableAt) l d y
  have hac0 : ∀ t, 0 ≤ p.N *
      (3 * c ^ 6 * ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)) :=
    fun t ↦ by positivity
  have hfrz := nodeRows_uMleadCoef_frozen hab hc2 R.X p.N (R.xi p.N) l d hac0
      (by positivity : (0 : ℝ) ≤ 2 * Bc) hRS0 hcm hnode heven
  have hcore : ∀ t ∈ Icc t₁ B.τ,
      p.N * (3 * c ^ 6 * ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)) ≤
        6 * c ^ 6 * p.N⁻¹ := by
    intro t ht
    have hξ0 := hξpos t ht
    have hx : p.N * l * ‖R.xiN t‖ ≠ 0 := by positivity
    have heq :
        p.N * (3 * c ^ 6 * ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)) =
        3 * c ^ 6 * ((p.N * l * ‖R.xiN t‖) * ((p.N * l * ‖R.xiN t‖) ^ 2)⁻¹) := by ring
    rw [heq, pow_two, mul_inv, ← mul_assoc (p.N * l * ‖R.xiN t‖),
        mul_inv_cancel₀ hx, one_mul, mul_inv]
    calc 3 * c ^ 6 * ((p.N * ↑l)⁻¹ * ‖R.xiN t‖⁻¹) ≤ 3 * c ^ 6 * (p.N⁻¹ * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hNlinv (hξinv t ht) (by positivity) (by positivity))
            (by positivity)
      _ = 6 * c ^ 6 * p.N⁻¹ := by ring
  have hc6_18 : c ^ 6 ≤ c ^ 18 := pow_le_pow_right₀ hc1 (by norm_num)
  have hc12_18 : c ^ 12 ≤ c ^ 18 := pow_le_pow_right₀ hc1 (by norm_num)
  have h6c : 6 * c ^ 6 ≤ Bc := by
    linarith only [h864c18, mul_le_mul_of_nonneg_left hc6_18 (by norm_num : (0 : ℝ) ≤ 6),
        pow_nonneg hc0 18]
  have h12c6 : 12 * c ^ 6 ≤ Bc := by
    linarith only [h864c18, mul_le_mul_of_nonneg_left hc6_18 (by norm_num : (0 : ℝ) ≤ 12),
        pow_nonneg hc0 18]
  have h18c12 : 18 * c ^ 12 ≤ Bc := by
    linarith only [h864c18, mul_le_mul_of_nonneg_left hc12_18 (by norm_num : (0 : ℝ) ≤ 18),
        pow_nonneg hc0 18]
  have hsubpref : ∀ t ∈ Icc t₁ B.τ,
      2 * ((∑ k' ∈ Finset.range (p.M + 1), parANodeSize c p.N ΛS aP (fun t ↦ (l : ℝ) * ‖R.xiN t‖)
          (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) k' t) * (2 * 4 ^ p.M * ΛS) +
        3 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖ * ∑ k' ∈ Finset.range p.M,
          parANodeSize c p.N ΛS aP (fun t ↦ (l : ℝ) * ‖R.xiN t‖)
          (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) (k' + 1) t)) ≤
      Bc ^ (7 * p.M + 12) * aP t * ΛP * (p.N * l)⁻¹ ^ 2 := by
    intro t ht
    obtain ⟨ρt, hρt⟩ : ∃ ρt : ℝ, ρt = (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ := ⟨_, rfl⟩
    obtain ⟨ΛK, hΛK⟩ : ∃ ΛK : ℝ, ΛK = 2 * 4 ^ p.M * ΛS := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F =
        6 * c ^ 6 * ρt * ΛK * (ΛK + 9 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖)) := ⟨_, rfl⟩
    obtain ⟨S0, hS0⟩ : ∃ S0 : ℝ, S0 = ∑ k' ∈ Finset.range (p.M + 1),
        parANodeSize c p.N ΛS aP (fun t ↦ (l : ℝ) * ‖R.xiN t‖)
        (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) k' t := ⟨_, rfl⟩
    obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = ∑ k' ∈ Finset.range p.M,
        parANodeSize c p.N ΛS aP (fun t ↦ (l : ℝ) * ‖R.xiN t‖)
        (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) (k' + 1) t := ⟨_, rfl⟩
    rw [← hS0, ← hS1, ← hΛK]
    have hap := haP t
    have hρ0 : 0 ≤ ρt := by rw [hρt]; positivity
    have hΛK0 : 0 ≤ ΛK := by rw [hΛK]; positivity
    have hF0 : 0 ≤ F := by rw [hF]; positivity
    have hsz : ∀ k' ≤ p.M, parANodeSize c p.N ΛS aP (fun t ↦ (l : ℝ) * ‖R.xiN t‖)
        (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) k' t ≤
          3 * c ^ 6 * aP t * ρt * F ^ k' := by
      intro k' hk'
      have h := nodeRows_uM_recipe_aux_size c hNpos.le hΛS0 haP haφ0 hρr0 p.M t k' hk'
      rw [hF, hΛK, hρt]; exact h
    have hS0le : S0 ≤ 3 * c ^ 6 * aP t * ρt * (((p.M : ℝ) + 1) * (1 + F) ^ (p.M + 1)) := by
      rw [hS0]
      calc _ ≤ ∑ k' ∈ Finset.range (p.M + 1), 3 * c ^ 6 * aP t * ρt * F ^ k' :=
            Finset.sum_le_sum fun k' hk' ↦ hsz k' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))
        _ = 3 * c ^ 6 * aP t * ρt * ∑ k' ∈ Finset.range (p.M + 1), F ^ k' := by rw [Finset.mul_sum]
        _ ≤ 3 * c ^ 6 * aP t * ρt * (((p.M + 1 : ℕ) : ℝ) * (1 + F) ^ (p.M + 1)) :=
            mul_le_mul_of_nonneg_left (nodeRows_uM_recipe_aux_geom hF0 (p.M + 1)) (by positivity)
        _ = _ := by push_cast; ring
    have hS1le : S1 ≤ 3 * c ^ 6 * aP t * ρt * (F * ((p.M : ℝ) * (1 + F) ^ p.M)) := by
      rw [hS1]
      calc _ ≤ ∑ k' ∈ Finset.range p.M, 3 * c ^ 6 * aP t * ρt * (F * F ^ k') :=
            Finset.sum_le_sum fun k' hk' ↦ by
              have h := hsz (k' + 1) (Finset.mem_range.mp hk'); rw [pow_succ' F k'] at h; exact h
        _ = 3 * c ^ 6 * aP t * ρt * (F * ∑ k' ∈ Finset.range p.M, F ^ k') := by
          rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (nodeRows_uM_recipe_aux_geom hF0 p.M) hF0) (by positivity)
    have hξsq : (1 / 4 : ℝ) ≤ ‖R.xiN t‖ ^ 2 := by
      have h12 := hhalf.trans (hξ t ht).1
      have := mul_le_mul h12 h12 (by norm_num) (by linarith only [h12])
      rw [pow_two]; linarith only [this]
    have hΛK' : ΛK = 2 * 4 ^ p.M * (Bc * ΛP) := by rw [hΛK, hΛS]
    exact nodeRows_uM_recipe_aux_sub hc1 hB1 h864c18 h4ME hM1B hap hΛP0 hNpos hl1' hΛN (hξpos t ht)
        (hξinv t ht) hξsq
      hρt hΛK' hF hS0le hS1le
  have heS12 : 7 * p.M + 12 ≤ eS := by rw [heS, ← hMp]; omega
  have heS13 : 7 * p.M + 13 ≤ eS := by rw [heS, ← hMp]; omega
  have hgrad4 : 4 * 4 ^ p.M * ΛS ≤ (c ^ k * Real.log p.N ^ (c ^ k)) * ΛP := by
    rw [hΛS]
    calc 4 * 4 ^ p.M * (Bc * ΛP) = (4 * 4 ^ p.M * Bc) * ΛP := by ring
      _ ≤ (Bc * Bc) * ΛP := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4ME hB0) hΛP0
      _ ≤ (c ^ k * Real.log p.N ^ (c ^ k)) * ΛP :=
        mul_le_mul_of_nonneg_right (by rw [← pow_two]; exact hB2Cc) hΛP0
  have hNl2 : (p.N * l)⁻¹ ^ 2 ≤ p.N⁻¹ * p.N⁻¹ := by
    rw [pow_two]; exact mul_le_mul hNlinv hNlinv (by positivity) hNinv0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine nodeRows_mono hcm le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    refine hfin (mul_nonneg hCc0 hNinv0) ((hcore t ht).trans ?_) (by positivity)
        (h2B.trans hB2Cc) j m
    exact mul_le_mul_of_nonneg_right (h6c.trans hBCc) hNinv0
  · refine nodeRows_mono hfrz le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    split_ifs with hm
    · refine hfin (mul_nonneg hCc0 hNinv0) ?_ (by positivity) (h2B.trans hB2Cc) j m
      calc 2 * (p.N * (3 * c ^ 6 *
          ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)))
          ≤ 2 * (6 * c ^ 6 * p.N⁻¹) := by linarith only [hcore t ht]
        _ = (12 * c ^ 6) * p.N⁻¹ := by ring
        _ ≤ (c ^ k * Real.log p.N ^ (c ^ k)) * p.N⁻¹ :=
          mul_le_mul_of_nonneg_right (h12c6.trans hBCc) hNinv0
    · exact le_rfl
  · refine nodeRows_mono hlead le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have hap := haP t
    refine hfin (mul_nonneg (mul_nonneg hCc0 hNinv0) hap) ?_ (by positivity) ?_ j m
    · calc 3 * c ^ 6 * (aP t *
          (p.N * (3 * c ^ 6 * ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))))
          ≤ 3 * c ^ 6 * (aP t * (6 * c ^ 6 * p.N⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcore t ht) hap) (by positivity)
        _ = (18 * c ^ 12) * p.N⁻¹ * aP t := by ring
        _ ≤ (c ^ k * Real.log p.N ^ (c ^ k)) * p.N⁻¹ * aP t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h18c12.trans hBCc) hNinv0) hap
    · rw [hΛS]
      calc 4 * (Bc * ΛP) = (4 * Bc) * ΛP := by ring
        _ ≤ (c ^ k * Real.log p.N ^ (c ^ k)) * ΛP :=
          mul_le_mul_of_nonneg_right (h4B.trans hB2Cc) hΛP0
  · refine nodeRows_mono hsub le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have hap := haP t
    refine hfin (mul_nonneg (mul_nonneg (mul_nonneg hCc0 hNinv0) (by positivity)) hap)
        ((hsubpref t ht).trans ?_)
      (by positivity) hgrad4 j m
    calc Bc ^ (7 * p.M + 12) * aP t * ΛP * (p.N * l)⁻¹ ^ 2
        ≤ (c ^ k * Real.log p.N ^ (c ^ k)) * aP t * ΛP * (p.N⁻¹ * p.N⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hBpow _ heS12) hap) hΛP0) hNl2
            (by positivity) (mul_nonneg (mul_nonneg hCc0 hap) hΛP0)
      _ = _ := by ring
  · refine nodeRows_mono huM le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have hap := haP t
    refine hfin (mul_nonneg (mul_nonneg hCc0 hNinv0) hap) ?_ (by positivity) hgrad4 j m
    have h1 :
        3 * c ^ 6 *
        (aP t *
          (p.N * (3 * c ^ 6 * ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)))) ≤
        Bc * p.N⁻¹ * aP t := by
      calc 3 * c ^ 6 * (aP t * (p.N *
          (3 * c ^ 6 * ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))))
          ≤ 3 * c ^ 6 * (aP t * (6 * c ^ 6 * p.N⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcore t ht) hap) (by positivity)
        _ = (18 * c ^ 12) * p.N⁻¹ * aP t := by ring
        _ ≤ Bc * p.N⁻¹ * aP t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h18c12 hNinv0) hap
    have h2 : Bc ^ (7 * p.M + 12) * aP t * ΛP * (p.N * l)⁻¹ ^ 2 ≤
        Bc ^ (7 * p.M + 12) * p.N⁻¹ * aP t := by
      have : ΛP * (p.N * l)⁻¹ ^ 2 ≤ p.N⁻¹ := by
        calc ΛP * (p.N * l)⁻¹ ^ 2 = (ΛP * (p.N * l)⁻¹) * (p.N * l)⁻¹ := by ring
          _ ≤ 1 * p.N⁻¹ := mul_le_mul hu0 hNlinv (by positivity) zero_le_one
          _ = p.N⁻¹ := one_mul _
      calc Bc ^ (7 * p.M + 12) * aP t * ΛP * (p.N * l)⁻¹ ^ 2 =
            Bc ^ (7 * p.M + 12) * aP t * (ΛP * (p.N * l)⁻¹ ^ 2) := by ring
        _ ≤ Bc ^ (7 * p.M + 12) * aP t * p.N⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h3 : Bc + Bc ^ (7 * p.M + 12) ≤ c ^ k * Real.log p.N ^ (c ^ k) := by
      have : Bc ≤ Bc ^ (7 * p.M + 12) := le_self_pow₀ hB1 (by omega)
      calc Bc + Bc ^ (7 * p.M + 12) ≤ 2 * Bc ^ (7 * p.M + 12) := by linarith only [this]
        _ ≤ Bc * Bc ^ (7 * p.M + 12) :=
          mul_le_mul_of_nonneg_right (by linarith only [hB864]) (by positivity)
        _ = Bc ^ (7 * p.M + 13) := by ring
        _ ≤ _ := hBpow _ heS13
    calc 3 * c ^ 6 *
          (aP t *
            (p.N *
              (3 * c ^ 6 * ((l : ℝ) * ‖R.xiN t‖ * (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)))) +
          2 * ((∑ k' ∈ Finset.range (p.M + 1),
            parANodeSize c p.N ΛS aP (fun t ↦ (l : ℝ) * ‖R.xiN t‖)
            (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) k' t) * (2 * 4 ^ p.M * ΛS) +
          3 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖ * ∑ k' ∈ Finset.range p.M,
            parANodeSize c p.N ΛS aP (fun t ↦ (l : ℝ) * ‖R.xiN t‖)
            (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) (k' + 1) t))
        ≤ Bc * p.N⁻¹ * aP t + Bc ^ (7 * p.M + 12) * p.N⁻¹ * aP t :=
          add_le_add h1 ((hsubpref t ht).trans h2)
      _ = (Bc + Bc ^ (7 * p.M + 12)) * p.N⁻¹ * aP t := by ring
      _ ≤ (c ^ k * Real.log p.N ^ (c ^ k)) * p.N⁻¹ * aP t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hNinv0) hap

end Layer
end BoussinesqBlowup
