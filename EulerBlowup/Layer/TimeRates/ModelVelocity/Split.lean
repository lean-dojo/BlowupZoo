/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

public import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

/-!
# The split of the model velocity at the node

Node convolution with a factor vanishing at the node gains a factor
(`nodeRows_vM_recipe_ring_aux_conv_gain`), which gives node time rows of the amplitude terms `a_k`
and of the truncated amplitude minus its leading term. The model velocity presentation splits mode
by mode into its leading part and the remainder (`nodeRows_vM_recipe_ring_aux_split`), and the
parts of the remainder, the frozen part and its difference with the leading part have node time
rows (`nodeRows_vM_recipe_ring_aux_parts`, `nodeRows_vM_recipe_ring_aux_frozen`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- The node value `F t 0` of a field with node time rows has node rows only of order 0. -/
private theorem nodeRows_vM_recipe_ring_aux_node0 {a b : ℝ} {F : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hF : Layer.NodeTimeRows (Icc a b) F jm mt A) (mt' : ℕ) :
    Layer.NodeTimeRows (Icc a b) (fun t _ ↦ F t 0) jm mt' (fun j m t ↦
      if m = 0 then A j 0 t else 0) := by
  obtain ⟨⟨ρ, hρ, hsm⟩, hrows⟩ := hF
  refine ⟨⟨ρ, hρ, ?_⟩, fun w hw j' hj' t ht ↦ ?_⟩
  · have hmaps : MapsTo (fun z : ℝ × R2 ↦ (z.1, (0 : R2))) (Icc a b ×ˢ Metric.ball (0 : R2) ρ)
        (Icc a b ×ˢ Metric.ball (0 : R2) ρ) := fun z hz ↦ ⟨hz.1, Metric.mem_ball_self hρ⟩
    exact hsm.comp (contDiffOn_fst.prodMk contDiffOn_const) hmaps
  · dsimp only
    by_cases hw0 : w = []
    · subst hw0
      rw [List.length_nil, ite_eq_left rfl]
      have h := hrows [] (by simp) j' hj' t ht
      simpa [iteratedPartialDeriv_word] using h
    · have hlen : w.length ≠ 0 := fun h ↦ hw0 (List.eq_nil_of_length_eq_zero h)
      rw [ite_eq_right hlen]
      have hEq : Set.EqOn (fun s ↦ iteratedPartialDeriv w (fun _ : R2 ↦ F s 0) 0)
          (fun _ ↦ (0 : ℝ)) (Icc a b) :=
        fun s _ ↦ by simp only [BoussinesqBlowup.Analysis.iterPartial_const (F s 0) w hw0]
      rw [iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_fun_const_zero]
      simp

/-- Node convolution of a factor vanishing at the node with another factor gains the factor `m Λ₁`.
-/
private theorem nodeRows_vM_recipe_ring_aux_conv_gain {c : ℝ} (hc : 2 ≤ c) {Λ R : ℝ} :
    ∀ (m : ℕ) {Λ₁ Λ₂ R₁ R₂ : ℝ}, 0 ≤ Λ₁ → Λ₁ ≤ Λ → 0 ≤ Λ₂ → Λ₂ ≤ Λ → 0 ≤ R₁ → R₁ ≤ R →
    0 ≤ R₂ → R₂ ≤ R →
      ∀ (a b : ℝ → ℝ), (∀ t, 0 ≤ a t) → (∀ t, 0 ≤ b t) → ∀ (j : ℕ) (t : ℝ),
      Layer.nodeConv m (fun j k t ↦ if 1 ≤ k then a t * Λ₁ ^ k * (Layer.rowG c j * R₁ ^ j) else 0)
          (fun j k t ↦ b t * Λ₂ ^ k * (Layer.rowG c j * R₂ ^ j)) j t ≤
        (m : ℝ) * (3 * c ^ 6 * 2 ^ m * (a t * b t) * Λ₁ * Λ ^ (m - 1) *
          (Layer.rowG c j * R ^ j)) := by
  intro m
  induction m with
  | zero =>
    intro Λ₁ Λ₂ R₁ R₂ _ _ _ _ _ _ _ _ a b _ _ j t
    change ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (if 1 ≤ 0 then a t * Λ₁ ^ 0 * (Layer.rowG c i * R₁ ^ i) else 0) *
        (b t * Λ₂ ^ 0 * (Layer.rowG c (j - i) * R₂ ^ (j - i))) ≤ _
    simp
  | succ m ih =>
    intro Λ₁ Λ₂ R₁ R₂ hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' a b ha hb j t
    have hΛ : 0 ≤ Λ := hΛ1.trans hΛ1'
    have hR : 0 ≤ R := hR1.trans hR1'
    change Layer.nodeConv m (fun j k t ↦
        if 1 ≤ k then a t * Λ₁ ^ k * (Layer.rowG c j * R₁ ^ j) else 0)
        (fun j k t ↦ b t * Λ₂ ^ (k + 1) * (Layer.rowG c j * R₂ ^ j)) j t +
      Layer.nodeConv m (fun j k t ↦ b t * Λ₂ ^ k * (Layer.rowG c j * R₂ ^ j))
        (fun j k t ↦
          if 1 ≤ k + 1 then a t * Λ₁ ^ (k + 1) * (Layer.rowG c j * R₁ ^ j) else 0) j t ≤ _
    have e1 : (fun j k t ↦ b t * Λ₂ ^ (k + 1) * (Layer.rowG c j * R₂ ^ j)) =
        fun j k t ↦ (b t * Λ₂) * Λ₂ ^ k * (Layer.rowG c j * R₂ ^ j) := by grind
    have e2 :
        (fun j k t ↦ if 1 ≤ k + 1 then a t * Λ₁ ^ (k + 1) * (Layer.rowG c j * R₁ ^ j) else 0) =
        fun j k t ↦ (a t * Λ₁) * Λ₁ ^ k * (Layer.rowG c j * R₁ ^ j) := by grind
    rw [e1, e2]
    have h1 := ih hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' a (fun t ↦ b t * Λ₂) ha (fun t ↦
        mul_nonneg (hb t) hΛ2) j t
    have h2 := Layer.nodeConv_shp hc m hΛ2 hΛ2' hΛ1 hΛ1' hR2 hR2' hR1 hR1' b (fun t ↦ a t * Λ₁) hb
      (fun t ↦ mul_nonneg (ha t) hΛ1) j t
    have hab := mul_nonneg (ha t) (hb t)
    have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
    have hK : 0 ≤ 3 * c ^ 6 * 2 ^ m * (a t * b t) * Λ₁ * Λ ^ m * (Layer.rowG c j * R ^ j) := by
      positivity
    have hih : (m : ℝ) * (3 * c ^ 6 * 2 ^ m * (a t * (b t * Λ₂)) * Λ₁ * Λ ^ (m - 1) *
        (Layer.rowG c j * R ^ j)) ≤
        (m : ℝ) * (3 * c ^ 6 * 2 ^ m * (a t * b t) * Λ₁ * Λ ^ m * (Layer.rowG c j * R ^ j)) := by
      rcases m with _ | m'
      · simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpow : Λ₂ * Λ ^ (m' + 1 - 1) ≤ Λ ^ (m' + 1) := by
          rw [Nat.add_sub_cancel, pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left hΛ2' (pow_nonneg hΛ m')
        calc 3 * c ^ 6 * 2 ^ (m' + 1) * (a t * (b t * Λ₂)) * Λ₁ * Λ ^ (m' + 1 - 1) *
              (Layer.rowG c j * R ^ j)
            = (3 * c ^ 6 * 2 ^ (m' + 1) * (a t * b t) * Λ₁ * (Layer.rowG c j * R ^ j)) *
              (Λ₂ * Λ ^ (m' + 1 - 1)) := by ring
          _ ≤ (3 * c ^ 6 * 2 ^ (m' + 1) * (a t * b t) * Λ₁ * (Layer.rowG c j * R ^ j)) *
              Λ ^ (m' + 1) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
    have h2' : 3 * c ^ 6 * 2 ^ m * (b t * (a t * Λ₁)) * Λ ^ m * (Layer.rowG c j * R ^ j) =
        3 * c ^ 6 * 2 ^ m * (a t * b t) * Λ₁ * Λ ^ m * (Layer.rowG c j * R ^ j) := by ring
    rw [h2'] at h2
    refine (add_le_add h1 h2).trans ?_
    have hX : 0 ≤ 3 * c ^ 6 * (a t * b t) * Λ₁ * Λ ^ m * (Layer.rowG c j * R ^ j) := by positivity
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [Nat.add_sub_cancel]
    push_cast
    nlinarith [hih, hX, h2m, mul_nonneg hm0 hX,
        mul_nonneg (add_nonneg hm0 zero_le_one) (mul_nonneg (sub_nonneg.2 h2m) hX)]

/-- Node time rows of a product whose first factor vanishes at the node, with the gain of
`nodeRows_vM_recipe_ring_aux_conv_gain`. -/
private theorem nodeRows_vM_recipe_ring_aux_mul_gain {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    {f g : ℝ → R2 → ℝ}
    {jm mt : ℕ} {af ag : ℝ → ℝ} (haf : ∀ t, 0 ≤ af t) (hag : ∀ t, 0 ≤ ag t) {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ}
    (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hf : Layer.NodeTimeRows (Icc a b) f jm mt
      (fun j m t ↦ if 1 ≤ m then af t * Λ₁ ^ m * (Layer.rowG c j * R₁ ^ j) else 0))
    (hg : Layer.NodeTimeRows (Icc a b) g jm mt (fun j m t ↦
      ag t * Λ₂ ^ m * (Layer.rowG c j * R₂ ^ j))) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ f t x * g t x) jm mt
      (fun j m t ↦ (m : ℝ) * (3 * c ^ 6 * 2 ^ m * (af t * ag t) * Λ₁ * Λ ^ (m - 1) *
        (Layer.rowG c j * R ^ j))) :=
  Layer.nodeRows_mono (Layer.nodeRows_mul hab hf hg) le_rfl le_rfl fun j _ m _ t _ ↦
    nodeRows_vM_recipe_ring_aux_conv_gain hc m hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' af ag haf hag j t

/-- Node time rows of the real and imaginary parts of each amplitude term `a_k`. -/
private theorem nodeRows_vM_recipe_ring_aux_aRing_rows {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm : ℕ}
    {Λ R N : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) (hN : 0 ≤ N) (rg : RingGeom) {xc : ℝ → R2}
    {g φ : ℝ → R2 → ℝ} {ag aφ ρr arad aw ST : ℝ → ℝ} (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t)
    (hρr : ∀ t, 0 ≤ ρr t) (harad : ∀ t, 0 ≤ arad t) (haw : ∀ t, 0 ≤ aw t) (hST0 : ∀ t, 0 ≤ ST t)
    {ρ : ℝ} (hρ : 0 < ρ) (hφs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (φ t) (Metric.ball 0 ρ))
    (hgs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (g t) (Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, N ^ 2 * Layer.gradSq (φ t) x ≠ 0)
    (hrne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, rg.radN (xc t) x ≠ 0) (K mt : ℕ)
    (hST : ∀ t, ρr t * (6 * c ^ 6 * (8 ^ K * (4 * Λ)) * (8 ^ K * (4 * Λ) + 9 * c ^ 6 * N * aφ t) +
      9 * c ^ 12 * aw t * (8 ^ K * (4 * Λ) + 3 * c ^ 6 * N * aφ t)) ≤ ST t)
    (hg : Layer.NodeTimeRows (Icc a b) g jm (mt + 2 * K) (fun j m t ↦
      ag t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hφ0 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm (mt + 2 * K)
      (fun j m t ↦ aφ t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hφ1 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm (mt + 2 * K)
      (fun j m t ↦ aφ t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hr : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * Layer.gradSq (φ t) x)⁻¹) jm (mt + 2 * K)
      (fun j m t ↦ ρr t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hrad : Layer.NodeTimeRows (Icc a b) (fun t x ↦ rg.radN (xc t) x) jm (mt + 2 * K)
      (fun j m t ↦ arad t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hw : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (rg.radN (xc t) x)⁻¹) jm (mt + 2 * K)
      (fun j m t ↦ aw t * Λ ^ m * (Layer.rowG c j * R ^ j))) :
    ∀ k ≤ K,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).re) jm
        (mt + 2 * (K - k))
        (fun j m t ↦ (9 * c ^ 12 * arad t * ag t * ρr t * ST t ^ k) * (8 ^ k * (4 * Λ)) ^ m *
          (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).im) jm
        (mt + 2 * (K - k))
        (fun j m t ↦ (9 * c ^ 12 * arad t * ag t * ρr t * ST t ^ k) * (8 ^ k * (4 * Λ)) ^ m *
          (Layer.rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hO : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have hrec := fun t (ht : t ∈ Icc a b) x (hx : x ∈ Metric.ball (0 : R2) ρ) (k : ℕ) ↦
    nodeRows_vM_recipe_ring_aux_recursionR hO rg (xc t) N (hφs t ht) (hgs t ht) (hne t ht)
      (hrne t ht) hx k
  have hα0 : ∀ k t, 0 ≤ 9 * c ^ 12 * arad t * ag t * ρr t * ST t ^ k := fun k t ↦ by
    have := hag t; have := hρr t; have := harad t; have := hST0 t; positivity
  have h8K : ∀ k ≤ K, (8 : ℝ) ^ k * (4 * Λ) ≤ 8 ^ K * (4 * Λ) := fun k hk ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero, mul_one, one_mul]
    have hprod1 := Layer.nodeRows_parT_step_aux_mul hab hc harad hag hΛ0 le_rfl hΛ0
        le_rfl hR hrad hg
    have h2Λ : Λ ≤ 2 * Λ := by linarith
    have h2Λ0 : 0 ≤ 2 * Λ := by positivity
    have hprod2 := Layer.nodeRows_parT_step_aux_mul hab hc (fun t ↦ by
      have := harad t; have := hag t; positivity) hρr
      h2Λ0 le_rfl hΛ0 h2Λ hR hprod1 hr
    constructor
    · refine Layer.nodeRows_congr
          (Layer.nodeRows_mono hprod2 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) hρ
        fun t ht x hx ↦ ?_
      · ring
      · rw [(hrec t ht x hx 0).1]
    · have hz := Layer.nodeRows_sum_aux_zero (Icc a b) jm (mt + 2 * K)
      refine Layer.nodeRows_congr (Layer.nodeRows_mono hz le_rfl le_rfl fun j _ m _ t _ ↦ ?_) hρ
          fun t ht x hx ↦ ?_
      · have := hα0 0 t; rw [pow_zero, mul_one] at this; unfold Layer.rowG; positivity
      · rw [(hrec t ht x hx 0).2.1]
  | succ k ih =>
    intro hk
    obtain ⟨hAR, hAI⟩ := ih (Nat.le_of_succ_le hk)
    have hmt : mt + 2 * (K - k) = (mt + 2 * (K - (k + 1))) + 2 := by omega
    rw [hmt] at hAR hAI
    set n : ℕ := mt + 2 * (K - (k + 1))
    set Λ₁ : ℝ := 8 ^ k * (4 * Λ) with hΛ1def
    set α : ℝ → ℝ := fun t ↦ 9 * c ^ 12 * arad t * ag t * ρr t * ST t ^ k with hαdef
    have hα : ∀ t, 0 ≤ α t := fun t ↦ hα0 k t
    have h8k : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
    have hΛ1 : 1 ≤ Λ₁ := by rw [hΛ1def]; nlinarith
    have hΛ10 : 0 ≤ Λ₁ := zero_le_one.trans hΛ1
    have hΛΛ1 : Λ ≤ Λ₁ := by rw [hΛ1def]; nlinarith
    have hΛ1K : Λ₁ ≤ 8 ^ K * (4 * Λ) := h8K k (Nat.le_of_succ_le hk)
    have hφ0' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm (n + 1)
        (fun j m t ↦ aφ t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc haφ hΛ0 hΛΛ1 hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hφ0 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hφ1' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm (n + 1)
        (fun j m t ↦ aφ t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc haφ hΛ0 hΛΛ1 hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hφ1 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hr' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * Layer.gradSq (φ t) x)⁻¹) jm n
        (fun j m t ↦ ρr t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc hρr hΛ0 hΛΛ1 hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hr le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hw' : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (rg.radN (xc t) x)⁻¹) jm n
        (fun j m t ↦ aw t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_parT_step_aux_regrade hc haw hΛ0 hΛΛ1 hR (fun _ _ ↦ le_rfl)
        (Layer.nodeRows_mono hw le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    obtain ⟨hre, him⟩ := Layer.nodeRows_parT_step hab hc hΛ1 hR hN hα haφ hρr hAR hAI hφ0' hφ1' hr'
    have hAR1 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).re) jm n
        (fun j m t ↦ α t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hAR le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
    have hAI1 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).im) jm n
        (fun j m t ↦ α t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hAI le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
    have hpdR :=
      Layer.nodeRows_pd hab (Layer.nodeRows_mono (mt' := n + 1) hAR le_rfl (by omega)
          fun _ _ _ _ _ _ ↦ le_rfl) 1
    have hpdI :=
      Layer.nodeRows_pd hab (Layer.nodeRows_mono (mt' := n + 1) hAI le_rfl (by omega)
          fun _ _ _ _ _ _ ↦ le_rfl) 1
    have hpdR' : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).re) x) jm n
        (fun j m t ↦ (α t * Λ₁) * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hpdR le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [pow_succ]; ring)
    have hpdI' : Layer.NodeTimeRows (Icc a b) (fun t x ↦
        pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).im) x) jm n
        (fun j m t ↦ (α t * Λ₁) * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hpdI le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [pow_succ]; ring)
    have hφ1n : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm n
        (fun j m t ↦ aφ t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono hφ1' le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
    have hNφ : Layer.NodeTimeRows (Icc a b) (fun t x ↦ N * pd 1 (φ t) x) jm n
        (fun j m t ↦ (N * aφ t) * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono (Layer.nodeRows_const_mul hab hφ1n N) le_rfl le_rfl fun j _ m _ t _ ↦
        le_of_eq (by rw [abs_of_nonneg hN]; ring)
    have hNφ0 : ∀ t, 0 ≤ N * aφ t := fun t ↦ mul_nonneg hN (haφ t)
    have hm1 := Layer.nodeRows_parT_step_aux_mul hab hc hNφ0 hα hΛ10 le_rfl hΛ10 le_rfl hR hNφ hAI1
    have hm2 := Layer.nodeRows_parT_step_aux_mul hab hc hNφ0 hα hΛ10 le_rfl hΛ10 le_rfl hR hNφ hAR1
    have h2Λ1 : Λ₁ ≤ 2 * Λ₁ := by linarith
    have h2Λ10 : 0 ≤ 2 * Λ₁ := by positivity
    have hbrR : Layer.NodeTimeRows (Icc a b)
        (fun t x ↦ pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).re) x
          - N * pd 1 (φ t) x * (aRing rg (xc t) N (φ t) (g t) k x).im) jm n
        (fun j m t ↦ (α t * (Λ₁ + 3 * c ^ 6 * N * aφ t)) * (2 * Λ₁) ^ m *
          (Layer.rowG c j * R ^ j)) := by
      have hs := Layer.nodeRows_add hab hpdR' (Layer.nodeRows_sum_aux_neg hab hm1)
      refine Layer.nodeRows_mono (Layer.nodeRows_congr hs hρ fun t _ x _ ↦ by ring) le_rfl le_rfl
          fun j _ m _ t _ ↦ ?_
      have h1 : Λ₁ ^ m ≤ (2 * Λ₁) ^ m := pow_le_pow_left₀ hΛ10 h2Λ1 m
      have hαt := hα t; have haφt := haφ t
      have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
      nlinarith [mul_nonneg (mul_nonneg hαt hΛ10) (mul_nonneg (sub_nonneg.2 h1) hrow)]
    have hbrI : Layer.NodeTimeRows (Icc a b)
        (fun t x ↦ pd 1 (fun y ↦ (aRing rg (xc t) N (φ t) (g t) k y).im) x
          + N * pd 1 (φ t) x * (aRing rg (xc t) N (φ t) (g t) k x).re) jm n
        (fun j m t ↦ (α t * (Λ₁ + 3 * c ^ 6 * N * aφ t)) * (2 * Λ₁) ^ m *
          (Layer.rowG c j * R ^ j)) := by
      have hs := Layer.nodeRows_add hab hpdI' hm2
      refine Layer.nodeRows_mono (Layer.nodeRows_congr hs hρ fun t _ x _ ↦ by ring) le_rfl le_rfl
          fun j _ m _ t _ ↦ ?_
      have h1 : Λ₁ ^ m ≤ (2 * Λ₁) ^ m := pow_le_pow_left₀ hΛ10 h2Λ1 m
      have hαt := hα t; have haφt := haφ t
      have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
      nlinarith [mul_nonneg (mul_nonneg hαt hΛ10) (mul_nonneg (sub_nonneg.2 h1) hrow)]
    have hbr0 : ∀ t, 0 ≤ α t * (Λ₁ + 3 * c ^ 6 * N * aφ t) := fun t ↦ by
      have := hα t; have := haφ t; positivity
    have h4Λ10 : 0 ≤ 4 * Λ₁ := by positivity
    have hwR := Layer.nodeRows_parT_step_aux_mul hab hc haw hbr0 hΛ10 h2Λ1 h2Λ10 le_rfl hR hw' hbrR
    have hwI := Layer.nodeRows_parT_step_aux_mul hab hc haw hbr0 hΛ10 h2Λ1 h2Λ10 le_rfl hR hw' hbrI
    have e4 : (2 : ℝ) * (2 * Λ₁) = 4 * Λ₁ := by ring
    rw [e4] at hwR hwI
    have hwr0 : ∀ t, 0 ≤ 3 * c ^ 6 * (aw t * (α t * (Λ₁ + 3 * c ^ 6 * N * aφ t))) := fun t ↦ by
      have := haw t; have := hbr0 t; positivity
    have h4Λ1 : Λ₁ ≤ 4 * Λ₁ := by linarith
    have hER := Layer.nodeRows_parT_step_aux_mul hab hc hwr0 hρr h4Λ10 le_rfl hΛ10 h4Λ1 hR hwR hr'
    have hEI := Layer.nodeRows_parT_step_aux_mul hab hc hwr0 hρr h4Λ10 le_rfl hΛ10 h4Λ1 hR hwI hr'
    have e8 : (2 : ℝ) * (4 * Λ₁) = 8 * Λ₁ := by ring
    rw [e8] at hER hEI
    have hsumR := Layer.nodeRows_add hab hre (Layer.nodeRows_sum_aux_neg hab hER)
    have hsumI := Layer.nodeRows_add hab him (Layer.nodeRows_sum_aux_neg hab hEI)
    have hshape : ∀ j m t, 6 * c ^ 6 * ρr t * α t * Λ₁ *
        (Λ₁ + 9 * c ^ 6 * N * aφ t) * (4 * Λ₁) ^ m *
          (Layer.rowG c j * R ^ j) +
        3 * c ^ 6 * (3 * c ^ 6 * (aw t * (α t * (Λ₁ + 3 * c ^ 6 * N * aφ t))) * ρr t) *
          (8 * Λ₁) ^ m *
          (Layer.rowG c j * R ^ j) ≤
        (9 * c ^ 12 * arad t * ag t * ρr t * ST t ^ (k + 1)) * (8 ^ (k + 1) * (4 * Λ)) ^ m *
          (Layer.rowG c j * R ^ j) := by
      intro j m t
      have h48 : (4 * Λ₁) ^ m ≤ (8 * Λ₁) ^ m := pow_le_pow_left₀ h4Λ10 (by linarith) m
      have e88 : (8 : ℝ) ^ (k + 1) * (4 * Λ) = 8 * Λ₁ := by rw [hΛ1def, pow_succ]; ring
      rw [e88]
      have hSTt := hST t
      have hST1 : ρr t * (6 * c ^ 6 * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) +
          9 * c ^ 12 * aw t * (Λ₁ + 3 * c ^ 6 * N * aφ t)) ≤ ST t := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (hρr t)) hSTt
        have haφt := haφ t; have hawt := haw t
        have hA : 6 * c ^ 6 * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) ≤
            6 * c ^ 6 * (8 ^ K * (4 * Λ)) * (8 ^ K * (4 * Λ) + 9 * c ^ 6 * N * aφ t) := by
          have h' := mul_le_mul hΛ1K (add_le_add hΛ1K (le_refl (9 * c ^ 6 * N * aφ t)))
              (by positivity) (by positivity)
          have h6 : (0 : ℝ) ≤ 6 * c ^ 6 := by positivity
          calc 6 * c ^ 6 * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) =
                6 * c ^ 6 * (Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t)) := by ring
            _ ≤ 6 * c ^ 6 * (8 ^ K * (4 * Λ) * (8 ^ K * (4 * Λ) + 9 * c ^ 6 * N * aφ t)) :=
              mul_le_mul_of_nonneg_left h' h6
            _ = _ := by ring
        have hB : 9 * c ^ 12 * aw t * (Λ₁ + 3 * c ^ 6 * N * aφ t) ≤
            9 * c ^ 12 * aw t * (8 ^ K * (4 * Λ) + 3 * c ^ 6 * N * aφ t) :=
          mul_le_mul_of_nonneg_left (add_le_add hΛ1K le_rfl) (by positivity)
        linarith
      have epow : ST t ^ (k + 1) = ST t ^ k * ST t := pow_succ _ _
      rw [epow]
      have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
      have hαt := hα t; have hρrt := hρr t; have hawt := haw t; have haφt := haφ t
      have hlhs : 6 * c ^ 6 * ρr t * α t * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) * (4 * Λ₁) ^ m *
          (Layer.rowG c j * R ^ j) +
          3 * c ^ 6 * (3 * c ^ 6 * (aw t * (α t * (Λ₁ + 3 * c ^ 6 * N * aφ t))) * ρr t) *
            (8 * Λ₁) ^ m *
            (Layer.rowG c j * R ^ j) ≤
          α t * (ρr t * (6 * c ^ 6 * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) +
            9 * c ^ 12 * aw t * (Λ₁ + 3 * c ^ 6 * N * aφ t))) * (8 * Λ₁) ^ m *
              (Layer.rowG c j * R ^ j) := by
        have hX : 0 ≤ 6 * c ^ 6 * ρr t * α t * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) *
            (Layer.rowG c j * R ^ j) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h48 hX]
      refine hlhs.trans ?_
      have hfac : α t * (ρr t * (6 * c ^ 6 * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) +
            9 * c ^ 12 * aw t * (Λ₁ + 3 * c ^ 6 * N * aφ t))) ≤
              α t * ST t := mul_le_mul_of_nonneg_left hST1 hαt
      have :=
        mul_le_mul_of_nonneg_right hfac
            (mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 8 * Λ₁) m) hrow)
      calc α t * (ρr t * (6 * c ^ 6 * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t) +
              9 * c ^ 12 * aw t * (Λ₁ + 3 * c ^ 6 * N * aφ t))) * (8 * Λ₁) ^ m *
                (Layer.rowG c j * R ^ j)
          ≤ α t * ST t * ((8 * Λ₁) ^ m * (Layer.rowG c j * R ^ j)) := by rw [mul_assoc]; exact this
        _ = _ := by rw [hαdef]; ring
    constructor
    · refine Layer.nodeRows_congr
          (Layer.nodeRows_mono hsumR le_rfl le_rfl fun j _ m _ t _ ↦ hshape j m t) hρ
        fun t ht x hx ↦ ?_
      rw [(hrec t ht x hx k).2.2.1]; ring
    · refine Layer.nodeRows_congr
          (Layer.nodeRows_mono hsumI le_rfl le_rfl fun j _ m _ t _ ↦ hshape j m t) hρ
        fun t ht x hx ↦ ?_
      rw [(hrec t ht x hx k).2.2.2]; ring

/-- Node time rows of the truncated amplitude minus its leading term. -/
private theorem nodeRows_vM_recipe_ring_aux_ARing_rows {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm mt K : ℕ}
    {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) (rg : RingGeom) {xc : ℝ → R2} {N : ℝ} {φ g : ℝ → R2 → ℝ}
    {α : ℕ → ℝ → ℝ} (hα : ∀ k t, 0 ≤ α k t)
    (hk : ∀ k ≤ K,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).re) jm mt
        (fun j m t ↦ α k t * (8 ^ k * (4 * Λ)) ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ (aRing rg (xc t) N (φ t) (g t) k x).im) jm mt
        (fun j m t ↦ α k t * (8 ^ k * (4 * Λ)) ^ m * (Layer.rowG c j * R ^ j))) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ (ARing rg (xc t) N (φ t) (g t) K x).re) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), α k t) * (8 ^ K * (4 * Λ)) ^ m *
        (Layer.rowG c j * R ^ j)) ∧
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ (ARing rg (xc t) N (φ t) (g t) K x).im) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), α k t) * (8 ^ K * (4 * Λ)) ^ m *
        (Layer.rowG c j * R ^ j)) ∧
    Layer.NodeTimeRows (Icc a b) (fun t x ↦
      (ARing rg (xc t) N (φ t) (g t) K x - aRing rg (xc t) N (φ t) (g t) 0 x).re) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range K, α (k + 1) t) * (8 ^ K * (4 * Λ)) ^ m *
        (Layer.rowG c j * R ^ j)) ∧
    Layer.NodeTimeRows (Icc a b) (fun t x ↦
      (ARing rg (xc t) N (φ t) (g t) K x - aRing rg (xc t) N (φ t) (g t) 0 x).im) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range K, α (k + 1) t) * (8 ^ K * (4 * Λ)) ^ m *
        (Layer.rowG c j * R ^ j)) := by
  have hmem : ∀ k ∈ Finset.range (K + 1), k ≤ K :=
    fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmem' : ∀ k ∈ Finset.range K, k + 1 ≤ K := fun k hk ↦ Finset.mem_range.mp hk
  have hterm : ∀ k ≤ K, ∀ j m t,
      α k t * (8 ^ k * (4 * Λ)) ^ m * (Layer.rowG c j * R ^ j) ≤
        α k t * (8 ^ K * (4 * Λ)) ^ m * (Layer.rowG c j * R ^ j) := by
    intro k hk j m t
    have h4 : (8 ^ k * (4 * Λ)) ^ m ≤ (8 ^ K * (4 * Λ)) ^ m :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)) m
    have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (hα k t)) hrow
  have hdiff : ∀ t x, ARing rg (xc t) N (φ t) (g t) K x - aRing rg (xc t) N (φ t) (g t) 0 x =
      ∑ k ∈ Finset.range K, aRing rg (xc t) N (φ t) (g t) (k + 1) x := by
    intro t x; unfold ARing; rw [Finset.sum_range_succ']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := Layer.nodeRows_sum hab (Finset.range (K + 1)) (fun k hk' ↦ (hk k (hmem k hk')).1)
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range (K + 1), (aRing rg (xc t) N (φ t) (g t) k x).re) =
          (ARing rg (xc t) N (φ t) (g t) K x).re
      unfold ARing; rw [Complex.re_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k (hmem k hk') j m t
  · have hs := Layer.nodeRows_sum hab (Finset.range (K + 1)) (fun k hk' ↦ (hk k (hmem k hk')).2)
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range (K + 1), (aRing rg (xc t) N (φ t) (g t) k x).im) =
          (ARing rg (xc t) N (φ t) (g t) K x).im
      unfold ARing; rw [Complex.im_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k (hmem k hk') j m t
  · have hs := Layer.nodeRows_sum hab (Finset.range K) (fun k hk' ↦ (hk (k + 1) (hmem' k hk')).1)
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range K, (aRing rg (xc t) N (φ t) (g t) (k + 1) x).re) =
        (ARing rg (xc t) N (φ t) (g t) K x - aRing rg (xc t) N (φ t) (g t) 0 x).re
      rw [hdiff, Complex.re_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm (k + 1) (hmem' k hk') j m t
  · have hs := Layer.nodeRows_sum hab (Finset.range K) (fun k hk' ↦ (hk (k + 1) (hmem' k hk')).2)
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range K, (aRing rg (xc t) N (φ t) (g t) (k + 1) x).im) =
        (ARing rg (xc t) N (φ t) (g t) K x - aRing rg (xc t) N (φ t) (g t) 0 x).im
      rw [hdiff, Complex.im_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm (k + 1) (hmem' k hk') j m t

/-- Node time rows of a perpendicular gradient from those of the partial derivatives. -/
private theorem nodeRows_vM_recipe_ring_aux_perpGrad_rows {a b : ℝ} (hab : a < b)
    {f : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (h0 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (f t) x) jm mt A)
    (h1 : Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (f t) x) jm mt A) (d : Fin 2) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ perpGrad (f t) x d) jm mt A := by
  fin_cases d
  · exact Layer.nodeRows_sum_aux_congr (Layer.nodeRows_sum_aux_neg hab h1) fun t x ↦
      ((BoussinesqBlowup.perpGrad_apply (f t) x).1).symm
  · exact Layer.nodeRows_sum_aux_congr h0 fun t x ↦
        ((BoussinesqBlowup.perpGrad_apply (f t) x).2).symm

/-- The `sin` and `cos` velocity coefficients written through `1 / r`, the amplitude and the
perpendicular gradients. -/
theorem nodeRows_vM_recipe_ring_aux_vSC_apply (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X g : R2 → ℝ) (K : ℕ)
    (x : R2) (d : Fin 2) :
    vSRing rg xc N l X g K x d =
      (rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).re) * perpGrad X x d +
        (rg.radN xc x)⁻¹ * perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x d ∧
    vCRing rg xc N l X g K x d =
      (rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).im) * perpGrad X x d -
        (rg.radN xc x)⁻¹ * perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x d := by
  refine ⟨?_, ?_⟩
  · unfold vSRing vParSRing vPerpSRing
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · unfold vCRing vParCRing vPerpCRing
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring1

/-- The leading parallel part of the velocity, `r⁻¹ N l Re a₀ ∇^⊥X`, is `g` times the planar leading
coefficient `Layer.uMleadCoef`. -/
private theorem nodeRows_vM_recipe_ring_aux_lead_apply (rg : RingGeom) (xc : R2) {N : ℝ}
    (hN : N ≠ 0) (l : ℕ)
    {X g : R2 → ℝ} {x : R2} (hr : rg.radN xc x ≠ 0)
    (ha0 : (aRing rg xc N (Layer.phiL l X) g 0 x).re =
      rg.radN xc x * g x * (N ^ 2 * Layer.gradSq (Layer.phiL l X) x)⁻¹) (d : Fin 2) :
    (rg.radN xc x)⁻¹ * (N * l * (aRing rg xc N (Layer.phiL l X) g 0 x).re) * perpGrad X x d =
      g x * Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X y) d x := by
  rw [ha0]
  have hpG : perpGrad (fun y ↦ (l : ℝ) * X y) x d = (l : ℝ) * perpGrad X x d := by
    fin_cases d
    · change perpGrad (fun y ↦ (l : ℝ) * X y) x 0 = (l : ℝ) * perpGrad X x 0
      rw [(BoussinesqBlowup.perpGrad_apply _ x).1, (BoussinesqBlowup.perpGrad_apply _ x).1,
        pd_const_mul]; ring
    · change perpGrad (fun y ↦ (l : ℝ) * X y) x 1 = (l : ℝ) * perpGrad X x 1
      rw [(BoussinesqBlowup.perpGrad_apply _ x).2, (BoussinesqBlowup.perpGrad_apply _ x).2,
        pd_const_mul]
  have hlc : Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X y) d x =
      perpGrad (fun y ↦ (l : ℝ) * X y) x d / (N * Layer.gradSq (fun y ↦ (l : ℝ) * X y) x) := by
    unfold Layer.uMleadCoef
    fin_cases d
    · simp [(BoussinesqBlowup.perpGrad_apply _ x).1]
    · simp [(BoussinesqBlowup.perpGrad_apply _ x).2]
  rw [hlc, hpG]
  unfold Layer.phiL
  by_cases hG : Layer.gradSq (fun y ↦ (l : ℝ) * X y) x = 0
  · rw [hG]; simp
  · field_simp

/-- The model velocity presentation split into its leading part and the remainder, mode by mode. -/
theorem nodeRows_vM_recipe_ring_aux_split (rg : RingGeom) (xc : R2) (M : ℕ) (X : R2 → ℝ)
    {N : ℝ} (hN : N ≠ 0)
    (P : Analysis.Pres) (l : ℕ) (t : ℝ) {x : R2} (hr : rg.radN xc x ≠ 0)
    (ha0 : ∀ q : Fin 2, (aRing rg xc N (Layer.phiL l X) (P.g l q t) 0 x).re =
      rg.radN xc x * P.g l q t x * (N ^ 2 * Layer.gradSq (Layer.phiL l X) x)⁻¹ ∧
      (aRing rg xc N (Layer.phiL l X) (P.g l q t) 0 x).im = 0) (d s : Fin 2) :
    (∑ q : Fin 2, Layer.requad q (vSRing rg xc N l X (P.g l q t) M x d)
      (vCRing rg xc N l X (P.g l q t) M x d) s) =
      P.g l s t x * Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X y) d x +
      ∑ q : Fin 2, Layer.requad q
        ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) (P.g l q t) M x -
            aRing rg xc N (Layer.phiL l X) (P.g l q t) 0 x).re) * perpGrad X x d +
          (rg.radN xc x)⁻¹ * perpGrad (fun y ↦
            (ARing rg xc N (Layer.phiL l X) (P.g l q t) M y).im) x d)
        ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) (P.g l q t) M x -
            aRing rg xc N (Layer.phiL l X) (P.g l q t) 0 x).im) * perpGrad X x d -
          (rg.radN xc x)⁻¹ * perpGrad (fun y ↦
            (ARing rg xc N (Layer.phiL l X) (P.g l q t) M y).re) x d) s := by
  have hq : ∀ q : Fin 2,
      Layer.requad q (vSRing rg xc N l X (P.g l q t) M x d)
        (vCRing rg xc N l X (P.g l q t) M x d) s =
        Layer.requad q (P.g l q t x * Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X y) d x) 0 s +
        Layer.requad q
          ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) (P.g l q t) M x -
              aRing rg xc N (Layer.phiL l X) (P.g l q t) 0 x).re) * perpGrad X x d +
            (rg.radN xc x)⁻¹ * perpGrad (fun y ↦
              (ARing rg xc N (Layer.phiL l X) (P.g l q t) M y).im) x d)
          ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) (P.g l q t) M x -
              aRing rg xc N (Layer.phiL l X) (P.g l q t) 0 x).im) * perpGrad X x d -
            (rg.radN xc x)⁻¹ * perpGrad (fun y ↦
              (ARing rg xc N (Layer.phiL l X) (P.g l q t) M y).re) x d) s := by
    intro q
    obtain ⟨hS, hC⟩ := nodeRows_vM_recipe_ring_aux_vSC_apply rg xc N l X (P.g l q t) M x d
    have hlead := nodeRows_vM_recipe_ring_aux_lead_apply rg xc hN l hr (ha0 q).1 d
    have him0 := (ha0 q).2
    rw [hS, hC]
    unfold Layer.requad
    split_ifs <;>
        (simp only [Complex.sub_re, Complex.sub_im, him0]; first | linear_combination hlead | ring1)
  rw [Finset.sum_congr rfl fun q _ ↦ hq q, Finset.sum_add_distrib]
  congr 1
  simp only [Fin.sum_univ_two, Layer.requad]
  fin_cases s <;> simp

/-- Node time rows of the parts of the model velocity remainder. -/
theorem nodeRows_vM_recipe_ring_aux_parts {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    (rg : RingGeom) (M : ℕ)
    {xc : ℝ → R2} (X : ℝ → R2 → ℝ) {N : ℝ} (hN : 0 < N) (P : Analysis.Pres) (l : ℕ)
    {jm mt : ℕ} {Λ R : ℝ}
    (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) {aP aφ aX ρr arad aw ST : ℝ → ℝ} (haP : ∀ t, 0 ≤ aP t)
    (haφ : ∀ t, 0 ≤ aφ t)
    (haX : ∀ t, 0 ≤ aX t) (hρr : ∀ t, 0 ≤ ρr t) (harad : ∀ t, 0 ≤ arad t) (haw : ∀ t, 0 ≤ aw t)
    (hST0 : ∀ t, 0 ≤ ST t) {ρ : ℝ} (hρ : 0 < ρ)
    (hXs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (X t) (Metric.ball 0 ρ))
    (hPs : ∀ q : Fin 2, ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (P.g l q t) (Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ,
      N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x ≠ 0)
    (hrne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, rg.radN (xc t) x ≠ 0)
    (hST : ∀ t, ρr t * (6 * c ^ 6 * (8 ^ M * (4 * Λ)) * (8 ^ M * (4 * Λ) + 9 * c ^ 6 * N * aφ t) +
      9 * c ^ 12 * aw t * (8 ^ M * (4 * Λ) + 3 * c ^ 6 * N * aφ t)) ≤ ST t)
    (hP : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b) (P.g l q) jm (mt + 1 + 2 * M)
      (fun j m t ↦ aP t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hφ : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd i (fun y ↦ (l : ℝ) * X t y) x) jm
      (mt + 1 + 2 * M)
      (fun j m t ↦ aφ t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hXr : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd i (X t) x) jm (mt + 1 + 2 * M)
      (fun j m t ↦ aX t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hr : Layer.NodeTimeRows (Icc a b) (fun t x ↦
      (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x)⁻¹) jm
      (mt + 1 + 2 * M)
      (fun j m t ↦ ρr t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hrad : Layer.NodeTimeRows (Icc a b) (fun t x ↦ rg.radN (xc t) x) jm (mt + 1 + 2 * M)
      (fun j m t ↦ arad t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hw : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (rg.radN (xc t) x)⁻¹) jm (mt + 1 + 2 * M)
      (fun j m t ↦ aw t * Λ ^ m * (Layer.rowG c j * R ^ j))) (d s : Fin 2) :
    Layer.NodeTimeRows (Icc a b) ((Layer.uMpresLead X N P d).g l s) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aP t * (N * (3 * c ^ 6 * (aφ t * ρr t))))) * (2 * (2 * Λ)) ^ m *
        (Layer.rowG c j * R ^ j)) ∧
    Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ ∑ q : Fin 2, Layer.requad q
        ((rg.radN (xc t) x)⁻¹ * (N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
            aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).re) * perpGrad (X t) x d +
          (rg.radN (xc t) x)⁻¹ * perpGrad (fun y ↦
            (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).im) x d)
        ((rg.radN (xc t) x)⁻¹ * (N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
            aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).im) * perpGrad (X t) x d -
          (rg.radN (xc t) x)⁻¹ * perpGrad (fun y ↦
            (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).re) x d) s)
      jm mt
      (fun j m t ↦ (2 * (9 * c ^ 12 * (aw t *
          (N * l * (∑ k ∈ Finset.range M,
            9 * c ^ 12 * arad t * aP t * ρr t * ST t ^ (k + 1)) * aX t +
            (∑ k ∈ Finset.range (M + 1), 9 * c ^ 12 * arad t * aP t * ρr t * ST t ^ k) *
              (8 ^ M * (4 * Λ)))))) *
        (4 * (8 ^ M * (4 * Λ))) ^ m * (Layer.rowG c j * R ^ j)) ∧
    Layer.NodeTimeRows (Icc a b) ((vMpres rg xc M X N P d).g l s) jm mt
      (fun j m t ↦ ((3 * c ^ 6 * (aP t * (N * (3 * c ^ 6 * (aφ t * ρr t))))) +
        (2 * (9 * c ^ 12 * (aw t *
          (N * l * (∑ k ∈ Finset.range M,
            9 * c ^ 12 * arad t * aP t * ρr t * ST t ^ (k + 1)) * aX t +
            (∑ k ∈ Finset.range (M + 1), 9 * c ^ 12 * arad t * aP t * ρr t * ST t ^ k) *
              (8 ^ M * (4 * Λ))))))) *
        (4 * (8 ^ M * (4 * Λ))) ^ m * (Layer.rowG c j * R ^ j)) := by
  have hc1 : 1 ≤ c := by linarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hN0 : 0 ≤ N := hN.le
  have hl0 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hO : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  set ΛM : ℝ := 8 ^ M * (4 * Λ) with hΛM
  have h8M : (1 : ℝ) ≤ 8 ^ M := one_le_pow₀ (by norm_num)
  have hΛM1 : Λ ≤ ΛM := by rw [hΛM]; nlinarith
  have hΛM0 : 0 ≤ ΛM := hΛ0.trans hΛM1
  set α : ℕ → ℝ → ℝ := fun k t ↦ 9 * c ^ 12 * arad t * aP t * ρr t * ST t ^ k with hαdef
  have hα : ∀ k t, 0 ≤ α k t := fun k t ↦ by
    have := harad t; have := haP t; have := hρr t; have := hST0 t; simp only [hαdef]; positivity
  set αA : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (M + 1), α k t
  set αD : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range M, α (k + 1) t
  have hαA0 : ∀ t, 0 ≤ αA t := fun t ↦ Finset.sum_nonneg fun k _ ↦ hα k t
  have hαD0 : ∀ t, 0 ≤ αD t := fun t ↦ Finset.sum_nonneg fun k _ ↦ hα (k + 1) t
  have hφs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun y ↦ (l : ℝ) * X t y) (Metric.ball 0 ρ) :=
    fun t ht ↦ contDiffOn_const.mul (hXs t ht)
  have hφmt : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦
      pd i (fun y ↦ (l : ℝ) * X t y) x) jm mt
      (fun j m t ↦ aφ t * Λ ^ m * (Layer.rowG c j * R ^ j)) :=
    fun i ↦ Layer.nodeRows_mono (hφ i) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
  have hrmt : Layer.NodeTimeRows (Icc a b) (fun t x ↦
      (N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * X t y) x)⁻¹) jm mt
      (fun j m t ↦ ρr t * Λ ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_mono hr le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
  have hcm := Layer.nodeRows_uMleadCoef hab hc (fun t ↦ fun y ↦ (l : ℝ) * X t y) hN0 d haφ hρr hΛ0
      le_rfl hΛ0 le_rfl
    hR le_rfl hR le_rfl hφmt hrmt
  have hac0 : ∀ t, 0 ≤ N * (3 * c ^ 6 * (aφ t * ρr t)) := fun t ↦ by
    have := haφ t; have := hρr t; positivity
  have h2Λ0 : 0 ≤ 2 * Λ := by positivity
  have hΛ2Λ : Λ ≤ 2 * Λ := by linarith
  have hPmt : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b) (P.g l q) jm mt (fun j m t ↦
      aP t * Λ ^ m * (Layer.rowG c j * R ^ j)) :=
    fun q ↦ Layer.nodeRows_mono (hP q) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
  have hlead := Layer.nodeRows_uMpresLead hab hc X N P d l s haP hac0 hΛ0 hΛ2Λ h2Λ0
      le_rfl hR le_rfl hR
      le_rfl (hPmt s) hcm
  have hak : ∀ q : Fin 2, ∀ k ≤ M,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        (aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) k x).re) jm (mt + 1)
        (fun j m t ↦ α k t * (8 ^ k * (4 * Λ)) ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        (aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) k x).im) jm (mt + 1)
        (fun j m t ↦ α k t * (8 ^ k * (4 * Λ)) ^ m * (Layer.rowG c j * R ^ j)) := by
    intro q k hk
    have hmt' : mt + 1 + 2 * M = (mt + 1) + 2 * M := by ring
    have h := nodeRows_vM_recipe_ring_aux_aRing_rows hab hc hΛ hR hN0 rg (xc := xc)
      (φ := fun t ↦ fun y ↦ (l : ℝ) * X t y)
        (g := P.g l q) haP haφ hρr harad haw hST0 hρ hφs (hPs q) hne hrne M (mt + 1)
      hST (hmt' ▸ hP q) (hmt' ▸ hφ 0) (hmt' ▸ hφ 1) (hmt' ▸ hr) (hmt' ▸ hrad) (hmt' ▸ hw) k hk
    exact ⟨Layer.nodeRows_mono h.1 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl,
      Layer.nodeRows_mono h.2 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl⟩
  have hA : ∀ q : Fin 2, _ := fun q : Fin 2 ↦
    nodeRows_vM_recipe_ring_aux_ARing_rows hab hc (K := M)
      (mt := mt + 1) hΛ hR rg (xc := xc) (N := N)
      (φ := fun t ↦ fun y ↦ (l : ℝ) * X t y) (g := P.g l q) hα (hak q)
  have hrec0 : ∀ q : Fin 2, ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ,
      (aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).re =
        rg.radN (xc t) x * P.g l q t x * (N ^ 2 * Layer.gradSq (Layer.phiL l (X t)) x)⁻¹ ∧
      (aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).im = 0 := by
    intro q t ht x hx
    have h := nodeRows_vM_recipe_ring_aux_recursionR hO rg (xc t) N (hφs t ht) (hPs q t ht)
        (hne t ht) (hrne t ht) hx 0
    exact ⟨h.1, h.2.1⟩
  have hpdA : ∀ q : Fin 2, ∀ i : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        pd i (fun y ↦ (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).re) x)
        jm mt (fun j m t ↦ (αA t * ΛM) * ΛM ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        pd i (fun y ↦ (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).im) x)
        jm mt (fun j m t ↦ (αA t * ΛM) * ΛM ^ m * (Layer.rowG c j * R ^ j)) := by
    intro q i
    exact ⟨Layer.nodeRows_mono (Layer.nodeRows_pd hab (hA q).1 i) le_rfl le_rfl fun j _ m _ t _ ↦
        le_of_eq (by rw [pow_succ]; ring),
      Layer.nodeRows_mono (Layer.nodeRows_pd hab (hA q).2.1 i) le_rfl le_rfl fun j _ m _ t _ ↦
        le_of_eq (by rw [pow_succ]; ring)⟩
  have hpGA : ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        perpGrad (fun y ↦ (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).re) x d)
        jm mt (fun j m t ↦ (αA t * ΛM) * ΛM ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        perpGrad (fun y ↦ (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).im) x d)
        jm mt (fun j m t ↦ (αA t * ΛM) * ΛM ^ m * (Layer.rowG c j * R ^ j)) := fun q ↦
    ⟨nodeRows_vM_recipe_ring_aux_perpGrad_rows hab (hpdA q 0).1 (hpdA q 1).1 d,
      nodeRows_vM_recipe_ring_aux_perpGrad_rows hab (hpdA q 0).2 (hpdA q 1).2 d⟩
  have hpGX : Layer.NodeTimeRows (Icc a b) (fun t x ↦ perpGrad (X t) x d) jm mt
      (fun j m t ↦ aX t * ΛM ^ m * (Layer.rowG c j * R ^ j)) :=
    nodeRows_vM_recipe_ring_aux_perpGrad_rows hab
      (Layer.nodeRows_shp_regrade hc haX (fun _ _ ↦ le_rfl) hΛ0 hΛM1 hR le_rfl
        (Layer.nodeRows_mono (hXr 0) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl))
      (Layer.nodeRows_shp_regrade hc haX (fun _ _ ↦ le_rfl) hΛ0 hΛM1 hR le_rfl
        (Layer.nodeRows_mono (hXr 1) le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)) d
  have hwmt : Layer.NodeTimeRows (Icc a b) (fun t x ↦ (rg.radN (xc t) x)⁻¹) jm mt
      (fun j m t ↦ aw t * Λ ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_mono hw le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
  have hNlD : ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
          aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).re) jm mt
        (fun j m t ↦ (N * l * αD t) * ΛM ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦
        N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
          aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).im) jm mt
        (fun j m t ↦ (N * l * αD t) * ΛM ^ m * (Layer.rowG c j * R ^ j)) := by
    intro q
    have hNl : |N * (l : ℝ)| = N * l := abs_of_nonneg (mul_nonneg hN0 hl0)
    exact ⟨Layer.nodeRows_mono (Layer.nodeRows_const_mul hab
        (Layer.nodeRows_mono (hA q).2.2.1 le_rfl (by omega)
          fun _ _ _ _ _ _ ↦ le_rfl) (N * l)) le_rfl le_rfl fun j _ m _ t _ ↦
            le_of_eq (by rw [hNl]; ring),
      Layer.nodeRows_mono (Layer.nodeRows_const_mul hab
        (Layer.nodeRows_mono (hA q).2.2.2 le_rfl (by omega)
          fun _ _ _ _ _ _ ↦ le_rfl) (N * l)) le_rfl le_rfl fun j _ m _ t _ ↦
            le_of_eq (by rw [hNl]; ring)⟩
  have hNlD0 : ∀ t, 0 ≤ N * l * αD t := fun t ↦ mul_nonneg (mul_nonneg hN0 hl0) (hαD0 t)
  have hαAM0 : ∀ t, 0 ≤ αA t * ΛM := fun t ↦ mul_nonneg (hαA0 t) hΛM0
  have h2ΛM0 : 0 ≤ 2 * ΛM := by positivity
  have hΛM2 : ΛM ≤ 2 * ΛM := by linarith
  have hΛ2M : Λ ≤ 2 * ΛM := hΛM1.trans hΛM2
  have hT1 : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ (rg.radN (xc t) x)⁻¹ *
        ((N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
          aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).re) * perpGrad (X t) x d)) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aw t * (3 * c ^ 6 * ((N * l * αD t) * aX t)))) *
        (2 * (2 * ΛM)) ^ m *
        (Layer.rowG c j * R ^ j)) := fun q ↦
    Layer.nodeRows_parT_step_aux_mul hab hc haw (fun t ↦ by
      have := hNlD0 t; have := haX t; positivity)
      hΛ0 hΛ2M h2ΛM0 le_rfl hR hwmt
      (Layer.nodeRows_parT_step_aux_mul hab hc hNlD0 haX hΛM0 le_rfl hΛM0 le_rfl hR (hNlD q).1 hpGX)
  have hT3 : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ (rg.radN (xc t) x)⁻¹ *
        ((N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
          aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).im) * perpGrad (X t) x d)) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aw t * (3 * c ^ 6 * ((N * l * αD t) * aX t)))) *
        (2 * (2 * ΛM)) ^ m *
        (Layer.rowG c j * R ^ j)) := fun q ↦
    Layer.nodeRows_parT_step_aux_mul hab hc haw (fun t ↦ by
      have := hNlD0 t; have := haX t; positivity)
      hΛ0 hΛ2M h2ΛM0 le_rfl hR hwmt
      (Layer.nodeRows_parT_step_aux_mul hab hc hNlD0 haX hΛM0 le_rfl hΛM0 le_rfl hR (hNlD q).2 hpGX)
  have hT2 : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ (rg.radN (xc t) x)⁻¹ *
        perpGrad (fun y ↦ (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).im) x d) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aw t * (αA t * ΛM))) * (2 * ΛM) ^ m * (Layer.rowG c j * R ^ j)) :=
        fun q ↦
    Layer.nodeRows_parT_step_aux_mul hab hc haw hαAM0 hΛ0 hΛM1 hΛM0 le_rfl hR hwmt (hpGA q).2
  have hT4 : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ (rg.radN (xc t) x)⁻¹ *
        perpGrad (fun y ↦ (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).re) x d) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aw t * (αA t * ΛM))) * (2 * ΛM) ^ m * (Layer.rowG c j * R ^ j)) :=
        fun q ↦
    Layer.nodeRows_parT_step_aux_mul hab hc haw hαAM0 hΛ0 hΛM1 hΛM0 le_rfl hR hwmt (hpGA q).1
  have hB0 : ∀ j m t,
      (3 * c ^ 6 * (aw t * (3 * c ^ 6 * ((N * l * αD t) * aX t)))) * (2 * (2 * ΛM)) ^ m *
        (Layer.rowG c j * R ^ j) +
        (3 * c ^ 6 * (aw t * (αA t * ΛM))) * (2 * ΛM) ^ m * (Layer.rowG c j * R ^ j) ≤
      (9 * c ^ 12 * (aw t * (N * l * αD t * aX t + αA t * ΛM))) * (4 * ΛM) ^ m *
        (Layer.rowG c j * R ^ j) := by
    intro j m t
    have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
    have e4 : (2 : ℝ) * (2 * ΛM) = 4 * ΛM := by ring
    rw [e4]
    have h24 : (2 * ΛM) ^ m ≤ (4 * ΛM) ^ m := pow_le_pow_left₀ h2ΛM0 (by linarith) m
    have hc6 : (1 : ℝ) ≤ 3 * c ^ 6 := by nlinarith [one_le_pow₀ (n := 6) hc1]
    have hawt := haw t; have hαAt := hαAM0 t; have hDt := hNlD0 t; have haXt := haX t
    have hX1 : 0 ≤ 3 * c ^ 6 * (aw t * (αA t * ΛM)) := by positivity
    have hX2 : 3 * c ^ 6 * (aw t * (αA t * ΛM)) ≤ 9 * c ^ 12 * (aw t * (αA t * ΛM)) := by
      have : 9 * c ^ 12 * (aw t * (αA t * ΛM)) =
          3 * c ^ 6 * (3 * c ^ 6 * (aw t * (αA t * ΛM))) := by ring
      rw [this]; exact le_mul_of_one_le_left hX1 hc6
    nlinarith [mul_le_mul hX2 h24 (pow_nonneg h2ΛM0 m) (by positivity),
        mul_nonneg hX1 (pow_nonneg h2ΛM0 m)]
  have hsubS : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ (rg.radN (xc t) x)⁻¹ *
        (N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
            aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).re) * perpGrad (X t) x d +
          (rg.radN (xc t) x)⁻¹ * perpGrad (fun y ↦
            (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).im) x d) jm mt
      (fun j m t ↦ (9 * c ^ 12 * (aw t * (N * l * αD t * aX t + αA t * ΛM))) * (4 * ΛM) ^ m *
        (Layer.rowG c j * R ^ j)) :=
    fun q ↦
      Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr
        (Layer.nodeRows_add hab (hT1 q) (hT2 q)) fun t x ↦ by ring)
      le_rfl le_rfl fun j _ m _ t _ ↦ hB0 j m t
  have hsubC : ∀ q : Fin 2, Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ (rg.radN (xc t) x)⁻¹ *
        (N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
            aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).im) * perpGrad (X t) x d -
          (rg.radN (xc t) x)⁻¹ * perpGrad (fun y ↦
            (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).re) x d) jm mt
      (fun j m t ↦ (9 * c ^ 12 * (aw t * (N * l * αD t * aX t + αA t * ΛM))) * (4 * ΛM) ^ m *
        (Layer.rowG c j * R ^ j)) :=
    fun q ↦ Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr
        (Layer.nodeRows_add hab (hT3 q) (Layer.nodeRows_sum_aux_neg hab (hT4 q))) fun t x ↦ by ring)
      le_rfl le_rfl fun j _ m _ t _ ↦ hB0 j m t
  have hreq := fun q : Fin 2 ↦ Layer.nodeRows_requad hab q s (hsubS q) (hsubC q)
  have hsub := Layer.nodeRows_sum hab (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hreq q)
  have hsub' : Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ ∑ q : Fin 2, Layer.requad q
        ((rg.radN (xc t) x)⁻¹ * (N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
            aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).re) * perpGrad (X t) x d +
          (rg.radN (xc t) x)⁻¹ * perpGrad (fun y ↦
            (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).im) x d)
        ((rg.radN (xc t) x)⁻¹ * (N * l * (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M x -
            aRing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) 0 x).im) * perpGrad (X t) x d -
          (rg.radN (xc t) x)⁻¹ * perpGrad (fun y ↦
            (ARing rg (xc t) N (Layer.phiL l (X t)) (P.g l q t) M y).re) x d) s)
      jm mt
      (fun j m t ↦ (2 * (9 * c ^ 12 * (aw t * (N * l * αD t * aX t + αA t * ΛM)))) * (4 * ΛM) ^ m *
        (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_mono hsub le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by cas)
  refine ⟨hlead, ?_, ?_⟩
  · exact hsub'
  · have hsum := Layer.nodeRows_add hab hlead hsub'
    have e22 : (2 : ℝ) * (2 * Λ) ≤ 4 * ΛM := by nlinarith
    refine Layer.nodeRows_congr (Layer.nodeRows_mono hsum le_rfl le_rfl fun j _ m _ t _ ↦ ?_) hρ
        fun t ht x hx ↦ ?_
    · have hrow : 0 ≤ Layer.rowG c j * R ^ j := by unfold Layer.rowG; positivity
      have h1 : (2 * (2 * Λ)) ^ m ≤ (4 * ΛM) ^ m := pow_le_pow_left₀ (by positivity) e22 m
      have hX : 0 ≤ 3 * c ^ 6 * (aP t * (N * (3 * c ^ 6 * (aφ t * ρr t)))) := by
        have := haP t; have := hac0 t; positivity
      have hY : 0 ≤ 2 * (9 * c ^ 12 * (aw t * (N * l * αD t * aX t + αA t * ΛM))) := by
        have := haw t; have := hNlD0 t; have := haX t; have := hαAM0 t; positivity
      have hkey := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hX) hrow
      nlinarith [hkey, mul_nonneg hY (pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * ΛM) m)]
    · rw [Layer.nodeRows_uMpresLead_aux_g]
      change P.g l s t x * Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X t y) d x + _ =
          (vMpres rg xc M X N P d).g l s t x
      rw [show (vMpres rg xc M X N P d).g l s t x = ∑ q : Fin 2, Layer.requad q
          (vSRing rg (xc t) N l (X t) (P.g l q t) M x d)
            (vCRing rg (xc t) N l (X t) (P.g l q t) M x d) s from rfl]
      exact (nodeRows_vM_recipe_ring_aux_split rg (xc t) M (X t) hN.ne' P l t (hrne t ht x hx)
        (fun q ↦ hrec0 q t ht x hx) d s).symm

/-- The beyond-frozen model velocity presentation mode by mode: model velocity minus frozen velocity
in the band, zero beyond. -/
theorem nodeRows_vM_recipe_ring_aux_w_apply (rg : RingGeom) (xc : ℝ → R2) (M : ℕ)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (ξ : ℝ → R2) (P : Analysis.Pres) (d : Fin 2) (l : ℕ) (s : Fin 2) (t : ℝ) (x : R2) :
    (wMpres rg xc M X N ξ P d).g l s t x =
      if l ≤ P.L then
        (vMpres rg xc M X N P d).g l s t x - (Layer.uFrPres ξ P d).g l s t x else 0 := by
  change (vMpres rg xc M X N P d).coef l s t x +
      (Analysis.Pres.neg (Layer.uFrPres ξ P d)).coef l s t x = _
  unfold Analysis.Pres.coef
  have hL1 : (vMpres rg xc M X N P d).L = P.L := rfl
  have hL2 : (Analysis.Pres.neg (Layer.uFrPres ξ P d)).L = P.L := rfl
  rw [hL1, hL2]
  by_cases hl : l ≤ P.L
  · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
    change _ + -((Layer.uFrPres ξ P d).g l s t x) = _
    ring
  · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, add_zero]

/-- Node time rows of the frozen part and of its difference with the leading part. -/
theorem nodeRows_vM_recipe_ring_aux_frozen {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (ξ : ℝ → R2) (P : Analysis.Pres) (l : ℕ) (d s : Fin 2) {jm mt : ℕ} {aP ac : ℝ → ℝ}
    (haP : ∀ t, 0 ≤ aP t)
    (hac : ∀ t, 0 ≤ ac t) {Λ₁ Λ₂ Λ R : ℝ} (hΛ1 : 1 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂)
    (hΛ2' : Λ₂ ≤ Λ)
    (hR : 0 ≤ R)
    (hP : Layer.NodeTimeRows (Icc a b) (P.g l s) jm mt (fun j m t ↦
      aP t * Λ₂ ^ m * (Layer.rowG c j * R ^ j)))
    (hcm : Layer.NodeTimeRows (Icc a b) (fun t x ↦
      Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X t y) d x) jm mt
      (fun j m t ↦ ac t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)))
    (hnode : ∀ t ∈ Icc a b, Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X t y) d 0 =
      Layer.perp ((l : ℝ) • ξ t) d / ‖(l : ℝ) • ξ t‖ ^ 2) :
    Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ P.g l s t x * (Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X t y) d x -
        Layer.perp ((l : ℝ) • ξ t) d / ‖(l : ℝ) • ξ t‖ ^ 2)) jm mt
      (fun j m t ↦ (m : ℝ) * (3 * c ^ 6 * 2 ^ m * ((2 * ac t) * aP t) * Λ₁ * Λ ^ (m - 1) *
        (Layer.rowG c j * R ^ j))) ∧
    Layer.NodeTimeRows (Icc a b) ((Layer.uFrPres ξ P d).g l s) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aP t * ac t)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) := by
  have hΛ10 : 0 ≤ Λ₁ := zero_le_one.trans hΛ1
  have hc0fam := nodeRows_vM_recipe_ring_aux_node0 hcm mt
  have hc0' : Layer.NodeTimeRows (Icc a b) (fun t _ ↦
      Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X t y) d 0) jm mt
      (fun j m t ↦ ac t * Λ₁ ^ m * (Layer.rowG c j * R ^ j)) := by
    refine Layer.nodeRows_mono hc0fam le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have := hac t
    split_ifs with hm
    · subst hm; simp
    · unfold Layer.rowG; positivity
  have hdiff0 := Layer.nodeRows_add hab hcm (Layer.nodeRows_sum_aux_neg hab hc0')
  have hdiff : Layer.NodeTimeRows (Icc a b)
      (fun t x ↦ Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X t y) d x -
        Layer.uMleadCoef N (fun y ↦ (l : ℝ) * X t y) d 0) jm mt
      (fun j m t ↦ if 1 ≤ m then (2 * ac t) * Λ₁ ^ m * (Layer.rowG c j * R ^ j) else 0) := by
    refine nodeRows_weights_vanish0_aux
        (Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hdiff0 fun t x ↦ by ring)
      le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)) fun t _ ↦ by ring
  have h2ac : ∀ t, 0 ≤ 2 * ac t := fun t ↦ by have := hac t; positivity
  have hgain := nodeRows_vM_recipe_ring_aux_mul_gain hab hc h2ac haP hΛ10 hΛ1' hΛ2 hΛ2' hR le_rfl hR
      le_rfl hdiff hP
  constructor
  · refine Layer.nodeRows_congr hgain one_pos fun t ht x _ ↦ ?_
    rw [hnode t ht]; ring
  · have hprod := Layer.nodeRows_parT_step_aux_mul hab hc haP hac hΛ2 hΛ2' hΛ10 hΛ1' hR hP hc0'
    refine Layer.nodeRows_congr hprod one_pos fun t ht x _ ↦ ?_
    rw [Layer.timeRows_uFrPres_aux_env, hnode t ht]

end Layer
end Ring
end EulerBlowup
