/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit

public import BoussinesqBlowup.Original.Layer.TimeRates.NodesA.Calculus

/-!
# Node rows of the amplitudes and of presentations

`nodeRows_inv_shp` gives node rows of `1/D` in the shape `δ⁻¹ Λ' ^ m rowG c j R' ^ j`. One step of
the amplitude recursion (`nodeRows_parT_step`) and its real form (`parA_node_recursion`) give the
node rows of the amplitudes `parA` of the local velocity and of their truncated sum `parAK`
(`nodeRows_parA`, `nodeRows_parAK`), with sizes `parANodeSize`; `nodeRows_gradSqInv` treats
`(N² |∇(l X)|²)⁻¹`. The node rows also pass through the operations on presentations: coefficients,
sums, `Ppos`, `omToTrig`, `trigToOm`, `presGradCoeff`, `requad`, `presGrad` and products
(`nodeRows_presMul`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- `nodeConv` of nonnegative bounds is nonnegative. -/
private theorem nodeConv_mono_aux_nonneg : ∀ (m : ℕ) {A B : ℕ → ℕ → ℝ → ℝ},
    (∀ j k t, 0 ≤ A j k t) → (∀ j k t, 0 ≤ B j k t) → ∀ j t, 0 ≤ nodeConv m A B j t := by
  intro m
  induction m with
  | zero =>
    intro A B hA hB j t
    exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA _ _ _)) (hB _ _ _)
  | succ m ih =>
    intro A B hA hB j t
    exact add_nonneg (ih hA (fun j k t ↦ hB j (k + 1) t) j t)
        (ih hB (fun j k t ↦ hA j (k + 1) t) j t)

/-- `nodeConv` is monotone in both bounds. -/
private theorem nodeConv_mono : ∀ (m : ℕ) {A A' B B' : ℕ → ℕ → ℝ → ℝ},
    (∀ j k t, 0 ≤ A j k t) → (∀ j k t, A j k t ≤ A' j k t) → (∀ j k t, 0 ≤ B j k t) →
    (∀ j k t, B j k t ≤ B' j k t) →
    ∀ j t, nodeConv m A B j t ≤ nodeConv m A' B' j t := by
  intro m
  induction m with
  | zero =>
    intro A A' B B' hA hAA hB hBB j t
    change ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i 0 t * B (j - i) 0 t ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A' i 0 t * B' (j - i) 0 t
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hAA i 0 t) (Nat.cast_nonneg _))
        (hBB _ 0 t) (hB _ 0 t)
      (mul_nonneg (Nat.cast_nonneg _) ((hA i 0 t).trans (hAA i 0 t)))
  | succ m ih =>
    intro A A' B B' hA hAA hB hBB j t
    change nodeConv m A (fun j k ↦ B j (k + 1)) j t + nodeConv m B (fun j k ↦ A j (k + 1)) j t ≤
      nodeConv m A' (fun j k ↦ B' j (k + 1)) j t + nodeConv m B' (fun j k ↦ A' j (k + 1)) j t
    exact add_le_add (ih hA hAA (fun j k t ↦ hB j (k + 1) t) (fun j k t ↦ hBB j (k + 1) t) j t)
      (ih hB hBB (fun j k t ↦ hA j (k + 1) t) (fun j k t ↦ hAA j (k + 1) t) j t)

/-- Node rows of `1/D` in the shape `δ⁻¹ Λ' ^ m rowG c j R' ^ j`, from node rows of `D` of the shape
`d Λ ^ m rowG c j R ^ j` with `d ≤ κ δ` and `δ ≤ |D(t, 0)|`. -/
theorem nodeRows_inv_shp {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {D : ℝ → R2 → ℝ}
    {jm mt : ℕ} {d δ : ℝ → ℝ}
    {Λ R κ : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 ≤ R) (hκ : 1 ≤ κ)
    (hD : NodeTimeRows (Icc a b) D jm mt (fun j m t ↦ d t * Λ ^ m * (rowG c j * R ^ j)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ D z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, D t x ≠ 0)
    (hδ : ∀ t ∈ Icc a b, 0 < δ t ∧ δ t ≤ |D t 0|) (hd : ∀ t ∈ Icc a b, d t ≤ κ * δ t)
    (hd0 : ∀ t, 0 ≤ d t)
    (hδ0 : ∀ t, 0 ≤ δ t) :
    NodeTimeRows (Icc a b) (fun t x ↦ (D t x)⁻¹) jm mt
      (fun j m t ↦ (δ t)⁻¹ * (36 * c ^ 12 * κ * 4 ^ mt * Λ) ^ m *
        (rowG c j * (3 * c ^ 6 * κ * R) ^ j)) := by
  have hc1 : 1 ≤ c := by linarith
  set θ : ℝ := 3 * c ^ 6 * κ with hθ
  set Κ : ℝ := 36 * c ^ 12 * κ * 4 ^ mt * Λ with hΚ
  have hθ1 : 1 ≤ θ := by
    rw [hθ]; have : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1; nlinarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΚΛ : Λ ≤ Κ := by
    rw [hΚ]
    have h36 : (1 : ℝ) ≤ 36 * c ^ 12 := by have : (1 : ℝ) ≤ c ^ 12 := one_le_pow₀ hc1; nlinarith
    have h1 : (1 : ℝ) ≤ 36 * c ^ 12 * κ * 4 ^ mt :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h36 hκ)
        (one_le_pow₀ (by norm_num))
    exact le_mul_of_one_le_left hΛ0 h1
  have hΚ0 : 0 ≤ Κ := hΛ0.trans hΚΛ
  have hθR : R ≤ θ * R := le_mul_of_one_le_left hR hθ1
  have hθR0 : 0 ≤ θ * R := hR.trans hθR
  refine nodeRows_inv hab hρ hsm hne ?_ ?_ mt ?_ hD
  · intro t ht
    obtain ⟨hδp, hδle⟩ := hδ t ht
    have h1 : |D t 0|⁻¹ ≤ (δ t)⁻¹ := by
      rw [inv_le_inv₀ (hδp.trans_le hδle) hδp]; exact hδle
    have h2 : (1 : ℝ) ≤ rowG c 0 := by unfold rowG; exact one_le_pow₀ hc1
    calc |D t 0|⁻¹ ≤ (δ t)⁻¹ := h1
      _ = (δ t)⁻¹ * Κ ^ 0 * (1 * (θ * R) ^ 0) := by simp
      _ ≤ (δ t)⁻¹ * Κ ^ 0 * (rowG c 0 * (θ * R) ^ 0) := by gcongr
  · intro j hj1 hj t ht
    obtain ⟨hδp, hδle⟩ := hδ t ht
    have hinv : |D t 0|⁻¹ ≤ (δ t)⁻¹ := by
      rw [inv_le_inv₀ (hδp.trans_le hδle) hδp]; exact hδle
    have hterm : ∀ i ∈ Finset.range j,
        (j.choose i : ℝ) * ((δ t)⁻¹ * Κ ^ 0 * (rowG c i * (θ * R) ^ i)) *
          (d t * Λ ^ 0 * (rowG c (j - i) * R ^ (j - i))) ≤
          ((δ t)⁻¹ * (κ * δ t) * (θ ^ (j - 1) * R ^ j)) *
            ((j.choose i : ℝ) * (rowG c i * 1 ^ i) * (rowG c (j - i) * 1 ^ (j - i))) := by
      intro i hi
      have hi' : i < j := Finset.mem_range.mp hi
      have hij : i ≤ j - 1 := by omega
      have hpow : (θ * R) ^ i * R ^ (j - i) ≤ θ ^ (j - 1) * R ^ j := by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi'.le]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hθ1 hij) (pow_nonneg hR _)
      have hdd := hd t ht
      simp only [pow_zero, mul_one, one_pow]
      have hrow : 0 ≤ (j.choose i : ℝ) * rowG c i * rowG c (j - i) := by unfold rowG; positivity
      calc (j.choose i : ℝ) * ((δ t)⁻¹ * (rowG c i * (θ * R) ^ i)) * (d t *
          (rowG c (j - i) * R ^ (j - i)))
          = ((δ t)⁻¹ * d t) * ((θ * R) ^ i * R ^ (j - i)) *
            ((j.choose i : ℝ) * rowG c i * rowG c (j - i)) := by ring
        _ ≤ ((δ t)⁻¹ * (κ * δ t)) * (θ ^ (j - 1) * R ^ j) *
            ((j.choose i : ℝ) * rowG c i * rowG c (j - i)) := by
            gcongr
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hconv : ∑ i ∈ Finset.range j, (j.choose i : ℝ) * (rowG c i * 1 ^ i) *
        (rowG c (j - i) * 1 ^ (j - i)) ≤
        3 * c ^ 6 * (rowG c j * 1 ^ j) := by
      have hfull := rowG_conv hc zero_le_one le_rfl zero_le_one le_rfl j
      have hlast : 0 ≤ (j.choose j : ℝ) * (rowG c j * 1 ^ j) * (rowG c (j - j) * 1 ^ (j - j)) := by
        unfold rowG; positivity
      rw [Finset.sum_range_succ] at hfull
      linarith
    have hK0 : 0 ≤ (δ t)⁻¹ * (κ * δ t) * (θ ^ (j - 1) * R ^ j) := by positivity
    calc |D t 0|⁻¹ * ∑ i ∈ Finset.range j,
          (j.choose i : ℝ) * ((δ t)⁻¹ * Κ ^ 0 * (rowG c i * (θ * R) ^ i)) *
          (d t * Λ ^ 0 * (rowG c (j - i) * R ^ (j - i)))
        ≤ (δ t)⁻¹ * (((δ t)⁻¹ * (κ * δ t) * (θ ^ (j - 1) * R ^ j)) *
          (3 * c ^ 6 * (rowG c j * 1 ^ j))) := by
          refine mul_le_mul hinv (hsum.trans (mul_le_mul_of_nonneg_left hconv hK0)) ?_
              (by have := hδp.le; positivity)
          exact Finset.sum_nonneg fun i _ ↦ by
            have := hδp.le; have := hd0 t; unfold rowG; positivity
      _ = (δ t)⁻¹ * Κ ^ 0 * (rowG c j * (θ * R) ^ j) := by
          have hδne : δ t ≠ 0 := hδp.ne'
          obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel, one_pow, mul_one, pow_zero]
          rw [hθ]; field_simp; ring
  · intro m hm j _ t ht
    obtain ⟨hδp, _⟩ := hδ t ht
    have hdd := hd t ht
    have hQ : ∀ j' k t', nodeConv k (fun j m t ↦ (δ t)⁻¹ * Κ ^ m * (rowG c j * (θ * R) ^ j))
        (fun j'' k' ↦ (fun j m t ↦ d t * Λ ^ m * (rowG c j * R ^ j)) j'' (k' + 1)) j' t' ≤
        3 * c ^ 6 * 2 ^ k * ((δ t')⁻¹ * (d t' * Λ)) * Κ ^ k * (rowG c j' * (θ * R) ^ j') := by
      intro j' k t'
      have e : (fun j'' k' ↦ (fun j m t ↦ d t * Λ ^ m * (rowG c j * R ^ j)) j'' (k' + 1)) =
          fun j k t ↦ (d t * Λ) * Λ ^ k * (rowG c j * R ^ j) := by funext j k t; ring
      rw [e]
      exact nodeConv_shp hc k hΚ0 le_rfl hΛ0 hΚΛ hθR0 le_rfl hR hθR _ _
        (fun t ↦ by have := hδ0 t; positivity) (fun t ↦ mul_nonneg (hd0 t) hΛ0) j' t'
    have hRnn : ∀ j k t, 0 ≤ (fun j m t ↦ (δ t)⁻¹ * Κ ^ m * (rowG c j * (θ * R) ^ j)) j k t :=
      fun j k t ↦ by
      have := hδ0 t; simp only; unfold rowG; positivity
    have hAnn : ∀ j k t, 0 ≤ (fun j'' k' ↦
        (fun j m t ↦ d t * Λ ^ m * (rowG c j * R ^ j)) j'' (k' + 1)) j k t :=
      fun j k t ↦ by have := hd0 t; simp only; unfold rowG; positivity
    have hQnn : ∀ j' k t', 0 ≤ nodeConv k (fun j m t ↦ (δ t)⁻¹ * Κ ^ m * (rowG c j * (θ * R) ^ j))
        (fun j'' k' ↦ (fun j m t ↦ d t * Λ ^ m * (rowG c j * R ^ j)) j'' (k' + 1)) j' t' :=
      fun j' k t' ↦ nodeConv_mono_aux_nonneg k hRnn hAnn j' t'
    have hQ' : ∀ j' k t', nodeConv k (fun j m t ↦ (δ t)⁻¹ * Κ ^ m * (rowG c j * (θ * R) ^ j))
        (fun j'' k' ↦ (fun j m t ↦ d t * Λ ^ m * (rowG c j * R ^ j)) j'' (k' + 1)) j' t' ≤
        (fun j k t ↦ (3 * c ^ 6 * ((δ t)⁻¹ * (d t * Λ))) * (2 * Κ) ^ k * (rowG c j * (θ * R) ^ j))
          j' k t' := by
      intro j' k t'
      refine (hQ j' k t').trans (le_of_eq ?_)
      simp only [mul_pow]; ring
    have h1 := nodeConv_mono m hRnn (fun _ _ _ ↦ le_rfl) hQnn hQ' j t
    refine h1.trans ?_
    have h2Κ : Κ ≤ 2 * Κ := by linarith
    have h2 := nodeConv_shp hc m hΚ0 h2Κ (by positivity) le_rfl hθR0 le_rfl hθR0 le_rfl
      (fun t ↦ (δ t)⁻¹) (fun t ↦ 3 * c ^ 6 * ((δ t)⁻¹ * (d t * Λ)))
      (fun t ↦ by have := hδ0 t; positivity) (fun t ↦ by
        have := hδ0 t; have := hd0 t; positivity) j t
    refine h2.trans ?_
    have hδd : (δ t)⁻¹ * d t ≤ κ := by
      rw [inv_mul_le_iff₀ hδp, mul_comm]; exact hdd
    have h4 : (4 : ℝ) ^ m ≤ 4 ^ mt := pow_le_pow_right₀ (by norm_num) hm.le
    have hrow : 0 ≤ rowG c j * (θ * R) ^ j := by unfold rowG; positivity
    have hkey : 3 * c ^ 6 * 2 ^ m * ((δ t)⁻¹ * (3 * c ^ 6 * ((δ t)⁻¹ * (d t * Λ)))) * (2 * Κ) ^ m ≤
        (δ t)⁻¹ * Κ ^ (m + 1) := by
      rw [mul_pow, pow_succ Κ m, ← mul_assoc ((δ t)⁻¹) (Κ ^ m) Κ]
      have : 3 * c ^ 6 * 2 ^ m * ((δ t)⁻¹ * (3 * c ^ 6 * ((δ t)⁻¹ * (d t * Λ)))) * (2 ^ m * Κ ^ m) =
          (δ t)⁻¹ * Κ ^ m * (9 * c ^ 12 * (2 ^ m * 2 ^ m) * ((δ t)⁻¹ * d t) * Λ) := by ring
      rw [this]
      have hnn : 0 ≤ (δ t)⁻¹ * Κ ^ m := by have := hδ0 t; positivity
      refine mul_le_mul_of_nonneg_left ?_ hnn
      have h22 : (2 : ℝ) ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
      rw [h22, hΚ]
      have : 0 ≤ c ^ 12 := by positivity
      have : 0 ≤ (δ t)⁻¹ * d t := by have := hδ0 t; have := hd0 t; positivity
      calc 9 * c ^ 12 * 4 ^ m * ((δ t)⁻¹ * d t) * Λ ≤ 9 * c ^ 12 * 4 ^ mt * κ * Λ := by gcongr
        _ ≤ 36 * c ^ 12 * κ * 4 ^ mt * Λ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) mt]
    calc 3 * c ^ 6 * 2 ^ m * ((δ t)⁻¹ * (3 * c ^ 6 * ((δ t)⁻¹ * (d t * Λ)))) * (2 * Κ) ^ m *
          (rowG c j * (θ * R) ^ j)
        ≤ ((δ t)⁻¹ * Κ ^ (m + 1)) * (rowG c j * (θ * R) ^ j) := mul_le_mul_of_nonneg_right hkey hrow
      _ = _ := by ring

/-- Node rows restrict to a subinterval. -/
theorem nodeRows_restrict {a b a' b' : ℝ} (hab' : a' < b') (ha : a ≤ a') (hb : b' ≤ b)
    {g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hg : NodeTimeRows (Icc a b) g jm mt A) :
      NodeTimeRows (Icc a' b') g jm mt A := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have hab : a < b := lt_of_le_of_lt ha (lt_of_lt_of_le hab' hb)
  obtain ⟨ρ, hρ, hj⟩ := hg.1
  refine ⟨⟨ρ, hρ, hj.mono (Set.prod_mono hsub le_rfl)⟩, fun w hw j' hj' t ht ↦ ?_⟩
  have hsm := nodeRows_smooth hab hg w
  have heq : iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a' b') t =
      iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a b) t := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab') (uniqueDiffOn_Icc hab)
        (hsm.of_le (by exact_mod_cast le_top)) ht]
  rw [heq]
  exact hg.2 w hw j' hj' t (hsub ht)

/-- Node rows of a product in the shape with a common `R`:
`3c⁶ 2 ^ m af ag Λ ^ m rowG c j R ^ j`. -/
theorem nodeRows_parT_step_aux_mul {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    {f g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {af ag : ℝ → ℝ} (haf : ∀ t, 0 ≤ af t) (hag : ∀ t, 0 ≤ ag t) {Λ₁ Λ₂ Λ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ)
    (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR : 0 ≤ R)
    (hf : NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af t * Λ₁ ^ m * (rowG c j * R ^ j)))
    (hg : NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ ag t * Λ₂ ^ m * (rowG c j * R ^ j))) :
    NodeTimeRows (Icc a b) (fun t x ↦ f t x * g t x) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (af t * ag t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
  refine nodeRows_mono (nodeRows_mul hab hf hg) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
  refine (nodeConv_shp hc m hΛ1 hΛ1' hΛ2 hΛ2' hR le_rfl hR le_rfl af ag haf hag j t).trans
      (le_of_eq ?_)
  rw [mul_pow]; ring

/-- Node rows in the shape `af Λ₁ ^ m rowG c j R ^ j` regraded to a larger amplitude `af'` and rate
`Λ ≥ Λ₁`. -/
theorem nodeRows_parT_step_aux_regrade {a b : ℝ} {c : ℝ} (hc : 2 ≤ c) {f : ℝ → R2 → ℝ}
    {jm mt : ℕ} {af : ℝ → ℝ}
    (haf : ∀ t, 0 ≤ af t) {Λ₁ Λ R : ℝ} (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hR : 0 ≤ R) {af' : ℝ → ℝ}
    (haf' : ∀ t ∈ Icc a b, af t ≤ af' t)
    (hf : NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af t * Λ₁ ^ m * (rowG c j * R ^ j))) :
    NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af' t * Λ ^ m * (rowG c j * R ^ j)) := by
  refine nodeRows_mono hf le_rfl le_rfl fun j _ m _ t ht ↦ ?_
  have : 0 ≤ c := by linarith
  have hrow : 0 ≤ rowG c j * R ^ j := by unfold rowG; positivity
  exact mul_le_mul (mul_le_mul (haf' t ht) (pow_le_pow_left₀ hΛ1 hΛ1' m) (pow_nonneg hΛ1 m)
    ((haf t).trans (haf' t ht))) le_rfl hrow (mul_nonneg ((haf t).trans (haf' t ht))
      (pow_nonneg (hΛ1.trans hΛ1') m))

/-- One step of the amplitude recursion at the node: node rows of `parT N φ a / (N² |∇φ|²)` from
node rows of the real and imaginary parts of `a` up to order `mt + 2`, of `∇φ` and of
`(N² |∇φ|²)⁻¹`. -/
theorem nodeRows_parT_step {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm mt : ℕ}
    {Λ₁ R N : ℝ} (hΛ1 : 1 ≤ Λ₁)
    (hR : 0 ≤ R) (hN : 0 ≤ N) {ar ai r : ℝ → R2 → ℝ} {φ : ℝ → R2 → ℝ} {α aφ ρr : ℝ → ℝ}
    (hα : ∀ t, 0 ≤ α t) (haφ : ∀ t, 0 ≤ aφ t) (hρr : ∀ t, 0 ≤ ρr t)
    (hAR : NodeTimeRows (Icc a b) ar jm (mt + 2) (fun j m t ↦ α t * Λ₁ ^ m * (rowG c j * R ^ j)))
    (hAI : NodeTimeRows (Icc a b) ai jm (mt + 2) (fun j m t ↦ α t * Λ₁ ^ m * (rowG c j * R ^ j)))
    (hφ0 : NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm (mt + 1) (fun j m t ↦
      aφ t * Λ₁ ^ m * (rowG c j * R ^ j)))
    (hφ1 : NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm (mt + 1) (fun j m t ↦
      aφ t * Λ₁ ^ m * (rowG c j * R ^ j)))
    (hr : NodeTimeRows (Icc a b) r jm mt (fun j m t ↦ ρr t * Λ₁ ^ m * (rowG c j * R ^ j))) :
    NodeTimeRows (Icc a b)
      (fun t x ↦
        (lap (ar t) x - 2 * N * (pd 0 (φ t) x * pd 0 (ai t) x + pd 1 (φ t) x * pd 1 (ai t) x)
        - N * ai t x * lap (φ t) x) * r t x) jm mt
      (fun j m t ↦ (6 * c ^ 6 * ρr t * α t * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t)) * (4 * Λ₁) ^
        m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b)
      (fun t x ↦
        (lap (ai t) x + 2 * N * (pd 0 (φ t) x * pd 0 (ar t) x + pd 1 (φ t) x * pd 1 (ar t) x)
        + N * ar t x * lap (φ t) x) * r t x) jm mt
      (fun j m t ↦ (6 * c ^ 6 * ρr t * α t * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t)) * (4 * Λ₁) ^
        m * (rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ₁ := zero_le_one.trans hΛ1
  have hΛ2 : Λ₁ ≤ 2 * Λ₁ := by linarith
  have h2Λ0 : 0 ≤ 2 * Λ₁ := by positivity
  have key : ∀ (u v : ℝ → R2 → ℝ) (s : ℝ),
      NodeTimeRows (Icc a b) u jm (mt + 2) (fun j m t ↦ α t * Λ₁ ^ m * (rowG c j * R ^ j)) →
      NodeTimeRows (Icc a b) v jm (mt + 2) (fun j m t ↦ α t * Λ₁ ^ m * (rowG c j * R ^ j)) →
      (s = 1 ∨ s = -1) →
      NodeTimeRows (Icc a b)
        (fun t x ↦
          (lap (u t) x + s * (2 * N * (pd 0 (φ t) x * pd 0 (v t) x + pd 1 (φ t) x * pd 1 (v t) x))
          + s * (N * v t x * lap (φ t) x)) * r t x) jm mt
        (fun j m t ↦ (6 * c ^ 6 * ρr t * α t * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t)) * (4 * Λ₁) ^
          m * (rowG c j * R ^ j)) := by
    intro u v s hu hv hs
    have hs1 : |s| = 1 := by rcases hs with h | h <;> simp [h]
    have hu2 : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (pd i (u t)) x) jm mt
        (fun j m t ↦ (α t * Λ₁ ^ 2) * Λ₁ ^ m * (rowG c j * R ^ j)) := by
      intro i
      have h := nodeRows_pd hab (nodeRows_pd hab hu i) i
      refine nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      ring
    have hlap : NodeTimeRows (Icc a b) (fun t x ↦ lap (u t) x) jm mt
        (fun j m t ↦ (2 * α t * Λ₁ ^ 2) * (2 * Λ₁) ^ m * (rowG c j * R ^ j)) := by
      have h := nodeRows_add hab (hu2 0) (hu2 1)
      refine nodeRows_parT_step_aux_regrade hc (af := fun t ↦ 2 * α t * Λ₁ ^ 2) (fun t ↦ by
        have := hα t; positivity)
        hΛ0 hΛ2 hR (fun t _ ↦ le_rfl) (nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_)
      ring
    have hv1 : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (v t) x) jm (mt + 1)
        (fun j m t ↦ (α t * Λ₁) * Λ₁ ^ m * (rowG c j * R ^ j)) := by
      intro i
      refine nodeRows_mono (nodeRows_pd hab hv i) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      ring
    have hprod : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (φ t) x * pd i (v t) x) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aφ t * (α t * Λ₁))) * (2 * Λ₁) ^ m * (rowG c j * R ^ j)) := by
      intro i
      have hφi : NodeTimeRows (Icc a b) (fun t x ↦ pd i (φ t) x) jm mt
          (fun j m t ↦ aφ t * Λ₁ ^ m * (rowG c j * R ^ j)) := by
        fin_cases i
        · exact nodeRows_mono hφ0 le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl
        · exact nodeRows_mono hφ1 le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl
      exact nodeRows_parT_step_aux_mul hab hc haφ (fun t ↦ by
        have := hα t; positivity) hΛ0 le_rfl hΛ0 le_rfl hR hφi
        (nodeRows_mono (hv1 i) le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl)
    have hgrad : NodeTimeRows (Icc a b)
        (fun t x ↦ 2 * N * (pd 0 (φ t) x * pd 0 (v t) x + pd 1 (φ t) x * pd 1 (v t) x)) jm mt
        (fun j m t ↦ (12 * c ^ 6 * N * aφ t * α t * Λ₁) * (2 * Λ₁) ^ m * (rowG c j * R ^ j)) := by
      have h := nodeRows_const_mul hab (nodeRows_add hab (hprod 0) (hprod 1)) (2 * N)
      refine nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * N)]; ring
    have hφ2 : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (pd i (φ t)) x) jm mt
        (fun j m t ↦ (aφ t * Λ₁) * Λ₁ ^ m * (rowG c j * R ^ j)) := by
      intro i
      have hφi : NodeTimeRows (Icc a b) (fun t x ↦ pd i (φ t) x) jm (mt + 1)
          (fun j m t ↦ aφ t * Λ₁ ^ m * (rowG c j * R ^ j)) := by
        fin_cases i
        · exact hφ0
        · exact hφ1
      refine nodeRows_mono (nodeRows_pd hab hφi i) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      ring
    have hlapφ : NodeTimeRows (Icc a b) (fun t x ↦ lap (φ t) x) jm mt
        (fun j m t ↦ (2 * aφ t * Λ₁) * Λ₁ ^ m * (rowG c j * R ^ j)) := by
      refine nodeRows_mono (nodeRows_add hab (hφ2 0) (hφ2 1)) le_rfl le_rfl fun j _ m _ t _ ↦
          le_of_eq ?_
      ring
    have hv0 : NodeTimeRows (Icc a b) v jm mt (fun j m t ↦ α t * Λ₁ ^ m * (rowG c j * R ^ j)) :=
      nodeRows_mono hv le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl
    have hvlap : NodeTimeRows (Icc a b) (fun t x ↦ N * v t x * lap (φ t) x) jm mt
        (fun j m t ↦ (6 * c ^ 6 * N * α t * aφ t * Λ₁) * (2 * Λ₁) ^ m * (rowG c j * R ^ j)) := by
      have h := nodeRows_parT_step_aux_mul hab hc hα (fun t ↦ by
        have := haφ t; positivity) hΛ0 le_rfl hΛ0 le_rfl hR hv0 hlapφ
      have h' := nodeRows_const_mul hab h N
      refine nodeRows_mono (nodeRows_sum_aux_congr h' fun t x ↦ by ring) le_rfl le_rfl
          fun j _ m _ t _ ↦ le_of_eq ?_
      rw [abs_of_nonneg hN]; ring
    have hs_grad := nodeRows_const_mul hab hgrad s
    have hs_vlap := nodeRows_const_mul hab hvlap s
    have hbr := nodeRows_add hab (nodeRows_add hab hlap hs_grad) hs_vlap
    have hbr' : NodeTimeRows (Icc a b)
        (fun t x ↦ lap (u t) x + s *
          (2 * N * (pd 0 (φ t) x * pd 0 (v t) x + pd 1 (φ t) x * pd 1 (v t) x))
          + s * (N * v t x * lap (φ t) x)) jm mt
        (fun j m t ↦ (2 * α t * Λ₁ * (Λ₁ + 9 * c ^ 6 * N * aφ t)) * (2 * Λ₁) ^
          m * (rowG c j * R ^ j)) := by
      refine nodeRows_mono hbr le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      rw [hs1]; ring
    have hρΛ : NodeTimeRows (Icc a b) r jm mt (fun j m t ↦ ρr t * Λ₁ ^ m * (rowG c j * R ^ j)) := hr
    have hfin := nodeRows_parT_step_aux_mul hab hc (fun t ↦ by
      have := hα t; have := haφ t; positivity) hρr
      h2Λ0 le_rfl hΛ0 hΛ2 hR hbr' hρΛ
    refine nodeRows_mono hfin le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    ring
  refine ⟨?_, ?_⟩
  · have h := key ar ai (-1) hAR hAI (Or.inr rfl)
    exact nodeRows_sum_aux_congr h fun t x ↦ by ring
  · have h := key ai ar 1 hAI hAR (Or.inl rfl)
    exact nodeRows_sum_aux_congr h fun t x ↦ by ring

/-- Complex partial derivatives keep smoothness on an open set. -/
theorem parA_node_recursion_aux_pdC_smooth {S : Set R2} (hS : IsOpen S) {f : R2 → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (i : Fin 2) :
    ContDiffOn ℝ ∞ (pdC i f) S := by
  unfold pdC
  exact (hf.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const

/-- Second complex partial derivatives in terms of second partial derivatives of the real and
imaginary parts. -/
theorem parA_node_recursion_aux_re_pdC2 {S : Set R2} (hS : IsOpen S) {f : R2 → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (i j : Fin 2)
    {x : R2} (hx : x ∈ S) :
    (pdC i (pdC j f) x).re = pd i (pd j (fun y ↦ (f y).re)) x ∧
      (pdC i (pdC j f) x).im = pd i (pd j (fun y ↦ (f y).im)) x := by
  have hfd : ∀ y ∈ S, DifferentiableAt ℝ f y := fun y hy ↦
    (hf.differentiableOn (by simp) y hy).differentiableAt (hS.mem_nhds hy)
  have hpd := parA_node_recursion_aux_pdC_smooth hS hf j
  have hpdd : DifferentiableAt ℝ (pdC j f) x :=
    (hpd.differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  obtain ⟨h1, h2⟩ := piece_smooth_auxReIm hpdd i
  have ere : (fun y ↦ (pdC j f y).re) =ᶠ[𝓝 x] pd j (fun y ↦ (f y).re) :=
    Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy ↦ (piece_smooth_auxReIm (hfd y hy) j).1
  have eim : (fun y ↦ (pdC j f y).im) =ᶠ[𝓝 x] pd j (fun y ↦ (f y).im) :=
    Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy ↦ (piece_smooth_auxReIm (hfd y hy) j).2
  refine ⟨?_, ?_⟩
  · rw [h1]; unfold pd; rw [ere.fderiv_eq]; rfl
  · rw [h2]; unfold pd; rw [eim.fderiv_eq]; rfl

/-- Every amplitude `parA k` is smooth on an open set where `φ` and `g` are smooth and `N² |∇φ|²`
does not vanish. -/
theorem parA_node_recursion_aux_smooth {S : Set R2} (hS : IsOpen S) (N : ℝ) {φ g : R2 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ S)
    (hg : ContDiffOn ℝ ∞ g S) (hne : ∀ x ∈ S, N ^ 2 * gradSq φ x ≠ 0) :
    ∀ k, ContDiffOn ℝ ∞ (parA N φ g k) S := by
  have hpd : ∀ i, ContDiffOn ℝ ∞ (pd i φ) S := fun i ↦ Evolution.cnormOn_add_le_aux_smooth hS hφ [i]
  have hD : ContDiffOn ℝ ∞ (fun x ↦ (((N ^ 2 * gradSq φ x : ℝ)) : ℂ)) S := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul ?_)
    unfold gradSq
    exact ((hpd 0).pow 2).add ((hpd 1).pow 2)
  have hDne : ∀ x ∈ S, (((N ^ 2 * gradSq φ x : ℝ)) : ℂ) ≠ 0 := fun x hx ↦ by
    rw [Complex.ofReal_ne_zero]; exact hne x hx
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ ((((N ^ 2 * gradSq φ x : ℝ)) : ℂ))⁻¹) S := hD.inv hDne
  intro k
  induction k with
  | zero =>
    have h : ContDiffOn ℝ ∞ (fun x ↦ -((g x : ℂ) / ((N ^ 2 * gradSq φ x : ℝ) : ℂ))) S :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hg).mul hinv).neg.congr fun y _ ↦ by rfl
    exact h
  | succ k ih =>
    have hlapr : ContDiffOn ℝ ∞ (fun x ↦ lap φ x) S := by
      unfold lap
      exact (Evolution.cnormOn_add_le_aux_smooth hS (hpd 0) [0]).add
          (Evolution.cnormOn_add_le_aux_smooth hS (hpd 1) [1])
    have hlapφ : ContDiffOn ℝ ∞ (fun x ↦ (lap φ x : ℂ)) S :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hlapr
    have hT : ContDiffOn ℝ ∞ (parT N φ (parA N φ g k)) S := by
      unfold parT lapC
      have h00 :=
        parA_node_recursion_aux_pdC_smooth hS (parA_node_recursion_aux_pdC_smooth hS ih 0) 0
      have h11 :=
        parA_node_recursion_aux_pdC_smooth hS (parA_node_recursion_aux_pdC_smooth hS ih 1) 1
      have h0 := parA_node_recursion_aux_pdC_smooth hS ih 0
      have h1 := parA_node_recursion_aux_pdC_smooth hS ih 1
      have hφ0 : ContDiffOn ℝ ∞ (fun x ↦ (pd 0 φ x : ℂ)) S :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hpd 0)
      have hφ1 : ContDiffOn ℝ ∞ (fun x ↦ (pd 1 φ x : ℂ)) S :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hpd 1)
      exact ((h00.add h11).add (contDiffOn_const.mul ((hφ0.mul h0).add (hφ1.mul h1)))).add
        ((contDiffOn_const.mul ih).mul hlapφ)
    have h : ContDiffOn ℝ ∞ (fun x ↦
        parT N φ (parA N φ g k) x / ((N ^ 2 * gradSq φ x : ℝ) : ℂ)) S :=
      (hT.mul hinv).congr fun y _ ↦ by rw [div_eq_mul_inv]
    exact h

/-- The amplitude recursion in real form: `Re A₀ = -g/(N² |∇φ|²)`, `Im A₀ = 0`, and the real and
imaginary parts of `A_(k+1)` are Laplacians and gradients of those of `A_k`, divided by
`N² |∇φ|²`. -/
private theorem parA_node_recursion {S : Set R2} (hS : IsOpen S) (N : ℝ) {φ g : R2 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ S)
    (hg : ContDiffOn ℝ ∞ g S) (hne : ∀ x ∈ S, N ^ 2 * gradSq φ x ≠ 0) {x : R2}
    (hx : x ∈ S) (k : ℕ) :
    (parA N φ g 0 x).re = -(g x * (N ^ 2 * gradSq φ x)⁻¹) ∧ (parA N φ g 0 x).im = 0 ∧
    (parA N φ g (k + 1) x).re =
      (lap (fun y ↦ (parA N φ g k y).re) x
        - 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (parA N φ g k y).im) x +
          pd 1 φ x * pd 1 (fun y ↦ (parA N φ g k y).im) x)
        - N * (parA N φ g k x).im * lap φ x) * (N ^ 2 * gradSq φ x)⁻¹ ∧
    (parA N φ g (k + 1) x).im =
      (lap (fun y ↦ (parA N φ g k y).im) x
        + 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (parA N φ g k y).re) x +
          pd 1 φ x * pd 1 (fun y ↦ (parA N φ g k y).re) x)
        + N * (parA N φ g k x).re * lap φ x) * (N ^ 2 * gradSq φ x)⁻¹ := by
  have hk := parA_node_recursion_aux_smooth hS N hφ hg hne k
  have hkd : DifferentiableAt ℝ (parA N φ g k) x :=
    (hk.differentiableOn (by simp) x hx).differentiableAt (hS.mem_nhds hx)
  obtain ⟨r00, i00⟩ := parA_node_recursion_aux_re_pdC2 hS hk 0 0 hx
  obtain ⟨r11, i11⟩ := parA_node_recursion_aux_re_pdC2 hS hk 1 1 hx
  obtain ⟨r0, i0⟩ := piece_smooth_auxReIm hkd 0
  obtain ⟨r1, i1⟩ := piece_smooth_auxReIm hkd 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (-((g x : ℂ) / ((N ^ 2 * gradSq φ x : ℝ) : ℂ))).re = _
    rw [Complex.neg_re, ← Complex.ofReal_div, Complex.ofReal_re, div_eq_mul_inv]
  · change (-((g x : ℂ) / ((N ^ 2 * gradSq φ x : ℝ) : ℂ))).im = 0
    rw [Complex.neg_im, ← Complex.ofReal_div, Complex.ofReal_im, neg_zero]
  · change (parT N φ (parA N φ g k) x / ((N ^ 2 * gradSq φ x : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re, div_eq_mul_inv]
    congr 1
    unfold parT lapC lap
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, r00, r11, i0, i1, Complex.re_ofNat, Complex.im_ofNat]
    ring
  · change (parT N φ (parA N φ g k) x / ((N ^ 2 * gradSq φ x : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im, div_eq_mul_inv]
    congr 1
    unfold parT lapC lap
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, i00, i11, r0, r1, Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- The size of the node rows of `parA k`, defined by the recursion of `nodeRows_parT_step`. -/
@[expose] def parANodeSize (c N Λ : ℝ) (ag aφ ρr : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => 3 * c ^ 6 * ag t * ρr t
  | k + 1, t => 6 * c ^ 6 * ρr t * parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) *
      (2 * 4 ^ k * Λ + 9 * c ^ 6 * N * aφ t)

/-- `parANodeSize` is nonnegative. -/
theorem nodeRows_parA_aux_size_nonneg (c : ℝ) {N Λ : ℝ} (hN : 0 ≤ N) (hΛ : 0 ≤ Λ) {ag aφ ρr : ℝ → ℝ}
    (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t) (hρr : ∀ t, 0 ≤ ρr t) :
      ∀ k t, 0 ≤ parANodeSize c N Λ ag aφ ρr k t := by
  intro k
  induction k with
  | zero => intro t; have := hag t; have := hρr t; simp only [parANodeSize]; positivity
  | succ k ih =>
      intro t; have := ih t; have := haφ t; have := hρr t; simp only [parANodeSize]; positivity

/-- Node rows of the amplitudes: for an envelope `g` and phase `φ` with node rows up to order
`mt + 2K`, each `parA k`, `k ≤ K`, has node rows of size `parANodeSize k` with rate `2 · 4 ^ k Λ`,
in real and imaginary part. -/
theorem nodeRows_parA {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm : ℕ} {Λ R N : ℝ}
    (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    (hN : 0 ≤ N) {g φ : ℝ → R2 → ℝ} {ag aφ ρr : ℝ → ℝ} (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t)
    (hρr : ∀ t, 0 ≤ ρr t) {ρ : ℝ} (hρ : 0 < ρ)
    (hφs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (φ t) (Metric.ball 0 ρ))
    (hgs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (g t) (Metric.ball 0 ρ))
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, N ^ 2 * gradSq (φ t) x ≠ 0) (K mt : ℕ)
    (hg : NodeTimeRows (Icc a b) g jm (mt + 2 * K) (fun j m t ↦ ag t * Λ ^ m * (rowG c j * R ^ j)))
    (hφ0 : NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm (mt + 2 * K) (fun j m t ↦
      aφ t * Λ ^ m * (rowG c j * R ^ j)))
    (hφ1 : NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm (mt + 2 * K) (fun j m t ↦
      aφ t * Λ ^ m * (rowG c j * R ^ j)))
    (hr : NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * gradSq (φ t) x)⁻¹) jm (mt + 2 * K)
      (fun j m t ↦ ρr t * Λ ^ m * (rowG c j * R ^ j))) :
    ∀ k ≤ K,
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).re) jm (mt + 2 * (K - k))
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).im) jm (mt + 2 * (K - k))
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^
          m * (rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hO : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have hrec := fun t (ht : t ∈ Icc a b) x (hx : x ∈ Metric.ball (0 : R2) ρ) (k : ℕ) ↦
    parA_node_recursion hO N (hφs t ht) (hgs t ht) (hne t ht) hx k
  have hsz := nodeRows_parA_aux_size_nonneg c hN hΛ0 hag haφ hρr
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero, mul_one]
    have hprod := nodeRows_parT_step_aux_mul hab hc hag hρr hΛ0 le_rfl hΛ0 le_rfl hR hg hr
    have hneg := nodeRows_sum_aux_neg hab hprod
    constructor
    · refine nodeRows_congr (nodeRows_mono hneg le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) hρ
          fun t ht x hx ↦ ?_
      · simp only [parANodeSize]; ring
      · rw [(hrec t ht x hx 0).1]
    · have hz := nodeRows_sum_aux_zero (Icc a b) jm (mt + 2 * K)
      refine nodeRows_congr (nodeRows_mono hz le_rfl le_rfl fun j _ m _ t _ ↦ ?_) hρ
          fun t ht x hx ↦ ?_
      · have := hsz 0 t; unfold rowG; positivity
      · rw [(hrec t ht x hx 0).2.1]
  | succ k ih =>
    intro hk
    obtain ⟨hAR, hAI⟩ := ih (Nat.le_of_succ_le hk)
    have hmt : mt + 2 * (K - k) = (mt + 2 * (K - (k + 1))) + 2 := by omega
    rw [hmt] at hAR hAI
    set Λ₁ : ℝ := 2 * 4 ^ k * Λ with hΛ1def
    have hΛ1 : 1 ≤ Λ₁ := by
      rw [hΛ1def]; have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num); nlinarith
    have hΛΛ1 : Λ ≤ Λ₁ := by
      rw [hΛ1def]; have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num); nlinarith
    have hφ0' : NodeTimeRows (Icc a b) (fun t x ↦ pd 0 (φ t) x) jm ((mt + 2 * (K - (k + 1))) + 1)
        (fun j m t ↦ aφ t * Λ₁ ^ m * (rowG c j * R ^ j)) :=
      nodeRows_parT_step_aux_regrade hc haφ hΛ0 hΛΛ1 hR (fun _ _ ↦ le_rfl)
        (nodeRows_mono hφ0 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hφ1' : NodeTimeRows (Icc a b) (fun t x ↦ pd 1 (φ t) x) jm ((mt + 2 * (K - (k + 1))) + 1)
        (fun j m t ↦ aφ t * Λ₁ ^ m * (rowG c j * R ^ j)) :=
      nodeRows_parT_step_aux_regrade hc haφ hΛ0 hΛΛ1 hR (fun _ _ ↦ le_rfl)
        (nodeRows_mono hφ1 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    have hr' : NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * gradSq (φ t) x)⁻¹) jm
        (mt + 2 * (K - (k + 1)))
        (fun j m t ↦ ρr t * Λ₁ ^ m * (rowG c j * R ^ j)) :=
      nodeRows_parT_step_aux_regrade hc hρr hΛ0 hΛΛ1 hR (fun _ _ ↦ le_rfl)
        (nodeRows_mono hr le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl)
    obtain ⟨hre, him⟩ := nodeRows_parT_step hab hc hΛ1 hR hN (fun t ↦ hsz k t) haφ hρr hAR
        hAI hφ0' hφ1' hr'
    have hshape : ∀ j m t, 6 * c ^ 6 * ρr t * parANodeSize c N Λ ag aφ ρr k t * Λ₁ *
        (Λ₁ + 9 * c ^ 6 * N * aφ t) * (4 * Λ₁) ^ m *
        (rowG c j * R ^ j) = parANodeSize c N Λ ag aφ ρr (k + 1) t * (2 * 4 ^ (k + 1) * Λ) ^ m *
          (rowG c j * R ^ j) := by
      intro j m t
      simp only [parANodeSize, hΛ1def]
      have : (4 : ℝ) * (2 * 4 ^ k * Λ) = 2 * 4 ^ (k + 1) * Λ := by rw [pow_succ]; ring
      rw [this]
    constructor
    · refine nodeRows_congr (nodeRows_mono hre le_rfl le_rfl fun j _ m _ t _ ↦
          le_of_eq (hshape j m t)) hρ
        fun t ht x hx ↦ ?_
      rw [(hrec t ht x hx k).2.2.1]
    · refine nodeRows_congr (nodeRows_mono him le_rfl le_rfl fun j _ m _ t _ ↦
          le_of_eq (hshape j m t)) hρ
        fun t ht x hx ↦ ?_
      rw [(hrec t ht x hx k).2.2.2]

/-- Node rows of `(N² |∇(l X)|²)⁻¹` from node rows of `∂ᵢX`, when `ax² ≤ |∇X(0)|²`: size
`(N² l² |∇X(0)|²)⁻¹` with rates `432 c¹⁸ 4 ^ mt Λx` and `18 c¹² L`. -/
theorem nodeRows_gradSqInv {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm mt : ℕ}
    {X : ℝ → R2 → ℝ} {l N L Λx : ℝ}
    {ax : ℝ → ℝ} (hl : 0 < l) (hN : 0 < N) (hL : 0 ≤ L) (hΛx : 1 ≤ Λx) (hax : ∀ t, 0 ≤ ax t)
    (hdX : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (X t) x) jm mt (fun j m t ↦
      ax t * Λx ^ m * (rowG c j * L ^ j)))
    (hnode : ∀ t ∈ Icc a b, ax t ^ 2 ≤ gradSq (X t) 0) (hpos : ∀ t ∈ Icc a b, 0 < gradSq (X t) 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hXd : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ,
      DifferentiableAt ℝ (X t) x)
    (hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, gradSq (X t) x ≠ 0) :
    NodeTimeRows (Icc a b) (fun t x ↦ (N ^ 2 * gradSq (fun y ↦ l * X t y) x)⁻¹) jm mt
      (fun j m t ↦ (N ^ 2 * l ^ 2 * gradSq (X t) 0)⁻¹ * (432 * c ^ 18 * 4 ^ mt * Λx) ^ m *
        (rowG c j * (18 * c ^ 12 * L) ^ j)) := by
  have hc1 : 1 ≤ c := by linarith
  have hΛ0 : 0 ≤ Λx := zero_le_one.trans hΛx
  have hpdφ : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ, ∀ i : Fin 2, pd i (fun y ↦ l * X t y) x =
      l * pd i (X t) x := by
    intro t ht x hx i
    unfold pd; rw [fderiv_const_mul (hXd t ht x hx)]; rfl
  have hsq : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (X t) x * pd i (X t) x) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (ax t * ax t)) * (2 * Λx) ^ m * (rowG c j * L ^ j)) := fun i ↦
    nodeRows_parT_step_aux_mul hab hc hax hax hΛ0 le_rfl hΛ0 le_rfl hL (hdX i) (hdX i)
  have hE : NodeTimeRows (Icc a b)
      (fun t x ↦ N ^ 2 * l ^ 2 * (pd 0 (X t) x * pd 0 (X t) x + pd 1 (X t) x * pd 1 (X t) x)) jm mt
      (fun j m t ↦ (6 * c ^ 6 * (N ^ 2 * l ^ 2 * ax t ^ 2)) * (2 * Λx) ^
        m * (rowG c j * L ^ j)) := by
    have h := nodeRows_const_mul hab (nodeRows_add hab (hsq 0) (hsq 1)) (N ^ 2 * l ^ 2)
    refine nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ N ^ 2 * l ^ 2)]; ring
  obtain ⟨ρ₀, hρ₀, hsm0⟩ := hE.1
  set ρ' := min ρ₀ ρ
  have hρ'0 : 0 < ρ' := lt_min hρ₀ hρ
  have hb0 : Metric.ball (0 : R2) ρ' ⊆ Metric.ball 0 ρ₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hb1 : Metric.ball (0 : R2) ρ' ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (min_le_right _ _)
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      N ^ 2 * l ^ 2 * (pd 0 (X z.1) z.2 * pd 0 (X z.1) z.2 + pd 1 (X z.1) z.2 * pd 1 (X z.1) z.2))
      (Icc a b ×ˢ Metric.ball 0 ρ') := hsm0.mono (Set.prod_mono le_rfl hb0)
  have hEeq : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ,
      N ^ 2 * gradSq (fun y ↦ l * X t y) x =
        N ^ 2 * l ^ 2 * (pd 0 (X t) x * pd 0 (X t) x + pd 1 (X t) x * pd 1 (X t) x) := by
    intro t ht x hx; unfold gradSq; rw [hpdφ t ht x hx 0, hpdφ t ht x hx 1]; ring
  have hEne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) ρ',
      N ^ 2 * l ^ 2 * (pd 0 (X t) x * pd 0 (X t) x + pd 1 (X t) x * pd 1 (X t) x) ≠ 0 := by
    intro t ht x hx
    have h := hne t ht x (hb1 hx)
    have : N ^ 2 * l ^ 2 * (pd 0 (X t) x * pd 0 (X t) x + pd 1 (X t) x * pd 1 (X t) x) =
        N ^ 2 * l ^ 2 * gradSq (X t) x := by
      unfold gradSq; ring
    rw [this]; exact mul_ne_zero (by positivity) h
  have hinv := nodeRows_inv_shp hab hc (δ := fun t ↦ N ^ 2 * l ^ 2 * gradSq (X t) 0)
    (d := fun t ↦ 6 * c ^ 6 * (N ^ 2 * l ^ 2 * ax t ^ 2)) (κ := 6 * c ^ 6) (Λ := 2 * Λx) (R := L)
    (by linarith) hL (by have : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1; linarith) hE hρ'0 hsm hEne
    (fun t ht ↦ ⟨mul_pos (by positivity) (hpos t ht), by
      have e : N ^ 2 * l ^ 2 * (pd 0 (X t) 0 * pd 0 (X t) 0 + pd 1 (X t) 0 * pd 1 (X t) 0) =
          N ^ 2 * l ^ 2 * gradSq (X t) 0 := by
        unfold gradSq; ring
      rw [e]; exact le_abs_self _⟩)
    (fun t ht ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hnode t ht) (by positivity)) (by positivity))
    (fun t ↦ by have := hax t; positivity) (fun t ↦ by
      have : 0 ≤ gradSq (X t) 0 := by unfold gradSq; positivity
      positivity)
  refine nodeRows_congr (nodeRows_mono hinv le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_) hρ
      fun t ht x hx ↦ ?_
  · have e1 : (36 * c ^ 12 * (6 * c ^ 6) * 4 ^ mt * (2 * Λx)) =
        432 * c ^ 18 * 4 ^ mt * Λx := by ring
    have e2 : (3 * c ^ 6 * (6 * c ^ 6) * L) = 18 * c ^ 12 * L := by ring
    simp only [e1, e2]
  · rw [hEeq t ht x hx]

/-- Node rows of the truncated amplitude `parAK`, the sum of the node rows of the `parA k`,
`k ≤ K`. -/
theorem nodeRows_parAK {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm mt K : ℕ} {Λ R N : ℝ}
    (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    (hN : 0 ≤ N) {g φ : ℝ → R2 → ℝ} {ag aφ ρr : ℝ → ℝ} (hag : ∀ t, 0 ≤ ag t) (haφ : ∀ t, 0 ≤ aφ t)
    (hρr : ∀ t, 0 ≤ ρr t)
    (hk : ∀ k ≤ K,
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).re) jm mt
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m * (rowG c j * R ^ j)) ∧
      NodeTimeRows (Icc a b) (fun t x ↦ (parA N (φ t) (g t) k x).im) jm mt
        (fun j m t ↦ parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m * (rowG c j * R ^ j))) :
    NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) K x).re) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), parANodeSize c N Λ ag aφ ρr k t) * (2 * 4 ^ K * Λ) ^
        m * (rowG c j * R ^ j)) ∧
    NodeTimeRows (Icc a b) (fun t x ↦ (parAK N (φ t) (g t) K x).im) jm mt
      (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), parANodeSize c N Λ ag aφ ρr k t) * (2 * 4 ^ K * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hsz := nodeRows_parA_aux_size_nonneg c hN hΛ0 hag haφ hρr
  have hmem : ∀ k ∈ Finset.range (K + 1), k ≤ K :=
    fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm : ∀ k ∈ Finset.range (K + 1), ∀ j m t,
      parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) ^ m * (rowG c j * R ^ j) ≤
        parANodeSize c N Λ ag aφ ρr k t * (2 * 4 ^ K * Λ) ^ m * (rowG c j * R ^ j) := by
    intro k hk j m t
    have h4 : (2 * 4 ^ k * Λ) ^ m ≤ (2 * 4 ^ K * Λ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by gcongr; exacts [by norm_num, hmem k hk]) m
    have hrow : 0 ≤ rowG c j * R ^ j := by unfold rowG; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (hsz k t)) hrow
  constructor
  · have hs := nodeRows_sum hab (Finset.range (K + 1)) (fun k hk' ↦ (hk k (hmem k hk')).1)
    refine nodeRows_mono (nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range (K + 1), (parA N (φ t) (g t) k x).re) = (parAK N (φ t) (g t) K x).re
      unfold parAK; rw [Complex.re_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k hk' j m t
  · have hs := nodeRows_sum hab (Finset.range (K + 1)) (fun k hk' ↦ (hk k (hmem k hk')).2)
    refine nodeRows_mono (nodeRows_sum_aux_congr hs fun t x ↦ ?_) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    · show (∑ k ∈ Finset.range (K + 1), (parA N (φ t) (g t) k x).im) = (parAK N (φ t) (g t) K x).im
      unfold parAK; rw [Complex.im_sum]
    · rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk' ↦ hterm k hk' j m t

/-- A node row bound is nonnegative wherever it is used. -/
theorem nodeRows_nonneg {J : Set ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows J g jm mt A) : ∀ j ≤ jm, ∀ m ≤ mt, ∀ t ∈ J, 0 ≤ A j m t := by
  intro j hj m hm t ht
  have h :=
    hg.2 (List.replicate m 0) (by simp only [Fin.isValue, List.length_replicate]; exact hm)
        j hj t ht
  rw [List.length_replicate] at h
  exact (abs_nonneg _).trans h

/-- The zero function has any nonnegative node row bound. -/
theorem nodeRows_zero_le (J : Set ℝ) {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hA : ∀ j ≤ jm, ∀ m ≤ mt, ∀ t ∈ J, 0 ≤ A j m t) :
      NodeTimeRows J (fun _ _ ↦ (0 : ℝ)) jm mt A := by
  exact nodeRows_mono (nodeRows_sum_aux_zero J jm mt) le_rfl le_rfl hA

/-- Node rows pass from `g` to the truncated coefficients `coef`. -/
theorem nodeRows_coef {J : Set ℝ} (P : Analysis.Pres) (l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows J (P.g l s) jm mt A) : NodeTimeRows J (P.coef l s) jm mt A := by
  by_cases h : l ≤ P.L
  · have : P.coef l s = P.g l s := by funext t x; simp [Analysis.Pres.coef, h]
    rw [this]; exact hg
  · have : P.coef l s = fun _ _ ↦ (0 : ℝ) := by funext t x; simp [Analysis.Pres.coef, h]
    rw [this]; exact nodeRows_zero_le J (nodeRows_nonneg hg)

/-- Node rows of a coefficient of a sum of presentations. -/
theorem nodeRows_presAdd {a b : ℝ} (hab : a < b) (P Q : Analysis.Pres) (l : ℕ)
    (s : Fin 2) {jm mt : ℕ}
    {A B : ℕ → ℕ → ℝ → ℝ} (hP : NodeTimeRows (Icc a b) (P.g l s) jm mt A)
    (hQ : NodeTimeRows (Icc a b) (Q.g l s) jm mt B) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.add P Q).g l s) jm mt
      (fun j m t ↦ A j m t + B j m t) := by
  exact nodeRows_add hab (nodeRows_coef P l s hP) (nodeRows_coef Q l s hQ)

/-- Node rows of a coefficient of the negation of a presentation. -/
theorem nodeRows_presNeg {a b : ℝ} (hab : a < b) (P : Analysis.Pres) (l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hP : NodeTimeRows (Icc a b) (P.g l s) jm mt A) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.neg P).g l s) jm mt A := by
  exact nodeRows_sum_aux_neg hab hP

/-- Node rows of a coefficient of `Ppos P`. -/
theorem nodeRows_Ppos {J : Set ℝ} (P : Analysis.Pres) (l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hP : NodeTimeRows J (P.g l s) jm mt A) :
      NodeTimeRows J ((Analysis.Pres.Ppos P).g l s) jm mt A := by
  by_cases h : l = 0
  · have : (Analysis.Pres.Ppos P).g l s = fun _ _ ↦ (0 : ℝ) := by
      funext t x; simp [Analysis.Pres.Ppos, h]
    rw [this]; exact nodeRows_zero_le J (nodeRows_nonneg hP)
  · have : (Analysis.Pres.Ppos P).g l s = P.g l s := by funext t x; simp [Analysis.Pres.Ppos, h]
    rw [this]; exact hP

/-- Node rows of a coefficient of `omToTrig P`, from those of both slots. -/
theorem nodeRows_omToTrig {a b : ℝ} (hab : a < b) (P : Analysis.Pres) (l : ℕ)
    (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (h0 : NodeTimeRows (Icc a b) (P.g l 0) jm mt A)
    (h1 : NodeTimeRows (Icc a b) (P.g l 1) jm mt A) :
    NodeTimeRows (Icc a b) ((omToTrig P).g l s) jm mt A := by
  by_cases h : s = 0
  · have : (omToTrig P).g l s = fun t x ↦ -P.g l 1 t x := by funext t x; simp [omToTrig, h]
    rw [this]; exact nodeRows_sum_aux_neg hab h1
  · have : (omToTrig P).g l s = P.g l 0 := by funext t x; simp [omToTrig, h]
    rw [this]; exact h0

/-- Node rows of a coefficient of `trigToOm Q`, from those of both slots. -/
theorem nodeRows_trigToOm {a b : ℝ} (hab : a < b) (Q : Analysis.Pres) (l : ℕ)
    (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (h0 : NodeTimeRows (Icc a b) (Q.g l 0) jm mt A)
    (h1 : NodeTimeRows (Icc a b) (Q.g l 1) jm mt A) :
    NodeTimeRows (Icc a b) ((trigToOm Q).g l s) jm mt A := by
  by_cases h : s = 0
  · have : (trigToOm Q).g l s = Q.g l 1 := by funext t x; simp [trigToOm, h]
    rw [this]; exact h1
  · have : (trigToOm Q).g l s = fun t x ↦ -Q.g l 0 t x := by funext t x; simp [trigToOm, h]
    rw [this]; exact nodeRows_sum_aux_neg hab h0

/-- Node rows of a coefficient of `presGradCoeff i P`, spending one space order. -/
theorem nodeRows_presGradCoeff {a b : ℝ} (hab : a < b) (i : Fin 2) (P : Analysis.Pres) (l : ℕ)
    (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hP : NodeTimeRows (Icc a b) (P.g l s) jm (mt + 1) A) :
    NodeTimeRows (Icc a b) ((presGradCoeff i P).g l s) jm mt (fun j m t ↦ A j (m + 1) t) := by
  exact nodeRows_pd hab hP i

/-- Node rows of `requad q f g s` from node rows of `f` and `g` with a common bound. -/
theorem nodeRows_requad {a b : ℝ} (hab : a < b) {f g : ℝ → R2 → ℝ} (q s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows (Icc a b) f jm mt A) (hg : NodeTimeRows (Icc a b) g jm mt A) :
    NodeTimeRows (Icc a b) (fun t x ↦ requad q (f t x) (g t x) s) jm mt A := by
  by_cases hq : q = 0
  · by_cases hs : s = 0
    · have : (fun t x ↦ requad q (f t x) (g t x) s) = f := by funext t x; simp [requad, hq, hs]
      rw [this]; exact hf
    · have : (fun t x ↦ requad q (f t x) (g t x) s) = g := by funext t x; simp [requad, hq, hs]
      rw [this]; exact hg
  · by_cases hs : s = 0
    · have : (fun t x ↦ requad q (f t x) (g t x) s) = fun t x ↦
          -g t x := by funext t x; simp [requad, hq, hs]
      rw [this]; exact nodeRows_sum_aux_neg hab hg
    · have : (fun t x ↦ requad q (f t x) (g t x) s) = f := by funext t x; simp [requad, hq, hs]
      rw [this]; exact hf

/-- Node rows of the temperature coefficients of a finite sum of `Pres2`. -/
theorem nodeRows_pres2Sum_th {a b : ℝ} (hab : a < b) (Z : ℕ → Pres2) (l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℕ → ℝ → ℝ} (hZ : ∀ i, NodeTimeRows (Icc a b) ((Z i).th.g l s) jm mt (A i)) :
    ∀ n, NodeTimeRows (Icc a b) ((Pres2.sum Z n).th.g l s) jm mt (fun j m t ↦
      ∑ i ∈ Finset.range n, A i j m t)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact nodeRows_sum_aux_zero _ jm mt
  | n + 1 => by
    have h := nodeRows_presAdd hab (Pres2.sum Z n).th (Z n).th l s
        (nodeRows_pres2Sum_th hab Z l s hZ n) (hZ n)
    refine nodeRows_sum_aux_congr (nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ ?_) fun t x ↦ rfl
    rw [Finset.sum_range_succ]

/-- Node rows of the vorticity coefficients of a finite sum of `Pres2`. -/
theorem nodeRows_pres2Sum {a b : ℝ} (hab : a < b) (Z : ℕ → Pres2) (l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℕ → ℝ → ℝ} (hZ : ∀ i, NodeTimeRows (Icc a b) ((Z i).om.g l s) jm mt (A i)) :
    ∀ n, NodeTimeRows (Icc a b) ((Pres2.sum Z n).om.g l s) jm mt (fun j m t ↦
      ∑ i ∈ Finset.range n, A i j m t)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact nodeRows_sum_aux_zero _ jm mt
  | n + 1 => by
    have h := nodeRows_presAdd hab (Pres2.sum Z n).om (Z n).om l s
        (nodeRows_pres2Sum hab Z l s hZ n) (hZ n)
    refine nodeRows_sum_aux_congr (nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ ?_) fun t x ↦ rfl
    rw [Finset.sum_range_succ]

/-- Node rows of a product in the shape `a Λ ^ m rowG c j R ^ j`. -/
theorem nodeRows_shp_mul {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {f g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {af ag : ℝ → ℝ} (haf : ∀ t, 0 ≤ af t) (hag : ∀ t, 0 ≤ ag t) {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ)
    (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hf : NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hg : NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ ag t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) (fun t x ↦ f t x * g t x) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (af t * ag t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
  refine nodeRows_mono (nodeRows_mul hab hf hg) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
  refine (nodeConv_shp hc m hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' af ag haf hag j t).trans
      (le_of_eq ?_)
  rw [mul_pow]; ring

/-- Regrading node rows in the shape `a Λ ^ m rowG c j R ^ j` to larger parameters. -/
theorem nodeRows_shp_regrade {a b : ℝ} {c : ℝ} (hc : 2 ≤ c) {f : ℝ → R2 → ℝ} {jm mt : ℕ}
    {af af' : ℝ → ℝ}
    (haf : ∀ t, 0 ≤ af t) (haf' : ∀ t ∈ Icc a b, af t ≤ af' t) {Λ₁ Λ R₁ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hf : NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af t * Λ₁ ^ m * (rowG c j * R₁ ^ j))) :
    NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af' t * Λ ^ m * (rowG c j * R ^ j)) := by
  refine nodeRows_mono hf le_rfl le_rfl fun j _ m _ t ht ↦ ?_
  have hrow : 0 ≤ rowG c j := by unfold rowG; positivity
  have h1 : af t * Λ₁ ^ m ≤ af' t * Λ ^ m :=
    mul_le_mul (haf' t ht) (pow_le_pow_left₀ hΛ1 hΛ1' m) (pow_nonneg hΛ1 m)
      ((haf t).trans (haf' t ht))
  have h2 : rowG c j * R₁ ^ j ≤ rowG c j * R ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR1 hR1' j) hrow
  exact mul_le_mul h1 h2 (by positivity)
      (mul_nonneg ((haf t).trans (haf' t ht)) (pow_nonneg (hΛ1.trans hΛ1') m))

/-- The value at the node `g t 0`, as a function of `(t, x)`, has node rows `A j 0` in order 0 and
zero above. -/
theorem nodeRows_nodeValue {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows (Icc a b) g jm mt A) (mt' : ℕ) :
    NodeTimeRows (Icc a b) (fun t _ ↦ g t 0) jm mt' (fun j m t ↦ if m = 0 then A j 0 t else 0) := by
  have hsm : ContDiffOn ℝ ∞ (fun s ↦ g s 0) (Icc a b) := by
    simpa [iteratedPartialDeriv_word] using nodeRows_smooth hab hg []
  refine ⟨⟨1, one_pos, ?_⟩, fun w hw j' hj' t ht ↦ ?_⟩
  · exact hsm.comp contDiffOn_fst fun z hz ↦ hz.1
  · cases w with
    | nil =>
      simp only [List.length_nil, ite_true, iteratedPartialDeriv_word]
      have h := hg.2 [] (by simp) j' hj' t ht
      simpa [iteratedPartialDeriv_word] using h
    | cons i w =>
      have hz : (fun s ↦ iteratedPartialDeriv (i :: w) (fun _ : R2 ↦ g s 0) 0) =
          fun _ ↦ (0 : ℝ) := by
        funext s; rw [Evolution.cnormOn_const_le_aux (g s 0) i w]
      rw [hz, iteratedDerivWithin_const]
      simp

/-- Node rows of a coefficient of `fa P` from node rows of `fa` and of the coefficient. -/
theorem nodeRows_smulFun {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (fa : ℝ → R2 → ℝ)
    (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    {jm mt : ℕ} {af aP : ℝ → ℝ} (haf : ∀ t, 0 ≤ af t) (haP : ∀ t, 0 ≤ aP t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂)
    (hR2' : R₂ ≤ R)
    (hfa : NodeTimeRows (Icc a b) fa jm mt (fun j m t ↦ af t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hP : NodeTimeRows (Icc a b) (P.g l s) jm mt (fun j m t ↦
      aP t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.smulFun fa P).g l s) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (af t * aP t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
  exact nodeRows_shp_mul hab hc haf haP hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' hfa hP

/-- Node rows of a coefficient of `presGrad X N i P`, from node rows of both slots of `P` and of
`∂ᵢX`. -/
theorem nodeRows_presGrad {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (X : ℝ → R2 → ℝ) {N : ℝ}
    (hN : 0 ≤ N) (i : Fin 2)
    (P : Analysis.Pres) (l : ℕ) (s : Fin 2) {jm mt : ℕ} {aP aX : ℝ → ℝ} (haP : ∀ t, 0 ≤ aP t)
    (haX : ∀ t, 0 ≤ aX t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hP0 : NodeTimeRows (Icc a b) (P.g l 0) jm (mt + 1) (fun j m t ↦
      aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hP1 : NodeTimeRows (Icc a b) (P.g l 1) jm (mt + 1) (fun j m t ↦
      aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hX : NodeTimeRows (Icc a b) (fun t x ↦ pd i (X t) x) jm mt (fun j m t ↦
      aX t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) ((presGrad X N i P).g l s) jm mt
      (fun j m t ↦ (aP t * (Λ₁ + 3 * c ^ 6 * N * l * aX t)) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have h2Λ : Λ ≤ 2 * Λ := by linarith
  have hpd : ∀ q : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (P.g l q t) x) jm mt
      (fun j m t ↦ (aP t * Λ₁) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
    intro q
    have hq : NodeTimeRows (Icc a b) (P.g l q) jm (mt + 1) (fun j m t ↦
        aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)) := by
      fin_cases q
      · exact hP0
      · exact hP1
    have h1 := nodeRows_pd hab hq i
    have h2 : NodeTimeRows (Icc a b) (fun t x ↦ pd i (P.g l q t) x) jm mt
        (fun j m t ↦ (aP t * Λ₁) * Λ₁ ^ m * (rowG c j * R₁ ^ j)) :=
      nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
    exact nodeRows_shp_regrade hc (fun t ↦ mul_nonneg (haP t) hΛ1) (fun t _ ↦ le_rfl) hΛ1
        (hΛ1'.trans h2Λ) hR1 hR1' h2
  have hph : ∀ q : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦
      P.g l q t x * (N * l * pd i (X t) x)) jm mt
      (fun j m t ↦ (3 * c ^ 6 * N * l * (aP t * aX t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
    intro q
    have hq : NodeTimeRows (Icc a b) (P.g l q) jm mt (fun j m t ↦
        aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)) := by
      fin_cases q
      · exact nodeRows_mono hP0 le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl
      · exact nodeRows_mono hP1 le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl
    have hX' := nodeRows_const_mul hab hX (N * l)
    have hX'' : NodeTimeRows (Icc a b) (fun t x ↦ N * l * pd i (X t) x) jm mt
        (fun j m t ↦ (N * l * aX t) * Λ₂ ^ m * (rowG c j * R₂ ^ j)) := by
      refine nodeRows_mono hX' le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ N * l)]; ring
    have h := nodeRows_shp_mul hab hc haP (fun t ↦ by have := haX t; positivity) hΛ1 hΛ1' hΛ2 hΛ2'
        hR1 hR1' hR2 hR2' hq hX''
    exact nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
  by_cases hs : s = 0
  · have hfun : (presGrad X N i P).g l s = fun t x ↦
        pd i (P.g l 0 t) x - P.g l 1 t x * (N * l * pd i (X t) x) := by
      funext t x; simp [presGrad, hs]
    rw [hfun]
    refine nodeRows_mono (nodeRows_sum_aux_sub hab (hpd 0) (hph 1)) le_rfl le_rfl fun j _ m _ t _ ↦
        le_of_eq ?_
    ring
  · have hfun : (presGrad X N i P).g l s = fun t x ↦
        pd i (P.g l 1 t) x + P.g l 0 t x * (N * l * pd i (X t) x) := by
      funext t x; simp [presGrad, hs]
    rw [hfun]
    refine nodeRows_mono (nodeRows_add hab (hpd 1) (hph 0)) le_rfl le_rfl fun j _ m _ t _ ↦
        le_of_eq ?_
    ring

/-- Node rows of `if P then g else 0`. -/
private theorem nodeRows_ite {J : Set ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hg : NodeTimeRows J g jm mt A)
    (P : Prop) [Decidable P] : NodeTimeRows J (fun t x ↦ if P then g t x else 0) jm mt A := by
  by_cases h : P
  · simp only [h, ite_true]; exact hg
  · simp only [h, ite_false]; exact nodeRows_zero_le J (nodeRows_nonneg hg)

/-- Node rows of a finite sum with a common bound: `card s` times it. -/
theorem nodeRows_sum_const {a b : ℝ} (hab : a < b) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hf : ∀ k ∈ s, NodeTimeRows (Icc a b) (f k) jm mt A) :
    NodeTimeRows (Icc a b) (fun t x ↦ ∑ k ∈ s, f k t x) jm mt (fun j m t ↦
      (s.card : ℝ) * A j m t) := by
  refine nodeRows_mono (nodeRows_sum hab s hf) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Node rows of a coefficient of the product of two presentations, from node rows of all their
coefficients. -/
theorem nodeRows_presMul {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (P Q : Analysis.Pres) (l : ℕ)
    (s : Fin 2) {jm mt : ℕ}
    {aP aQ : ℝ → ℝ} (haP : ∀ t, 0 ≤ aP t) (haQ : ∀ t, 0 ≤ aQ t) {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ)
    (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hP : ∀ (l₁ : ℕ) (q : Fin 2), NodeTimeRows (Icc a b) (P.g l₁ q) jm mt (fun j m t ↦
      aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hQ : ∀ (l₂ : ℕ) (q : Fin 2), NodeTimeRows (Icc a b) (Q.g l₂ q) jm mt (fun j m t ↦
      aQ t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.mul P Q).g l s) jm mt
      (fun j m t ↦ (2 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (3 * c ^ 6 * (aP t * aQ t))) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have hprod : ∀ (l₁ l₂ : ℕ) (q q' : Fin 2),
      NodeTimeRows (Icc a b) (fun t x ↦ P.g l₁ q t x * Q.g l₂ q' t x) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) :=
    fun l₁ l₂ q q' ↦ nodeRows_shp_mul hab hc haP haQ hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2'
      (hP l₁ q) (hQ l₂ q')
  have hK0 : ∀ j m t, 0 ≤ (3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j) := by
    intro j m t
    have := haP t; have := haQ t; have : 0 ≤ Λ := hΛ1.trans hΛ1'; have : 0 ≤ R := hR1.trans hR1'
    unfold rowG; positivity
  have hhalf : ∀ (l₁ l₂ : ℕ) (q₁ q₁' q₂ q₂' : Fin 2) (σ κ : ℝ), |σ| ≤ 1 → |κ| ≤ 1 →
      NodeTimeRows (Icc a b)
        (fun t x ↦
          κ * (P.g l₁ q₁ t x * Q.g l₂ q₁' t x + σ * (P.g l₁ q₂ t x * Q.g l₂ q₂' t x)) / 2) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
    intro l₁ l₂ q₁ q₁' q₂ q₂' σ κ hσ hκ
    have h1 := hprod l₁ l₂ q₁ q₁'
    have h2 := nodeRows_const_mul hab (hprod l₁ l₂ q₂ q₂') σ
    have h3 := nodeRows_const_mul hab (nodeRows_add hab h1 h2) (κ / 2)
    refine nodeRows_mono (nodeRows_sum_aux_congr h3 fun t x ↦ by ring) le_rfl le_rfl
        fun j _ m _ t _ ↦ ?_
    have hK := hK0 j m t
    have hκ2 : |κ / 2| ≤ 1 / 2 := by rw [abs_div, abs_two]; linarith
    calc |κ / 2| * ((3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j) +
          |σ| * ((3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)))
        ≤ (1 / 2) * ((3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j) +
          1 * ((3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j))) := by
          refine mul_le_mul hκ2 (by gcongr) (by positivity) (by norm_num)
      _ = (3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j) := by ring
  have hterm : ∀ (l₁ l₂ : ℕ), NodeTimeRows (Icc a b)
      (fun t x ↦
        (if s = 0 then
          ((if l₁ + l₂ =
              l then (P.g l₁ 0 t x * Q.g l₂ 1 t x + P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
           (if ((l₁ : ℤ) - l₂).natAbs = l then
              (((l₁ : ℤ) - l₂).sign : ℝ) *
                  (P.g l₁ 0 t x * Q.g l₂ 1 t x - P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2
            else 0))
        else
          ((if l₁ + l₂ =
              l then (P.g l₁ 1 t x * Q.g l₂ 1 t x - P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
           (if ((l₁ : ℤ) - l₂).natAbs = l then
              (P.g l₁ 1 t x * Q.g l₂ 1 t x + P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0)))) jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j) +
        (3 * c ^ 6 * (aP t * aQ t)) * (2 * Λ) ^ m * (rowG c j * R ^ j)) := by
    intro l₁ l₂
    have hsg := abs_int_sign_le_one ((l₁ : ℤ) - l₂)
    by_cases hs : s = 0
    · simp only [hs, ite_true]
      refine nodeRows_add hab (nodeRows_ite ?_ _) (nodeRows_ite ?_ _)
      · exact nodeRows_sum_aux_congr (hhalf l₁ l₂ 0 1 1 0 1 1 (by simp) (by simp)) fun t x ↦ by ring
      · exact nodeRows_sum_aux_congr (hhalf l₁ l₂ 0 1 1 0 (-1) _ (by simp) hsg) fun t x ↦ by ring
    · simp only [hs, ite_false]
      refine nodeRows_add hab (nodeRows_ite ?_ _) (nodeRows_ite ?_ _)
      · exact nodeRows_sum_aux_congr (hhalf l₁ l₂ 1 1 0 0 (-1) 1 (by simp) (by simp))
            fun t x ↦ by ring
      · exact nodeRows_sum_aux_congr (hhalf l₁ l₂ 1 1 0 0 1 1 (by simp) (by simp)) fun t x ↦ by ring
  have hin : ∀ l₁ : ℕ, NodeTimeRows (Icc a b) (fun t x ↦
      ∑ l₂ ∈ Finset.range (Q.L + 1), _) jm mt _ :=
    fun l₁ ↦ nodeRows_sum_const hab (Finset.range (Q.L + 1)) fun l₂ _ ↦ hterm l₁ l₂
  have hout := nodeRows_sum_const hab (Finset.range (P.L + 1)) fun l₁ _ ↦ hin l₁
  have hfun : (Analysis.Pres.mul P Q).g l s = fun t x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
      ∑ l₂ ∈ Finset.range (Q.L + 1),
      (if s = 0 then
          ((if l₁ + l₂ =
              l then (P.g l₁ 0 t x * Q.g l₂ 1 t x + P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
           (if ((l₁ : ℤ) - l₂).natAbs = l then
              (((l₁ : ℤ) - l₂).sign : ℝ) *
                  (P.g l₁ 0 t x * Q.g l₂ 1 t x - P.g l₁ 1 t x * Q.g l₂ 0 t x) / 2
            else 0))
        else
          ((if l₁ + l₂ =
              l then (P.g l₁ 1 t x * Q.g l₂ 1 t x - P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
           (if ((l₁ : ℤ) - l₂).natAbs = l then
              (P.g l₁ 1 t x * Q.g l₂ 1 t x + P.g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0))) := rfl
  rw [hfun]
  refine nodeRows_mono hout le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
  ring

end Layer
end BoussinesqBlowup
