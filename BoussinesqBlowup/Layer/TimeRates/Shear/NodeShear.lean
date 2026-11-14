/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Strain
import BoussinesqBlowup.Layer.TimeRates.Core.Propagator

public import BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear.CrossTerm

/-!
# Time rows of the node part of the shear

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `shearDecomp_node_rows_aux_sum`: A finite sum of smooth curves in a normed space is smooth on `[a,
  b]`, and its derivatives there are the sums of their derivatives.
* `shearDecomp_node_rows_aux_smul_const`: A curve `c(x) V` with a smooth scalar `c` and a fixed
  vector `V` is smooth, and its derivatives are the derivatives of `c` times `V`.
* `shearDecomp_node_rows_aux_clm`: Time rows of a family of linear maps from its entries.
* `shearDecomp_node_rows_aux_tfam`: A function of time with time rows `P t rowG c j R ^ j` has node
  rows `P t 1 ^ m rowG c j R ^ j` as a field constant in space.
* `shearDecomp_node_rows_aux_jet`: Node rows pass to jets at the origin: if `g` has node rows `P Λ ^
  m rowG c j R ^ j`, then for `|w| ≤ mt` the function of time `∂_w g(t)(0)` has node rows `P Λ ^ |w|
  rowG c j R ^ j`.
* `shearDecomp_node_rows_aux_congr`: Node rows pass to a family that agrees with the given one at
  every time of `J`.
* `shearDecomp_node_rows_aux_phiL`: The phase `l X` of harmonic `l` has partial derivatives `l ∂_d
  X` and squared gradient `l² |∇X|²`.
* `shearDecomp_node_rows_aux_regrade`: Node rows of the form `af t Λ₁ ^ m rowG c₁ j R₁ ^ j` give
  node rows with every larger `af'`, `Λ`, `c` and `R`, for `2 ≤ c₁ ≤ c`.
* `shearDecomp_node_rows_aux_pdC`: At the origin, the partial derivatives of first and second order
  of the real and imaginary parts of a complex function smooth near the origin are those of the
  function.
* `shearDecomp_node_rows_aux_H`: Node rows of one entry of the node part of the shear.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A finite sum of smooth curves in a normed space is smooth on `[a, b]`, and its derivatives there
are the sums of their derivatives. -/
theorem shearDecomp_node_rows_aux_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) (Icc a b)) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑ k ∈ s, f k x) (Icc a b) ∧
    iteratedDerivWithin n (fun x ↦ ∑ k ∈ s, f k x) (Icc a b) t = ∑ k ∈ s,
      iteratedDerivWithin n (f k) (Icc a b) t := by
  classical
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, ?_⟩
    simp only [Finset.sum_empty]
    rw [iteratedDerivWithin_const]; split_ifs <;> rfl
  | insert k s hk ih =>
    have hfk : ContDiffOn ℝ ∞ (f k) (Icc a b) := hf k (Finset.mem_insert_self _ _)
    obtain ⟨hsm, heq⟩ := ih (fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk'))
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert hk] using hfk.add hsm
    · simp only [Finset.sum_insert hk]
      rw [← heq]
      have h1 : ContDiffWithinAt ℝ (n : ℕ) (f k) (Icc a b) t :=
        (hfk t ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ (n : ℕ) (fun x ↦ ∑ k ∈ s, f k x) (Icc a b) t :=
        (hsm t ht).of_le (by exact_mod_cast le_top)
      exact iteratedDerivWithin_fun_add ht hU h1 h2

/-- A curve `c(x) V` with a smooth scalar `c` and a fixed vector `V` is smooth, and its derivatives
are the derivatives of `c` times `V`. -/
theorem shearDecomp_node_rows_aux_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    (c : ℝ → ℝ) (hc : ContDiffOn ℝ ∞ c (Icc a b)) (V : E) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun x ↦ c x • V) (Icc a b) ∧
    iteratedDerivWithin n (fun x ↦ c x • V) (Icc a b) t =
      (iteratedDerivWithin n c (Icc a b) t) • V := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hc.smul contDiffOn_const, ?_⟩
  have hcn : ContDiffWithinAt ℝ (n : ℕ) c (Icc a b) t := (hc t ht).of_le (by exact_mod_cast le_top)
  have h := ContinuousLinearMap.iteratedFDerivWithin_comp_left
      ((ContinuousLinearMap.id ℝ ℝ).smulRight V) hcn hU ht le_rfl
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  have hfun : (fun x ↦ c x • V) = ((ContinuousLinearMap.id ℝ ℝ).smulRight V) ∘ c := by rfl
  rw [hfun, h]
  simp

/-- The elementary map `v ↦ ⟨e_b', v⟩ (e_a')^⊥` has norm at most one and sends `e_b''` to `(e_a')^⊥`
if `b'' = b'` and to zero otherwise. -/
private theorem shearDecomp_node_rows_aux_elem (a' b' : Fin 2) :
    ‖(ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)‖ ≤ 1 ∧
    ∀ b'' : Fin 2, (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)
      (e b'') =
      (if b'' = b' then (1 : ℝ) else 0) • perp (e a') := by
  have hin : ∀ (i : Fin 2) (v : R2), inner ℝ (e i) v = v i := by
    intro i v; simp [e, EuclideanSpace.inner_single_left]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ ?_), fun b'' ↦ ?_⟩
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hin, norm_smul,
        Tower.frame2D_facts_aux_norm_perp,
      one_mul]
    have h1 : ‖(e a' : R2)‖ = 1 := by simp [e]
    rw [h1, mul_one, Real.norm_eq_abs]
    have hs : v b' ^ 2 ≤ ∑ i : Fin 2, v i ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 2 ↦ v i ^ 2) (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ b')
    have h2 : ‖v‖ ^ 2 = ∑ i : Fin 2, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [← h2, ← sq_abs] at hs
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 hs
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hin]
    simp [e, eq_comm]

/-- A linear map of the plane whose columns are `F e_b' = (∑_a' H a' b' e_a')^⊥` is the combination
`∑ H a' b'` of the elementary maps `v ↦ ⟨e_b', v⟩ (e_a')^⊥`. -/
private theorem shearDecomp_node_rows_aux_cols (F : R2 →L[ℝ] R2) (H : Fin 2 → Fin 2 → ℝ)
    (hF : ∀ b' : Fin 2, F (e b') = perp (∑ a' : Fin 2, H a' b' • e a')) :
    F = ∑ a' : Fin 2, ∑ b' : Fin 2,
      H a' b' • (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2) := by
  have hperp_lin : ∀ (u v : R2) (c d : ℝ), perp (c • u + d • v) = c • perp u + d • perp v := by
    intro u v c d; ext i; fin_cases i <;> simp [perp, e]; ring
  apply ContinuousLinearMap.ext
  intro v
  rw [eq_smul_e_add_smul_e v, map_add, map_smul, map_smul, hF 0, hF 1]
  simp only [Fin.sum_univ_two, add_apply, smul_apply, map_add, map_smul,
    (shearDecomp_node_rows_aux_elem _ _).2, hperp_lin]
  simp only [Fin.isValue, ↓reduceIte, one_smul, zero_smul, smul_zero, add_zero, zero_add,
      Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, one_ne_zero]

/-- Time rows of a family of linear maps from its entries. If the columns of `F s` are
`(∑_a' H a' b' s e_a')^⊥` with smooth entries whose `j`-th time derivatives are at most `M j t`,
then `F` is smooth on `[a, b]` and `‖∂ₜ^j F‖ ≤ 4 M j t`. -/
theorem shearDecomp_node_rows_aux_clm {a b : ℝ} (hab : a < b) (F : ℝ → (R2 →L[ℝ] R2))
    (H : Fin 2 → Fin 2 → ℝ → ℝ)
    (hF : ∀ s ∈ Icc a b, ∀ b' : Fin 2, F s (e b') = perp (∑ a' : Fin 2, H a' b' s • e a'))
    (hH : ∀ a' b', ContDiffOn ℝ ∞ (H a' b') (Icc a b)) (jm : ℕ) (M : ℕ → ℝ → ℝ)
    (hM : ∀ a' b', ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (H a' b') (Icc a b) t| ≤ M j t) :
    ContDiffOn ℝ ∞ F (Icc a b) ∧ ∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j F (Icc a b) t‖ ≤
      4 * M j t := by
  have hFeq : EqOn F (fun s ↦ ∑ a' : Fin 2, ∑ b' : Fin 2,
      H a' b' s • (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2))
        (Icc a b) :=
    fun s hs ↦ shearDecomp_node_rows_aux_cols (F s) (fun a' b' ↦ H a' b' s) (hF s hs)
  have hterm : ∀ a' b', ContDiffOn ℝ ∞ (fun s ↦ H a' b' s •
      (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)) (Icc a b) :=
    fun a' b' ↦ (hH a' b').smul contDiffOn_const
  have hinner : ∀ a', ContDiffOn ℝ ∞ (fun s ↦ ∑ b' : Fin 2, H a' b' s •
      (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)) (Icc a b) :=
    fun a' ↦
      (shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun b' _ ↦ hterm a' b') 0 a
        (left_mem_Icc.2 hab.le)).1
  have hsm : ContDiffOn ℝ ∞ (fun s ↦ ∑ a' : Fin 2, ∑ b' : Fin 2,
      H a' b' s • (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2))
        (Icc a b) :=
    (shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun a' _ ↦ hinner a') 0 a
      (left_mem_Icc.2 hab.le)).1
  refine ⟨hsm.congr hFeq, fun j hj t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hFeq ht,
      (shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun a' _ ↦ hinner a') j t ht).2]
  have hin2 : ∀ a', iteratedDerivWithin j (fun s ↦ ∑ b' : Fin 2, H a' b' s •
      (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)) (Icc a b) t =
      ∑ b' : Fin 2, iteratedDerivWithin j (H a' b') (Icc a b) t •
        (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2) := by
    intro a'
    rw [(shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun b' _ ↦ hterm a' b') j t ht).2]
    exact Finset.sum_congr rfl (fun b' _ ↦
        (shearDecomp_node_rows_aux_smul_const hab _ (hH a' b') _ j t ht).2)
  simp only [hin2]
  calc ‖∑ a' : Fin 2, ∑ b' : Fin 2, iteratedDerivWithin j (H a' b') (Icc a b) t •
        (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)‖
      ≤ ∑ a' : Fin 2, ∑ b' : Fin 2, ‖iteratedDerivWithin j (H a' b') (Icc a b) t •
        (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, M j t := by
        refine Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun b' _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hM a' b' j hj t ht) (shearDecomp_node_rows_aux_elem a' b').1
            (norm_nonneg _)
          ((abs_nonneg _).trans (hM a' b' j hj t ht))).trans (by rw [mul_one])
    _ = 4 * M j t := by simp; ring

/-- A function of time with time rows `P t rowG c j R ^ j` has node rows `P t 1 ^ m rowG c j R ^ j`
as a field constant in space. -/
theorem shearDecomp_node_rows_aux_tfam {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc a b))
    {jm : ℕ} {P : ℝ → ℝ}
    {c R : ℝ} (hP : ∀ t, 0 ≤ P t) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hrow : ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j f (Icc a b) t| ≤
      P t * (rowG c j * R ^ j)) :
    NodeTimeRows (Icc a b) (fun t _ ↦ f t) jm 0 (fun j m t ↦
      P t * (1 : ℝ) ^ m * (rowG c j * R ^ j)) := by
  refine xiShear_timeRows_aux_time hf (fun j hj t ht ↦ ?_) (fun j m t ↦ ?_) 0
  · rw [one_pow, mul_one]; exact hrow j hj t ht
  · have : 0 ≤ rowG c j := by unfold rowG; positivity
    have := hP t
    positivity

/-- Node rows pass to jets at the origin: if `g` has node rows `P Λ ^ m rowG c j R ^ j`, then for
`|w| ≤ mt` the function of time `∂_w g(t)(0)` has node rows `P Λ ^ |w| rowG c j R ^ j`. -/
theorem shearDecomp_node_rows_aux_jet {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {P : ℝ → ℝ} {c Λ R : ℝ}
    (hP : ∀ t, 0 ≤ P t) (hc : 0 ≤ c) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (hg : NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ P t * Λ ^ m * (rowG c j * R ^ j)))
    (w : List (Fin 2)) (hw : w.length ≤ mt) :
    NodeTimeRows (Icc a b) (fun t _ ↦ iteratedPartialDeriv w (g t) 0) jm 0
      (fun j m t ↦ (P t * Λ ^ w.length) * (1 : ℝ) ^ m * (rowG c j * R ^ j)) := by
  refine shearDecomp_node_rows_aux_tfam (nodeRows_smooth hab hg w) (fun t ↦ by
    have := hP t; positivity) hc hR ?_
  intro j hj t ht
  have h := hg.2 w hw j hj t ht
  calc |iteratedDerivWithin j (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a b) t| ≤
        P t * Λ ^ w.length * (rowG c j * R ^ j) := h
    _ = _ := by ring

/-- Node rows pass to a family that agrees with the given one at every time of `J`. -/
theorem shearDecomp_node_rows_aux_congr {a b : ℝ} {f g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows (Icc a b) f jm mt A) (hfg : ∀ t ∈ Icc a b, ∀ x, f t x = g t x) :
    NodeTimeRows (Icc a b) g jm mt A := by
  obtain ⟨⟨ρ, hρ, hj⟩, hrows⟩ := hf
  refine ⟨⟨ρ, hρ, hj.congr fun z hz ↦ (hfg z.1 hz.1 z.2).symm⟩, fun w hw j' hj' t ht ↦ ?_⟩
  have hfun : ∀ s ∈ Icc a b, iteratedPartialDeriv w (g s) 0 = iteratedPartialDeriv w (f s) 0 := by
    intro s hs
    have : g s = f s := funext fun x ↦ (hfg s hs x).symm
    rw [this]
  rw [iteratedDerivWithin_congr (f := fun s ↦ iteratedPartialDeriv w (g s) 0) hfun ht]
  exact hrows w hw j' hj' t ht

/-- The phase `l X` of harmonic `l` has partial derivatives `l ∂_d X` and squared gradient
`l² |∇X|²`. -/
theorem shearDecomp_node_rows_aux_phiL (l : ℕ) (X : R2 → ℝ) (hX : ContDiff ℝ ∞ X)
    (d : Fin 2) (x : R2) :
    pd d (phiL l X) x = (l : ℝ) * pd d X x ∧ gradSq (phiL l X) x = (l : ℝ) ^ 2 * gradSq X x := by
  have hpd : ∀ d' : Fin 2, pd d' (phiL l X) x = (l : ℝ) * pd d' X x := by
    intro d'
    unfold pd phiL
    rw [fderiv_const_mul ((hX.differentiable (by simp)) x)]
    rfl
  refine ⟨hpd d, ?_⟩
  unfold gradSq
  rw [hpd 0, hpd 1]; ring

/-- Node rows of the form `af t Λ₁ ^ m rowG c₁ j R₁ ^ j` give node rows with every larger `af'`,
`Λ`, `c` and `R`, for `2 ≤ c₁ ≤ c`. -/
theorem shearDecomp_node_rows_aux_regrade {a b : ℝ} {c₁ c : ℝ} (hc₁ : 2 ≤ c₁) (hc : c₁ ≤ c)
    {f : ℝ → R2 → ℝ} {jm mt : ℕ}
    {af af' : ℝ → ℝ} (haf : ∀ t, 0 ≤ af t) (haf' : ∀ t ∈ Icc a b, af t ≤ af' t) {Λ₁ Λ R₁ R : ℝ}
    (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hf : NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af t * Λ₁ ^ m * (rowG c₁ j * R₁ ^ j))) :
    NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af' t * Λ ^ m * (rowG c j * R ^ j)) := by
  have h1 := nodeRows_shp_regrade hc₁ haf haf' hΛ1 hΛ1' hR1 hR1' hf
  refine nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
  have hrow := timeRows_solOp_aux_rowG_mono (by linarith : (1 : ℝ) ≤ c₁) hc j
  have h0 : 0 ≤ af' t * Λ ^ m :=
    mul_nonneg ((haf t).trans (haf' t ht)) (pow_nonneg (hΛ1.trans hΛ1') m)
  have hR0 : 0 ≤ R ^ j := pow_nonneg (hR1.trans hR1') j
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow hR0) h0

/-- At the origin, the partial derivatives of first and second order of the real and imaginary parts
of a complex function smooth near the origin are those of the function. -/
theorem shearDecomp_node_rows_aux_pdC {S : Set R2} (hS : IsOpen S) (h0 : (0 : R2) ∈ S) {F : R2 → ℂ}
    (hF : ContDiffOn ℝ ∞ F S) (a b : Fin 2) :
    (pdC a (pdC b F) 0).re = iteratedPartialDeriv [a, b] (fun x ↦ (F x).re) 0 ∧
    (pdC a (pdC b F) 0).im = iteratedPartialDeriv [a, b] (fun x ↦ (F x).im) 0 ∧
    (pdC a F 0).re = iteratedPartialDeriv [a] (fun x ↦ (F x).re) 0 ∧
    (pdC a F 0).im = iteratedPartialDeriv [a] (fun x ↦ (F x).im) 0 := by
  obtain ⟨h1, h2⟩ := parA_node_recursion_aux_re_pdC2 hS hF a b h0
  have hd : DifferentiableAt ℝ F 0 :=
    (hF.differentiableOn (by simp) 0 h0).differentiableAt (hS.mem_nhds h0)
  obtain ⟨h3, h4⟩ := piece_smooth_auxReIm hd a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl

/-- Node rows of one entry of the node part of the shear. If the real and imaginary parts of the
second jet, of the two first jets and of `(A_K - a₀)(0)` have node rows with sizes `S G²`, `S G` and
`S'`, and the components of `η` have size `E`, the combination `cϑ (...) - sϑ (...)` with
`|cϑ|, |sϑ| ≤ 1` has node rows `2 (S G² + 6 c ^ 6 E S G + 9 c ^ 12 E² S') 4 ^ m rowG c j Rr ^ j`. -/
theorem shearDecomp_node_rows_aux_H {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm : ℕ}
    {G Rr cϑ sϑ : ℝ}
    (hG : 0 ≤ G) (hRr : 0 ≤ Rr) (hcϑ : |cϑ| ≤ 1) (hsϑ : |sϑ| ≤ 1)
    (S S' E fAre fAim fBre fBim fCre fCim fDre fDim ηa ηb : ℝ → ℝ)
    (hS : ∀ t, 0 ≤ S t) (hS' : ∀ t, 0 ≤ S' t) (hE : ∀ t, 0 ≤ E t)
    (hAre : NodeTimeRows (Icc a b) (fun t _ ↦ fAre t) jm 0 (fun j m t ↦
      (S t * G ^ 2) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hAim : NodeTimeRows (Icc a b) (fun t _ ↦ fAim t) jm 0 (fun j m t ↦
      (S t * G ^ 2) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hBre : NodeTimeRows (Icc a b) (fun t _ ↦ fBre t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hBim : NodeTimeRows (Icc a b) (fun t _ ↦ fBim t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hCre : NodeTimeRows (Icc a b) (fun t _ ↦ fCre t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hCim : NodeTimeRows (Icc a b) (fun t _ ↦ fCim t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hDre : NodeTimeRows (Icc a b) (fun t _ ↦ fDre t) jm 0 (fun j m t ↦
      S' t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hDim : NodeTimeRows (Icc a b) (fun t _ ↦ fDim t) jm 0 (fun j m t ↦
      S' t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hηa : NodeTimeRows (Icc a b) (fun t _ ↦ ηa t) jm 0 (fun j m t ↦
      E t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hηb : NodeTimeRows (Icc a b) (fun t _ ↦ ηb t) jm 0 (fun j m t ↦
      E t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j))) :
    NodeTimeRows (Icc a b) (fun t _ ↦
      cϑ * (fAre t - ηb t * fBim t - ηa t * fCim t - ηa t * ηb t * fDre t) -
        sϑ * (fAim t + ηb t * fBre t + ηa t * fCre t - ηa t * ηb t * fDim t)) jm 0
      (fun j m t ↦ 2 * (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G +
        9 * c ^ 12 * E t ^ 2 * S' t) * 4 ^ m *
        (rowG c j * Rr ^ j)) := by
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have h01 : (0 : ℝ) ≤ 2 * 1 := by norm_num
  have hc6 : 0 ≤ 3 * c ^ 6 := by positivity
  have hSG1 : ∀ t, 0 ≤ S t * G ^ 1 := fun t ↦ mul_nonneg (hS t) (pow_nonneg hG 1)
  have hEE0 : ∀ t, 0 ≤ 3 * c ^ 6 * (E t * E t) := fun t ↦ mul_nonneg hc6 (mul_nonneg (hE t) (hE t))
  have hP1 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηb hBim
  have hP2 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηa hCim
  have hP3 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηb hBre
  have hP4 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηa hCre
  have hEE := nodeRows_shp_mul hab hc hE hE h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηa hηb
  have hP5 := nodeRows_shp_mul hab hc hEE0 hS' h01 (le_refl (2 * 1 : ℝ)) h0
      (by norm_num : (1 : ℝ) ≤ 2 * 1)
    hRr le_rfl hRr le_rfl hEE hDre
  have hP6 := nodeRows_shp_mul hab hc hEE0 hS' h01 (le_refl (2 * 1 : ℝ)) h0
      (by norm_num : (1 : ℝ) ≤ 2 * 1)
    hRr le_rfl hRr le_rfl hEE hDim
  have hB1 :=
    nodeRows_add hab (nodeRows_add hab (nodeRows_add hab hAre (nodeRows_sum_aux_neg hab hP1))
    (nodeRows_sum_aux_neg hab hP2)) (nodeRows_sum_aux_neg hab hP5)
  have hB2 := nodeRows_add hab (nodeRows_add hab (nodeRows_add hab hAim hP3) hP4)
      (nodeRows_sum_aux_neg hab hP6)
  have hT := nodeRows_add hab (nodeRows_const_mul hab hB1 cϑ)
      (nodeRows_sum_aux_neg hab (nodeRows_const_mul hab hB2 sϑ))
  have hT' := nodeRows_sum_aux_congr hT (g := fun t _ ↦
      cϑ * (fAre t - ηb t * fBim t - ηa t * fCim t - ηa t * ηb t * fDre t) -
        sϑ * (fAim t + ηb t * fBre t + ηa t * fCre t - ηa t * ηb t * fDim t)) (fun t _ ↦ by ring)
  refine nodeRows_mono hT' le_rfl le_rfl fun j _ m hm t _ ↦ ?_
  have hm0 : m = 0 := Nat.le_zero.mp hm
  subst hm0
  have hρ : 0 ≤ rowG c j * Rr ^ j := by unfold rowG; positivity
  have hX0 : 0 ≤ (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 * S' t) *
      (rowG c j * Rr ^ j) := by
    have := hS t; have := hS' t; have := hE t; positivity
  have key : ∀ u : ℝ, |u| ≤ 1 →
      |u| * (S t * G ^ 2 * (1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (3 * c ^ 6 * (E t * E t) * S' t) * (2 * (2 * 1) : ℝ) ^ 0 *
          (rowG c j * Rr ^ j)) ≤
      (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 * S' t) *
          (rowG c j * Rr ^ j) := by
    intro u hu
    have heq : S t * G ^ 2 * (1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (3 * c ^ 6 * (E t * E t) * S' t) * (2 * (2 * 1) : ℝ) ^ 0 * (rowG c j * Rr ^ j) =
        (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 * S' t) *
          (rowG c j * Rr ^ j) := by ring
    rw [heq]
    calc |u| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hu hX0
      _ = _ := one_mul _
  have k1 := key cϑ hcϑ
  have k2 := key sϑ hsϑ
  simp only [pow_zero, pow_one, mul_one] at k1 k2 ⊢
  linarith

end Layer
end BoussinesqBlowup
