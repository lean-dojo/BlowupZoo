/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import EulerBlowup.Layer.TimeRates.NodeColumnC

/-!
# Product and bracket rows at the node

Time rows at the node for the quadratic terms of the node column: the Leibniz rule for a product
of scalar functions (`timeRows_nodeColumn_ring_s_cyl_3_aux_prod_rows`), finite sums and constant
multiples, the envelopes of a product of presentations
(`timeRows_nodeColumn_ring_s_cyl_3_aux_mul_rows`) and the bracket `vM(P) · ∇Q`
(`timeRows_nodeColumn_ring_s_cyl_3_aux_bracket_rows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {g : RingGeom}

/-- The bracket of the quadratic term at the node written through the parallel and perpendicular
velocity slots and the gradient slots of `Q`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_bracket_eq {g : RingGeom} (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ) (N : ℝ) (Mp : ℕ)
    (P Q : Analysis.Pres) (t : ℝ) (l : ℕ) (s : Fin 2) :
    (Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g
      l s t 0 =
      if l ≤ P.L + Q.L then
        ∑ m : Fin 2,
          ((Analysis.Pres.mul (vMpres g xc Mp X N P m) (Layer.presGradCoeff m Q)).g l s t 0 +
            (Analysis.Pres.mul
              ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2,
                Layer.requad q ((vPerpSRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m)
                ((vPerpCRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m) s'⟩
              ⟨Q.L, fun l₂ s'' t' x' ↦ (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') *
                (N * l₂ * pd m (X t') x')⟩).g l s t 0)
      else 0 := by
  set U : Fin 2 → Analysis.Pres := fun m ↦ vMpres g xc Mp X N P m with hU
  set V : Fin 2 → Analysis.Pres := fun m ↦ Layer.presGrad X N m Q with hV
  set Vc : Fin 2 → Analysis.Pres := fun m ↦ Layer.presGradCoeff m Q with hVc
  set Vph : Fin 2 → Analysis.Pres := fun m ↦
    ⟨Q.L, fun l₂ s'' t' x' ↦ (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') *
      (N * l₂ * pd m (X t') x')⟩ with hVph
  set Uperp : Fin 2 → Analysis.Pres := fun m ↦
    ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2,
      Layer.requad q ((vPerpSRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m)
      ((vPerpCRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m) s'⟩ with hUperp
  set A : Analysis.Pres := ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2, Layer.requad q
      ((g.radN (xc t') 0)⁻¹ * (N * l₁ *
        (ARing g (xc t') N (Layer.phiL l₁ (X t')) (P.g l₁ q t') Mp 0).re))
      ((g.radN (xc t') 0)⁻¹ * (N * l₁ *
        (ARing g (xc t') N (Layer.phiL l₁ (X t')) (P.g l₁ q t') Mp 0).im)) s'⟩ with hA
  set Bq : Analysis.Pres := ⟨Q.L, fun l₂ s'' t' x' ↦
      (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') * l₂⟩
  set w : Fin 2 → ℝ := fun m ↦ perpGrad (X t) 0 m with hw
  set z : Fin 2 → ℝ := fun m ↦ N * pd m (X t) 0 with hz
  have hVsplit : ∀ m (l' : ℕ) (s' : Fin 2), (V m).g l' s' t 0 = (Vc m).g l' s' t 0 +
      (Vph m).g l' s' t 0 := by
    intro m l' s'
    fin_cases s' <;> simp [hV, hVc, hVph, Layer.presGrad, Layer.presGradCoeff]; ring
  have hVph_z : ∀ m (l' : ℕ) (s' : Fin 2), (Vph m).g l' s' t 0 = z m * Bq.g l' s' t 0 := by grind
  have hUpar : ∀ m (l' : ℕ) (s' : Fin 2), (U m).g l' s' t 0 = w m * A.g l' s' t 0 +
      (Uperp m).g l' s' t 0 := by
    intro m l' s'
    simp only [hU, hA, hUperp, hw, vMpres]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hS : (vSRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m =
        (g.radN (xc t) 0)⁻¹ * (N * l' *
          (ARing g (xc t) N (Layer.phiL l' (X t)) (P.g l' q t) Mp 0).re) * perpGrad (X t) 0 m +
          (vPerpSRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m := by rfl
    have hC : (vCRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m =
        (g.radN (xc t) 0)⁻¹ * (N * l' *
          (ARing g (xc t) N (Layer.phiL l' (X t)) (P.g l' q t) Mp 0).im) * perpGrad (X t) 0 m +
          (vPerpCRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m := by rfl
    rw [hS, hC, node_column_ring_s_cyl_2_aux_requad_add, node_column_ring_s_cyl_2_aux_requad_smul]
  have hsplit : ∀ m, (Analysis.Pres.mul (U m) (V m)).g l s t 0 =
      (Analysis.Pres.mul (U m) (Vc m)).g l s t 0 + w m * z m * (Analysis.Pres.mul A Bq).g l s t 0 +
        (Analysis.Pres.mul (Uperp m) (Vph m)).g l s t 0 := by
    intro m
    have h1 := node_column_ring_s_cyl_2_aux_mul_add_right (U m) (V m) (Vc m) (Vph m) t 0 rfl rfl
        (hVsplit m) l s
    have h2 := node_column_ring_s_cyl_2_aux_mul_add_left (U m) ⟨A.L, fun l' s' t' x' ↦
        w m * A.g l' s' t' x'⟩ (Uperp m) (Vph m)
      t 0 rfl rfl (hUpar m) l s
    have h3 := node_column_ring_s_cyl_2_aux_mul_scale ⟨A.L, fun l' s' t' x' ↦ w m * A.g l' s' t' x'⟩
        A (Vph m) Bq t 0 (w m) (z m)
      rfl rfl (fun _ _ ↦ rfl) (hVph_z m) l s
    rw [h1, h2, h3]; ring
  have hdot : (Analysis.Pres.dot U V).g l s t 0 =
      (Analysis.Pres.mul (U 0) (V 0)).coef l s t 0 +
        (Analysis.Pres.mul (U 1) (V 1)).coef l s t 0 := rfl
  have hL0 : (Analysis.Pres.mul (U 0) (V 0)).L = P.L + Q.L := rfl
  have hL1 : (Analysis.Pres.mul (U 1) (V 1)).L = P.L + Q.L := rfl
  have hcancel : w 0 * z 0 * (Analysis.Pres.mul A Bq).g l s t 0 +
      w 1 * z 1 * (Analysis.Pres.mul A Bq).g l s t 0 = 0 := by
    have hwz : w 0 * z 0 + w 1 * z 1 = 0 := by
      simp only [hw, hz]
      have := Layer.perpGrad_dot_grad_eq_zero (X t) 0
      linear_combination N * this
    rw [← add_mul, hwz, zero_mul]
  change (Analysis.Pres.dot U V).g l s t 0 = _
  rw [hdot]
  unfold Analysis.Pres.coef
  rw [hL0, hL1]
  by_cases hl : l ≤ P.L + Q.L
  · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl, hsplit 0, hsplit 1, Fin.sum_univ_two]
    linear_combination hcancel
  · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, add_zero]

/-- Leibniz rule for time rows of a product of scalar functions. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_prod_rows {a b : ℝ} (hab : a < b)
    (f g : ℝ → ℝ) (n : ℕ)
    (F G : ℕ → ℝ → ℝ) (hF0 : ∀ i t, 0 ≤ F i t)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (hfb : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) t| ≤ F i t)
    (hgb : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i g (Icc a b) t| ≤ G i t) :
    ContDiffOn ℝ ∞ (fun t ↦ f t * g t) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ f t * g t) (Icc a b) t| ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * F i t * G (k - i) t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hf.mul hg, fun k hk t ht ↦ ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ)
      (A := ℝ) (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top)) hU ht
    (n := k) (WithTop.coe_le_coe.mpr le_rfl)
  refine h.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : ‖iteratedFDerivWithin ℝ i f (Icc a b) t‖ ≤ F i t := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
    exact hfb i (hi'.trans hk) t ht
  have h2 : ‖iteratedFDerivWithin ℝ (k - i) g (Icc a b) t‖ ≤ G (k - i) t := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
    exact hgb (k - i) ((Nat.sub_le k i).trans hk) t ht
  have h12 := mul_le_mul h1 h2 (norm_nonneg _) (hF0 i t)
  calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Icc a b) t‖ * ‖iteratedFDerivWithin ℝ
        (k - i) g (Icc a b) t‖
      = (k.choose i : ℝ) * (‖iteratedFDerivWithin ℝ i f (Icc a b) t‖ * ‖iteratedFDerivWithin ℝ
        (k - i) g (Icc a b) t‖) := by ring
    _ ≤ (k.choose i : ℝ) * (F i t * G (k - i) t) := mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = _ := by ring

/-- Time rows of a product of two functions with geometric rows `K ρ ^ i`: `2 ^ k Kf Kg ρ ^ k`. -/
theorem timeRows_nodeColumn_ring_s_cyl_3_aux_prod_geom {a b : ℝ} (hab : a < b)
    (f g : ℝ → ℝ) (n : ℕ)
    (Kf Kg : ℝ → ℝ) (ρ : ℝ) (hKf : ∀ t, 0 ≤ Kf t) (hρ : 0 ≤ ρ)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (hfb : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) t| ≤ Kf t * ρ ^ i)
    (hgb : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i g (Icc a b) t| ≤ Kg t * ρ ^ i) :
    ContDiffOn ℝ ∞ (fun t ↦ f t * g t) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ f t * g t) (Icc a b) t| ≤
        (2 : ℝ) ^ k * (Kf t * Kg t) * ρ ^ k := by
  obtain ⟨hc, hb⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_prod_rows hab f g n
      (fun i t ↦ Kf t * ρ ^ i) (fun i t ↦ Kg t * ρ ^ i)
    (fun i t ↦ mul_nonneg (hKf t) (pow_nonneg hρ _)) hf hg hfb hgb
  refine ⟨hc, fun k hk t ht ↦ (hb k hk t ht).trans (le_of_eq ?_)⟩
  have : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Kf t * ρ ^ i) * (Kg t * ρ ^ (k - i)) =
      (k.choose i : ℝ) * ((Kf t * Kg t) * ρ ^ k) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : ρ ^ i * ρ ^ (k - i) = ρ ^ k := by rw [← pow_add, Nat.add_sub_cancel' hi']
    calc (k.choose i : ℝ) * (Kf t * ρ ^ i) * (Kg t * ρ ^ (k - i)) =
          (k.choose i : ℝ) * (Kf t * Kg t) * (ρ ^ i * ρ ^ (k - i)) := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    have := Nat.sum_range_choose k; exact_mod_cast this
  rw [hsum]; ring

/-- A finite sum of smooth functions with time rows `F j` has time rows `∑ F j`. -/
theorem timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows {ι : Type*} {a b : ℝ} (hab : a < b)
    (S : Finset ι) (f : ι → ℝ → ℝ) (n : ℕ)
    (F : ι → ℕ → ℝ → ℝ) (hf : ∀ j ∈ S, ContDiffOn ℝ ∞ (f j) (Icc a b))
    (hfb : ∀ j ∈ S, ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (f j) (Icc a b) t| ≤ F j i t) :
    ContDiffOn ℝ ∞ (fun t ↦ ∑ j ∈ S, f j t) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ ∑ j ∈ S, f j t) (Icc a b) t| ≤
        ∑ j ∈ S, F j k t := by
  classical
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨ContDiffOn.sum fun j hj ↦ hf j hj, fun k hk t ht ↦ ?_⟩
  have hcd : ∀ j ∈ S, ContDiffWithinAt ℝ k (f j) (Icc a b) t :=
    fun j hj ↦ ((hf j hj) t ht).of_le (by exact_mod_cast le_top)
  have e : iteratedDerivWithin k (fun t ↦ ∑ j ∈ S, f j t) (Icc a b) t = ∑ j ∈ S,
      iteratedDerivWithin k (f j) (Icc a b) t := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j₀ S' hj₀ ih =>
      have hf' : ∀ j ∈ S', ContDiffOn ℝ ∞ (f j) (Icc a b) :=
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hcd' : ∀ j ∈ S', ContDiffWithinAt ℝ k (f j) (Icc a b) t :=
        fun j hj ↦ hcd j (Finset.mem_insert_of_mem hj)
      have hfb' : ∀ j ∈ S', ∀ i ≤ n, ∀ t ∈ Icc a b,
          |iteratedDerivWithin i (f j) (Icc a b) t| ≤ F j i t :=
        fun j hj ↦ hfb j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hj₀]
      have hS : ContDiffWithinAt ℝ k (fun t ↦ ∑ j ∈ S', f j t) (Icc a b) t :=
        ((ContDiffOn.sum fun j hj ↦ hf' j hj) t ht).of_le (by exact_mod_cast le_top)
      rw [iteratedDerivWithin_fun_add ht hU (hcd j₀ (Finset.mem_insert_self _ _))
          hS, ih hf' hfb' hcd']
  rw [e]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ hfb j hj k hk t ht)

/-- One term of a product of presentations as a combination of the four products of slot values. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_mul_term_eq (l l₁ l₂ : ℕ) (s : Fin 2) :
    ∃ c : Fin 4 → ℝ, (∀ i, |c i| ≤ 1) ∧ ∀ (p0 p1 q0 q1 : ℝ),
      (if s = 0 then
        ((if l₁ + l₂ = l then (p0 * q1 + p1 * q0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) * (p0 * q1 - p1 * q0) / 2
          else 0))
      else
        ((if l₁ + l₂ = l then (p1 * q1 - p0 * q0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (p1 * q1 + p0 * q0) / 2 else 0))) =
      c 0 * (p0 * q1) + c 1 * (p1 * q0) + c 2 * (p1 * q1) + c 3 * (p0 * q0) := by
  have hsg : |(((l₁ : ℤ) - l₂).sign : ℝ)| ≤ 1 := Layer.abs_int_sign_le_one _
  set σ : ℝ := (((l₁ : ℤ) - l₂).sign : ℝ)
  set a : ℝ := if l₁ + l₂ = l then (1 : ℝ) else 0 with ha
  set b' : ℝ := if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) else 0 with hb
  have ha1 : |a| ≤ 1 := by rw [ha]; split_ifs <;> simp
  have hb1 : |b'| ≤ 1 := by rw [hb]; split_ifs <;> simp
  by_cases hs : s = 0
  · refine ⟨![a / 2 + b' * σ / 2, a / 2 - b' * σ / 2, 0, 0], ?_, fun p0 p1 q0 q1 ↦ ?_⟩
    · intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
            Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, abs_zero, zero_le_one] <;>
        (calc _ ≤ |a / 2| + |b' * σ / 2| := by first | exact abs_add_le _ _ | exact abs_sub _ _
          _ ≤ 1 / 2 + 1 / 2 := by cega
          _ = 1 := by norm_num)
    · simp only [hs, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ha, hb]; split_ifs <;> simp <;> ring
  · refine ⟨![0, 0, a / 2 + b' / 2, -(a / 2) + b' / 2], ?_, fun p0 p1 q0 q1 ↦ ?_⟩
    · intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_zero, zero_le_one,
            Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        (calc _ ≤ |a / 2| + |b' /
               2| := by first | exact abs_add_le _ _ | (rw [← abs_neg (a/2)] ; exact abs_add_le _ _)
          _ ≤ 1 / 2 + 1 / 2 := by cega
          _ = 1 := by norm_num)
    · simp only [hs, ite_false]
      rw [ha, hb]; split_ifs <;> simp <;> ring

/-- A constant multiple `c f` has time rows `|c| F` when `f` has rows `F`. -/
theorem timeRows_nodeColumn_ring_s_cyl_3_aux_cmul_rows {a b : ℝ} (hab : a < b)
    (c : ℝ) (f : ℝ → ℝ)
    (n : ℕ) (F : ℕ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hfb : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) t| ≤ F i t) :
    ContDiffOn ℝ ∞ (fun t ↦ c * f t) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ c * f t) (Icc a b) t| ≤
        |c| * F k t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨contDiffOn_const.mul hf, fun k hk t ht ↦ ?_⟩
  have hcd : ContDiffWithinAt ℝ k f (Icc a b) t := (hf t ht).of_le (by exact_mod_cast le_top)
  have e : (fun t ↦ c * f t) = fun t ↦ c • f t := rfl
  rw [e, iteratedDerivWithin_fun_const_smul ht hU c hcd, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hfb k hk t ht) (abs_nonneg c)

/-- Time rows at the node of the envelopes of a product of presentations:
`4 (P.L + 1)(Q.L + 1) 2 ^ k α β ρ ^ k`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_mul_rows {a b : ℝ} (hab : a < b)
    (P Q : Analysis.Pres)
    (l : ℕ) (s : Fin 2) (n : ℕ)
    (α β : ℝ → ℝ) (ρ : ℝ) (hα0 : ∀ t, 0 ≤ α t) (hβ0 : ∀ t, 0 ≤ β t) (hρ : 0 ≤ ρ)
    (hP : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ P.g l₁ s' t 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ P.g l₁ s' t 0) (Icc a b) t| ≤
        α t * ρ ^ i)
    (hQ : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ Q.g l₂ s' t 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ Q.g l₂ s' t 0) (Icc a b) t| ≤
        β t * ρ ^ i) :
    ContDiffOn ℝ ∞ (fun t ↦ (Analysis.Pres.mul P Q).g l s t 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦
        (Analysis.Pres.mul P Q).g l s t 0) (Icc a b) t| ≤
        4 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k * (α t * β t) * ρ ^ k := by
  have hterm : ∀ l₁ l₂ : ℕ, ∃ c : Fin 4 → ℝ, (∀ i, |c i| ≤ 1) ∧
      (fun t ↦ (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0)))) =
      fun t ↦ c 0 * (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0) + c 1 * (P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) +
        c 2 * (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0) + c 3 * (P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) := by
    intro l₁ l₂
    obtain ⟨c, hc, h⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_mul_term_eq l l₁ l₂ s
    exact ⟨c, hc, funext fun t ↦ h _ _ _ _⟩
  have hone : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ l₂ ∈ Finset.range (Q.L + 1),
      ContDiffOn ℝ ∞ (fun t ↦ (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0)))) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) /
                2 else 0)))) (Icc a b) t| ≤
        4 * (2 : ℝ) ^ k * (α t * β t) * ρ ^ k := by
    intro l₁ hl₁ l₂ hl₂
    obtain ⟨c, hc, he⟩ := hterm l₁ l₂
    rw [he]
    have hpr : ∀ (s₁ s₂ : Fin 2), ContDiffOn ℝ ∞ (fun t ↦ P.g l₁ s₁ t 0 * Q.g l₂ s₂ t 0) (Icc a b) ∧
        ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦
          P.g l₁ s₁ t 0 * Q.g l₂ s₂ t 0) (Icc a b) t| ≤
          (2 : ℝ) ^ k * (α t * β t) * ρ ^ k :=
      fun s₁ s₂ ↦ timeRows_nodeColumn_ring_s_cyl_3_aux_prod_geom hab _ _ n α β ρ hα0 hρ
        (hP l₁ hl₁ s₁).1 (hQ l₂ hl₂ s₂).1
        (hP l₁ hl₁ s₁).2 (hQ l₂ hl₂ s₂).2
    have hcm : ∀ (i : Fin 4) (s₁ s₂ : Fin 2),
        ContDiffOn ℝ ∞ (fun t ↦ c i * (P.g l₁ s₁ t 0 * Q.g l₂ s₂ t 0)) (Icc a b) ∧
        ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦
          c i * (P.g l₁ s₁ t 0 * Q.g l₂ s₂ t 0)) (Icc a b) t| ≤
          (2 : ℝ) ^ k * (α t * β t) * ρ ^ k := by
      intro i s₁ s₂
      obtain ⟨h1, h2⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_cmul_rows hab (c i) _ n _
          (hpr s₁ s₂).1 (hpr s₁ s₂).2
      refine ⟨h1, fun k hk t ht ↦ (h2 k hk t ht).trans ?_⟩
      have h0 : 0 ≤ (2 : ℝ) ^ k * (α t * β t) * ρ ^ k := by
        have := hα0 t; have := hβ0 t; positivity
      calc |c i| * ((2 : ℝ) ^ k * (α t * β t) * ρ ^ k) ≤ 1 * ((2 : ℝ) ^ k * (α t * β t) * ρ ^ k) :=
            mul_le_mul_of_nonneg_right (hc i) h0
        _ = _ := one_mul _
    have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    obtain ⟨c0, b0⟩ := hcm 0 0 1
    obtain ⟨c1, b1⟩ := hcm 1 1 0
    obtain ⟨c2, b2⟩ := hcm 2 1 1
    obtain ⟨c3, b3⟩ := hcm 3 0 0
    refine ⟨((c0.add c1).add c2).add c3, fun k hk t ht ↦ ?_⟩
    have w : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a b) → ContDiffWithinAt ℝ k f (Icc a b) t :=
      fun hf ↦ (hf t ht).of_le (by exact_mod_cast le_top)
    have e1 : iteratedDerivWithin k (fun t ↦
        c 0 * (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0) + c 1 * (P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) +
          c 2 * (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0) + c 3 * (P.g l₁ 0 t 0 * Q.g l₂ 0 t 0)) (Icc a b) t =
        iteratedDerivWithin k (fun t ↦ c 0 * (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0)) (Icc a b) t +
          iteratedDerivWithin k (fun t ↦ c 1 * (P.g l₁ 1 t 0 * Q.g l₂ 0 t 0)) (Icc a b) t +
          iteratedDerivWithin k (fun t ↦ c 2 * (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0)) (Icc a b) t +
          iteratedDerivWithin k (fun t ↦ c 3 * (P.g l₁ 0 t 0 * Q.g l₂ 0 t 0)) (Icc a b) t := by
      rw [iteratedDerivWithin_fun_add ht hU (w ((c0.add c1).add c2)) (w c3),
        iteratedDerivWithin_fun_add ht hU (w (c0.add c1)) (w c2),
        iteratedDerivWithin_fun_add ht hU (w c0) (w c1)]
    rw [e1]
    have := b0 k hk t ht; have := b1 k hk t ht; have := b2 k hk t ht; have := b3 k hk t ht
    calc _ ≤ |iteratedDerivWithin k (fun t ↦ c 0 * (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0)) (Icc a b) t| +
          |iteratedDerivWithin k (fun t ↦ c 1 * (P.g l₁ 1 t 0 * Q.g l₂ 0 t 0)) (Icc a b) t| +
          |iteratedDerivWithin k (fun t ↦ c 2 * (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0)) (Icc a b) t| +
          |iteratedDerivWithin k (fun t ↦ c 3 * (P.g l₁ 0 t 0 * Q.g l₂ 0 t 0)) (Icc a b) t| := by
            refine (abs_add_le _ _).trans
                (add_le_add ((abs_add_le _ _).trans
                  (add_le_add ((abs_add_le _ _).trans le_rfl) le_rfl)) le_rfl)
      _ ≤ _ := by linarith
  have hinner : ∀ l₁ ∈ Finset.range (P.L + 1),
      ContDiffOn ℝ ∞ (fun t ↦ ∑ l₂ ∈ Finset.range (Q.L + 1), (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0)))) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦
                ∑ l₂ ∈ Finset.range (Q.L + 1), (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) /
                2 else 0)))) (Icc a b) t| ≤
        ∑ l₂ ∈ Finset.range (Q.L + 1), 4 * (2 : ℝ) ^ k * (α t * β t) * ρ ^ k := by
    intro l₁ hl₁
    exact timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows hab (Finset.range (Q.L + 1)) _ n
      (fun _ k t ↦ 4 * (2 : ℝ) ^ k * (α t * β t) * ρ ^ k) (fun l₂ hl₂ ↦ (hone l₁ hl₁ l₂ hl₂).1)
      (fun l₂ hl₂ ↦ (hone l₁ hl₁ l₂ hl₂).2)
  obtain ⟨hc, hb⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows hab (Finset.range (P.L + 1)) _ n
    (fun _ k t ↦ ∑ _ ∈ Finset.range (Q.L + 1), 4 * (2 : ℝ) ^ k * (α t * β t) * ρ ^ k)
    (fun l₁ hl₁ ↦ (hinner l₁ hl₁).1) (fun l₁ hl₁ ↦ (hinner l₁ hl₁).2)
  have e : (fun t ↦ (Analysis.Pres.mul P Q).g l s t 0) = fun t ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
      ∑ l₂ ∈ Finset.range (Q.L + 1),
      (if s = 0 then
        ((if l₁ + l₂ =
            l then (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (((l₁ : ℤ) - l₂).sign : ℝ) *
                (P.g l₁ 0 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 1 t 0 * Q.g l₂ 0 t 0) / 2
          else 0))
      else
        ((if l₁ + l₂ =
            l then (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 - P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0) +
         (if ((l₁ : ℤ) - l₂).natAbs = l then
            (P.g l₁ 1 t 0 * Q.g l₂ 1 t 0 + P.g l₁ 0 t 0 * Q.g l₂ 0 t 0) / 2 else 0))) := by rfl
  rw [e]
  refine ⟨hc, fun k hk t ht ↦ (hb k hk t ht).trans (le_of_eq ?_)⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- Time rows at the node of the bracket `vM(P) · ∇Q`:
`8 (P.L + 1)(Q.L + 1) 2 ^ k (αV βC + αP βΦ) ρ ^ k`. -/
theorem timeRows_nodeColumn_ring_s_cyl_3_aux_bracket_rows {g : RingGeom} (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ) (N : ℝ) (Mp : ℕ)
    (P Q : Analysis.Pres) (l : ℕ) (s : Fin 2) {a b : ℝ} (hab : a < b) (n : ℕ)
    (αV αP βC βΦ : ℝ → ℝ) (ρ : ℝ)
    (hαV : ∀ t, 0 ≤ αV t) (hαP : ∀ t, 0 ≤ αP t) (hβC : ∀ t, 0 ≤ βC t)
    (hβΦ : ∀ t, 0 ≤ βΦ t) (hρ : 0 ≤ ρ)
    (hV : ∀ m : Fin 2, ∀ l₁ ∈ Finset.range (P.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ (vMpres g xc Mp X N P m).g l₁ s' t 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ (vMpres g xc Mp X N P m).g l₁ s' t 0)
        (Icc a b) t| ≤ αV t * ρ ^ i)
    (hPp : ∀ m : Fin 2, ∀ l₁ ∈ Finset.range (P.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ ∑ q : Fin 2,
        Layer.requad q ((vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
        ((vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) s') (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ ∑ q : Fin 2, Layer.requad q
        ((vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
          ((vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) s')
        (Icc a b) t| ≤ αP t * ρ ^ i)
    (hC : ∀ m : Fin 2, ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ pd m (Q.g l₂ s' t) 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ pd m (Q.g l₂ s' t) 0) (Icc a b) t| ≤
        βC t * ρ ^ i)
    (hΦ : ∀ m : Fin 2, ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ (if s' = 0 then -Q.g l₂ 1 t 0 else Q.g l₂ 0 t 0) *
        (N * l₂ * pd m (X t) 0)) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i
        (fun t ↦ (if s' = 0 then -Q.g l₂ 1 t 0 else Q.g l₂ 0 t 0) * (N * l₂ * pd m (X t) 0))
          (Icc a b) t| ≤ βΦ t * ρ ^ i) :
    ContDiffOn ℝ ∞ (fun t ↦
      (Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g
        l s t 0)
      (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b,
        |iteratedDerivWithin k (fun t ↦
            (Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m)
              (fun m ↦ Layer.presGrad X N m Q)).g l s t 0)
          (Icc a b) t| ≤ 8 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k *
            (αV t * βC t + αP t * βΦ t) * ρ ^ k := by
  have h1 : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦
      (Analysis.Pres.mul (vMpres g xc Mp X N P m) (Layer.presGradCoeff m Q)).g l s t 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k
        (fun t ↦ (Analysis.Pres.mul (vMpres g xc Mp X N P m) (Layer.presGradCoeff m Q)).g l s t 0)
          (Icc a b) t| ≤
        4 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k * (αV t * βC t) * ρ ^ k := by
    intro m
    have h := timeRows_nodeColumn_ring_s_cyl_3_aux_mul_rows hab (vMpres g xc Mp X N P m)
        (Layer.presGradCoeff m Q) l s n αV βC ρ
      hαV hβC hρ (hV m) (fun l₂ hl₂ s' ↦ hC m l₂ hl₂ s')
    exact h
  have h2 : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ (Analysis.Pres.mul
        ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2,
          Layer.requad q ((vPerpSRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m)
          ((vPerpCRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m) s'⟩
        ⟨Q.L, fun l₂ s'' t' x' ↦ (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') *
          (N * l₂ * pd m (X t') x')⟩).g l s t 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ (Analysis.Pres.mul
        ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2,
          Layer.requad q ((vPerpSRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m)
          ((vPerpCRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m) s'⟩
        ⟨Q.L, fun l₂ s'' t' x' ↦ (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') *
          (N * l₂ * pd m (X t') x')⟩).g l s t 0) (Icc a b) t| ≤
        4 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k * (αP t * βΦ t) * ρ ^ k := by
    intro m
    exact timeRows_nodeColumn_ring_s_cyl_3_aux_mul_rows hab _ _ l s n αP βΦ ρ hαP hβΦ hρ (hPp m)
        (fun l₂ hl₂ s' ↦ hΦ m l₂ hl₂ s')
  have e :
      (fun t ↦
        (Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g l
          s t 0) =
      fun t ↦ if l ≤ P.L + Q.L then
        ∑ m : Fin 2,
          ((Analysis.Pres.mul (vMpres g xc Mp X N P m) (Layer.presGradCoeff m Q)).g l s t 0 +
            (Analysis.Pres.mul
              ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2,
                Layer.requad q ((vPerpSRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m)
                ((vPerpCRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m) s'⟩
              ⟨Q.L, fun l₂ s'' t' x' ↦ (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') *
                (N * l₂ * pd m (X t') x')⟩).g l s t 0)
      else 0 :=
    funext fun t ↦ timeRows_nodeColumn_ring_s_cyl_3_aux_bracket_eq xc X N Mp P Q t l s
  rw [e]
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hRHS0 : ∀ k t, 0 ≤ 8 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k *
      (αV t * βC t + αP t * βΦ t) * ρ ^ k := by
    intro k t; have := hαV t; have := hαP t; have := hβC t; have := hβΦ t; positivity
  by_cases hl : l ≤ P.L + Q.L
  · simp only [ite_eq_left hl]
    have hm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦
        (Analysis.Pres.mul (vMpres g xc Mp X N P m) (Layer.presGradCoeff m Q)).g l s t 0 +
            (Analysis.Pres.mul
              ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2,
                Layer.requad q ((vPerpSRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m)
                ((vPerpCRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m) s'⟩
              ⟨Q.L, fun l₂ s'' t' x' ↦ (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') *
                (N * l₂ * pd m (X t') x')⟩).g l s t 0)
          (Icc a b) ∧
        ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦
          (Analysis.Pres.mul (vMpres g xc Mp X N P m) (Layer.presGradCoeff m Q)).g l s t 0 +
            (Analysis.Pres.mul
              ⟨P.L, fun l₁ s' t' _ ↦ ∑ q : Fin 2,
                Layer.requad q ((vPerpSRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m)
                ((vPerpCRing g (xc t') N l₁ (X t') (P.g l₁ q t') Mp 0) m) s'⟩
              ⟨Q.L, fun l₂ s'' t' x' ↦ (if s'' = 0 then -Q.g l₂ 1 t' x' else Q.g l₂ 0 t' x') *
                (N * l₂ * pd m (X t') x')⟩).g l s t 0)
          (Icc a b) t| ≤ 4 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k *
            (αV t * βC t + αP t * βΦ t) * ρ ^ k := by
      intro m
      obtain ⟨c1, b1⟩ := h1 m
      obtain ⟨c2, b2⟩ := h2 m
      refine ⟨c1.add c2, fun k hk t ht ↦ ?_⟩
      rw [iteratedDerivWithin_fun_add ht hU ((c1 t ht).of_le (by exact_mod_cast le_top))
          ((c2 t ht).of_le (by exact_mod_cast le_top))]
      have := b1 k hk t ht; have := b2 k hk t ht
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 4 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k * (αV t * βC t) * ρ ^ k +
              4 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k * (αP t * βΦ t) * ρ ^ k :=
                add_le_add (b1 k hk t ht) (b2 k hk t ht)
        _ = _ := by ring
    obtain ⟨hc, hb⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows hab
        (Finset.univ : Finset (Fin 2)) _ n
      (fun _ k t ↦ 4 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 : ℝ) ^ k *
        (αV t * βC t + αP t * βΦ t) * ρ ^ k)
      (fun m _ ↦ (hm m).1) (fun m _ ↦ (hm m).2)
    refine ⟨hc, fun k hk t ht ↦ (hb k hk t ht).trans (le_of_eq ?_)⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · simp only [ite_eq_right hl]
    refine ⟨contDiffOn_const, fun k _ t _ ↦ ?_⟩
    rw [iteratedDerivWithin_const]
    simpa using hRHS0 k t

end Layer
end Ring
end EulerBlowup
