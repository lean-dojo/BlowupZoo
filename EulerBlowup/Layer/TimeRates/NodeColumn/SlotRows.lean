/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Layer.Recipe.NodeColumnG4.BeyondFrozen
import EulerBlowup.Layer.TimeRates.NodeColumnB.NodeRows

public import EulerBlowup.Layer.TimeRates.NodeColumn.ProductRows
public import EulerBlowup.Layer.Velocity.Bounds

/-!
# Slot rows at the node and the condition on row K3

Time rows at the node of the oscillating part of a sum, of `requad` combinations, of the parallel
and perpendicular slots of the velocity and of the gradient slots
(`timeRows_nodeColumn_ring_s_cyl_3_aux_vM_slots`,
`timeRows_nodeColumn_ring_s_cyl_3_aux_grad_slots`). They give the condition on row K3 at the node
and its time rows for piece `j` (`timeRows_nodeColumn_ring_s_cyl_3_aux_K3`), and the condition on
row G5 (`timeRows_nodeColumn_ring_s_cyl_1_aux_G5cond`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

/-- Time rows at the node of the oscillating part of a sum of two presentations. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_Ppos_add_rows (D₁ D₂ : Analysis.Pres)
    (l : ℕ) (s : Fin 2)
    {a b : ℝ} (hab : a < b) (n : ℕ)
    (F₁ F₂ : ℕ → ℝ → ℝ) (hF₁ : ∀ k t, 0 ≤ F₁ k t) (hF₂ : ∀ k t, 0 ≤ F₂ k t)
    (h₁ : ContDiffOn ℝ ∞ (fun t ↦ D₁.g l s t 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ D₁.g l s t 0) (Icc a b) t| ≤ F₁ k t)
    (h₂ : ContDiffOn ℝ ∞ (fun t ↦ D₂.g l s t 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ D₂.g l s t 0) (Icc a b) t| ≤ F₂ k t) :
    ContDiffOn ℝ ∞ (fun t ↦ (Analysis.Pres.Ppos (Analysis.Pres.add D₁ D₂)).g l s t 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦
        (Analysis.Pres.Ppos (Analysis.Pres.add D₁ D₂)).g l s t 0) (Icc a b) t| ≤
        F₁ k t + F₂ k t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hzero : ∀ k t, ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) ∧
      |iteratedDerivWithin k (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t| ≤ F₁ k t + F₂ k t := fun k t ↦
    ⟨contDiffOn_const,
          by rw [iteratedDerivWithin_const]; simpa using add_nonneg (hF₁ k t) (hF₂ k t)⟩
  have e : (fun t ↦ (Analysis.Pres.Ppos (Analysis.Pres.add D₁ D₂)).g l s t 0) =
      fun t ↦
        if l =
        0 then
        0 else ((if l ≤ D₁.L then D₁.g l s t 0 else 0) +
                (if l ≤ D₂.L then D₂.g l s t 0 else 0)) := by
    rfl
  rw [e]
  by_cases hl0 : l = 0
  · simp only [hl0, ite_true]
    exact ⟨contDiffOn_const, fun k _ t _ ↦ (hzero k t).2⟩
  simp only [hl0, ite_false]
  have hs₁ : ContDiffOn ℝ ∞ (fun t ↦ if l ≤ D₁.L then D₁.g l s t 0 else 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ if l ≤ D₁.L then D₁.g l s t 0 else 0)
        (Icc a b) t| ≤ F₁ k t := by
    by_cases h : l ≤ D₁.L
    · simp only [h, ite_true]; exact h₁
    · simp only [h, ite_false]
      exact ⟨contDiffOn_const, fun k _ t _ ↦ by rw [iteratedDerivWithin_const]; simpa using hF₁ k t⟩
  have hs₂ : ContDiffOn ℝ ∞ (fun t ↦ if l ≤ D₂.L then D₂.g l s t 0 else 0) (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ if l ≤ D₂.L then D₂.g l s t 0 else 0)
        (Icc a b) t| ≤ F₂ k t := by
    by_cases h : l ≤ D₂.L
    · simp only [h, ite_true]; exact h₂
    · simp only [h, ite_false]
      exact ⟨contDiffOn_const, fun k _ t _ ↦ by rw [iteratedDerivWithin_const]; simpa using hF₂ k t⟩
  refine ⟨hs₁.1.add hs₂.1, fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_add ht hU ((hs₁.1 t ht).of_le (by exact_mod_cast le_top))
      ((hs₂.1 t ht).of_le (by exact_mod_cast le_top))]
  exact (abs_add_le _ _).trans (add_le_add (hs₁.2 k hk t ht) (hs₂.2 k hk t ht))

/-- The negation `-f` has the time rows `F` of `f`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_neg_rows {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {n : ℕ} {F : ℕ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b) ∧ ∀ i ≤ n, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i f (Icc a b) t| ≤ F i t) :
    ContDiffOn ℝ ∞ (fun t ↦ -f t) (Icc a b) ∧ ∀ i ≤ n, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun t ↦ -f t) (Icc a b) t| ≤ F i t := by
  have e1 : (fun t ↦ -f t) = fun t ↦ (-1 : ℝ) * f t := by funext t; ring
  rw [e1]
  obtain ⟨c1, b1⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_cmul_rows hab (-1) f n F hf.1 hf.2
  exact ⟨c1, fun k hk t ht ↦ (b1 k hk t ht).trans (by rw [abs_neg, abs_one, one_mul])⟩

/-- Time rows of a `requad` combination of two families of functions: `2 F`. -/
theorem timeRows_nodeColumn_ring_s_cyl_3_aux_requad_rows {a b : ℝ} (hab : a < b)
    (A B : Fin 2 → ℝ → ℝ) (s' : Fin 2) (n : ℕ)
    (F : ℕ → ℝ → ℝ)
    (hA : ∀ q, ContDiffOn ℝ ∞ (A q) (Icc a b) ∧ ∀ k ≤ n, ∀ t ∈ Icc a b,
      |iteratedDerivWithin k (A q) (Icc a b) t| ≤ F k t)
    (hB : ∀ q, ContDiffOn ℝ ∞ (B q) (Icc a b) ∧ ∀ k ≤ n, ∀ t ∈ Icc a b,
      |iteratedDerivWithin k (B q) (Icc a b) t| ≤ F k t) :
    ContDiffOn ℝ ∞ (fun t ↦ ∑ q : Fin 2, Layer.requad q (A q t) (B q t) s') (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦
        ∑ q : Fin 2, Layer.requad q (A q t) (B q t) s') (Icc a b) t| ≤ 2 * F k t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hq : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ Layer.requad q (A q t) (B q t) s') (Icc a b) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin k (fun t ↦ Layer.requad q (A q t) (B q t) s')
        (Icc a b) t| ≤ F k t := by
    intro q
    fin_cases q <;> fin_cases s' <;>
        simp only [Layer.requad, Fin.isValue, ite_true, ite_false, Fin.zero_eta,
          Fin.mk_one, one_ne_zero]
    · exact hA 0
    · exact hB 0
    · exact timeRows_nodeColumn_ring_s_cyl_3_aux_neg_rows hab (hB 1)
    · exact hA 1
  have e : (fun t ↦ ∑ q : Fin 2, Layer.requad q (A q t) (B q t) s') =
      fun t ↦ Layer.requad 0 (A 0 t) (B 0 t) s' + Layer.requad 1 (A 1 t) (B 1 t) s' := by norm_num
  rw [e]
  refine ⟨(hq 0).1.add (hq 1).1, fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_add ht hU (((hq 0).1 t ht).of_le (by exact_mod_cast le_top))
      (((hq 1).1 t ht).of_le (by exact_mod_cast le_top))]
  have := (hq 0).2 k hk t ht; have := (hq 1).2 k hk t ht
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ F k t + F k t := add_le_add (by assumption) (by assumption)
    _ = 2 * F k t := by ring

/-- Time rows at the node of the parallel and perpendicular velocity slots of a presentation. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_vM_slots {g : RingGeom} (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ)
    (N : ℝ) (Mp : ℕ)
    (P : Analysis.Pres) {a b : ℝ} (hab : a < b) (n : ℕ) (Apar Aperp : ℝ → ℝ) (ρ : ℝ)
    (h : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q k : Fin 2),
      ContDiffOn ℝ ∞ (fun t ↦ vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k) (Icc a b) ∧
      ContDiffOn ℝ ∞ (fun t ↦ vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k) (Icc a b) ∧
      ContDiffOn ℝ ∞ (fun t ↦ vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k) (Icc a b) ∧
      ContDiffOn ℝ ∞ (fun t ↦ vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b,
        |iteratedDerivWithin i (fun t ↦ vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k)
            (Icc a b) t| ≤ Apar t * ρ ^ i ∧
        |iteratedDerivWithin i (fun t ↦ vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k)
            (Icc a b) t| ≤ Apar t * ρ ^ i ∧
        |iteratedDerivWithin i (fun t ↦ vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k)
            (Icc a b) t| ≤ Aperp t * ρ ^ i ∧
        |iteratedDerivWithin i (fun t ↦ vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 k)
            (Icc a b) t| ≤ Aperp t * ρ ^ i) :
    (∀ m : Fin 2, ∀ l₁ ∈ Finset.range (P.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ (vMpres g xc Mp X N P m).g l₁ s' t 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦
            (vMpres g xc Mp X N P m).g l₁ s' t 0) (Icc a b) t| ≤
        (2 * (Apar t + Aperp t)) * ρ ^ i) ∧
    (∀ m : Fin 2, ∀ l₁ ∈ Finset.range (P.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ ∑ q : Fin 2,
            Layer.requad q ((vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
        ((vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) s') (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ ∑ q : Fin 2, Layer.requad q
        ((vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
            ((vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) s')
        (Icc a b) t| ≤ (2 * Aperp t) * ρ ^ i) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  constructor
  · intro m l₁ hl₁ s'
    have hS : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun t ↦
        (vSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) ∧
        ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦
          (vSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) t| ≤
          (Apar t + Aperp t) * ρ ^ i := by
      intro q
      obtain ⟨c1, _, c3, _, hb⟩ := h l₁ hl₁ q m
      have e : (fun t ↦ (vSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) =
          fun t ↦ (vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m +
            (vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m := by
        rfl
      rw [e]
      refine ⟨c1.add c3, fun i hi t ht ↦ ?_⟩
      rw [iteratedDerivWithin_fun_add ht hU ((c1 t ht).of_le (by exact_mod_cast le_top))
          ((c3 t ht).of_le (by exact_mod_cast le_top))]
      have h1 := (hb i hi t ht).1; have h3 := (hb i hi t ht).2.2.1
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ Apar t * ρ ^ i + Aperp t * ρ ^ i := add_le_add h1 h3
        _ = _ := by ring
    have hC : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun t ↦
        (vCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) ∧
        ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦
          (vCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) t| ≤
          (Apar t + Aperp t) * ρ ^ i := by
      intro q
      obtain ⟨_, c2, _, c4, hb⟩ := h l₁ hl₁ q m
      have e : (fun t ↦ (vCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) =
          fun t ↦ (vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m +
            (vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m := by
        rfl
      rw [e]
      refine ⟨c2.add c4, fun i hi t ht ↦ ?_⟩
      rw [iteratedDerivWithin_fun_add ht hU ((c2 t ht).of_le (by exact_mod_cast le_top))
          ((c4 t ht).of_le (by exact_mod_cast le_top))]
      have h2 := (hb i hi t ht).2.1; have h4 := (hb i hi t ht).2.2.2
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ Apar t * ρ ^ i + Aperp t * ρ ^ i := add_le_add h2 h4
        _ = _ := by ring
    have hrq := timeRows_nodeColumn_ring_s_cyl_3_aux_requad_rows hab
      (fun q t ↦ (vSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (fun q t ↦
        (vCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
      s' n (fun i t ↦ (Apar t + Aperp t) * ρ ^ i) hS hC
    have e : (fun t ↦ (vMpres g xc Mp X N P m).g l₁ s' t 0) =
        fun t ↦ ∑ q : Fin 2, Layer.requad q ((vSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
          ((vCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) s' := by rfl
    rw [e]
    refine ⟨hrq.1, fun i hi t ht ↦ (hrq.2 i hi t ht).trans (le_of_eq (by ring))⟩
  · intro m l₁ hl₁ s'
    have hS : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun t ↦
        (vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) ∧
        ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦
          (vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) t| ≤
          Aperp t * ρ ^ i := fun q ↦
            ⟨(h l₁ hl₁ q m).2.2.1, fun i hi t ht ↦ ((h l₁ hl₁ q m).2.2.2.2 i hi t ht).2.2.1⟩
    have hC : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun t ↦
        (vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) ∧
        ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦
          (vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (Icc a b) t| ≤
          Aperp t * ρ ^ i := fun q ↦
            ⟨(h l₁ hl₁ q m).2.2.2.1, fun i hi t ht ↦ ((h l₁ hl₁ q m).2.2.2.2 i hi t ht).2.2.2⟩
    have hrq := timeRows_nodeColumn_ring_s_cyl_3_aux_requad_rows hab
      (fun q t ↦ (vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) (fun q t ↦
        (vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
      s' n (fun i t ↦ Aperp t * ρ ^ i) hS hC
    exact ⟨hrq.1, fun i hi t ht ↦ (hrq.2 i hi t ht).trans (le_of_eq (by ring))⟩

/-- Time rows at the node of the gradient slots of a swirl presentation. -/
private theorem gradient_slot_rows (X : ℝ → R2 → ℝ) (N : ℝ)
    (Q : Analysis.Pres)
    {a b : ℝ} (hab : a < b) (n : ℕ)
    (βv βg δ : ℝ → ℝ) (ρ : ℝ) (hβv : ∀ t, 0 ≤ βv t) (hδ : ∀ t, 0 ≤ δ t) (hρ : 0 ≤ ρ)
    (hQ : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (q' m : Fin 2),
      ContDiffOn ℝ ∞ (fun t ↦ Q.g l₂ q' t 0) (Icc a b) ∧
      ContDiffOn ℝ ∞ (fun t ↦ pd m (Q.g l₂ q' t) 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ Q.g l₂ q' t 0) (Icc a b) t| ≤
        βv t * ρ ^ i ∧
        |iteratedDerivWithin i (fun t ↦ pd m (Q.g l₂ q' t) 0) (Icc a b) t| ≤ βg t * ρ ^ i)
    (hX : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd m (X t) 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ pd m (X t) 0) (Icc a b) t| ≤
            δ t * ρ ^ i) :
    (∀ m : Fin 2, ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ pd m (Q.g l₂ s' t) 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ pd m (Q.g l₂ s' t) 0) (Icc a b) t| ≤
            βg t * ρ ^ i) ∧
    (∀ m : Fin 2, ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ (if s' = 0 then -Q.g l₂ 1 t 0 else Q.g l₂ 0 t 0) *
            (N * l₂ * pd m (X t) 0)) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i
        (fun t ↦ (if s' = 0 then -Q.g l₂ 1 t 0 else Q.g l₂ 0 t 0) * (N * l₂ * pd m (X t) 0))
            (Icc a b) t| ≤
        ((2 : ℝ) ^ n * (|N| * Q.L) * (βv t * δ t)) * ρ ^ i) := by
  constructor
  · intro m l₂ hl₂ s'
    exact ⟨(hQ l₂ hl₂ s' m).2.1, fun i hi t ht ↦ ((hQ l₂ hl₂ s' m).2.2 i hi t ht).2⟩
  · intro m l₂ hl₂ s'
    have hl₂' : (l₂ : ℝ) ≤ Q.L := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)
    obtain ⟨v, hvdef, hval⟩ :
        ∃ v : ℝ → ℝ, (∀ t, (if s' = 0 then -Q.g l₂ 1 t 0 else Q.g l₂ 0 t 0) = v t) ∧
        (ContDiffOn ℝ ∞ v (Icc a b) ∧ ∀ i ≤ n, ∀ t ∈ Icc a b,
          |iteratedDerivWithin i v (Icc a b) t| ≤ βv t * ρ ^ i) := by
      by_cases hs : s' = 0
      · exact ⟨fun t ↦ -Q.g l₂ 1 t 0, fun t ↦ by simp [hs],
          timeRows_nodeColumn_ring_s_cyl_3_aux_neg_rows hab
            ⟨(hQ l₂ hl₂ 1 0).1, fun i hi t ht ↦ ((hQ l₂ hl₂ 1 0).2.2 i hi t ht).1⟩⟩
      · exact ⟨fun t ↦ Q.g l₂ 0 t 0, fun t ↦ by simp [hs], (hQ l₂ hl₂ 0 0).1, fun i hi t ht ↦
            ((hQ l₂ hl₂ 0 0).2.2 i hi t ht).1⟩
    obtain ⟨cX, bX⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_cmul_rows hab (N * l₂) _ n _
        (hX m).1 (hX m).2
    have hprod := timeRows_nodeColumn_ring_s_cyl_3_aux_prod_geom hab v (fun t ↦
        N * l₂ * pd m (X t) 0) n
      βv (fun t ↦ |N * l₂| * δ t) ρ hβv hρ hval.1 cX hval.2 (fun i hi t ht ↦
        (bX i hi t ht).trans (le_of_eq (by ring)))
    have e : (fun t ↦ (if s' = 0 then -Q.g l₂ 1 t 0 else Q.g l₂ 0 t 0) * (N * l₂ * pd m (X t) 0)) =
        fun t ↦ v t * (N * l₂ * pd m (X t) 0) := by grind
    rw [e]
    refine ⟨hprod.1, fun i hi t ht ↦ (hprod.2 i hi t ht).trans ?_⟩
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
    rw [abs_mul, Nat.abs_cast]
    have := hβv t; have := hδ t
    have h3 : |N| * l₂ ≤ |N| * Q.L := mul_le_mul_of_nonneg_left hl₂' (abs_nonneg _)
    calc (2 : ℝ) ^ i * (βv t * (|N| * l₂ * δ t)) * ρ ^ i ≤
          2 ^ n * (βv t * (|N| * Q.L * δ t)) * ρ ^ i := by
          gcongr
      _ = _ := by ring

/-- Time rows at the node of the gradient slots of the trigonometric form of `Q₀`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_grad_slots (X : ℝ → R2 → ℝ) (N : ℝ)
    (Q₀ : Analysis.Pres)
    {a b : ℝ} (hab : a < b) (n : ℕ)
    (βv βg δ : ℝ → ℝ) (ρ : ℝ) (hβv : ∀ t, 0 ≤ βv t) (hδ : ∀ t, 0 ≤ δ t) (hρ : 0 ≤ ρ)
    (hQ : ∀ l₂ ∈ Finset.range (Q₀.L + 1), ∀ (q' m : Fin 2),
      ContDiffOn ℝ ∞ (fun t ↦ Q₀.g l₂ q' t 0) (Icc a b) ∧
      ContDiffOn ℝ ∞ (fun t ↦ pd m (Q₀.g l₂ q' t) 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ Q₀.g l₂ q' t 0) (Icc a b) t| ≤
        βv t * ρ ^ i ∧
        |iteratedDerivWithin i (fun t ↦ pd m (Q₀.g l₂ q' t) 0) (Icc a b) t| ≤ βg t * ρ ^ i)
    (hX : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd m (X t) 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ pd m (X t) 0) (Icc a b) t| ≤
            δ t * ρ ^ i) :
    (∀ m : Fin 2, ∀ l₂ ∈ Finset.range ((Layer.omToTrig Q₀).L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ pd m ((Layer.omToTrig Q₀).g l₂ s' t) 0) (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦
            pd m ((Layer.omToTrig Q₀).g l₂ s' t) 0)
            (Icc a b) t| ≤ βg t * ρ ^ i) ∧
    (∀ m : Fin 2, ∀ l₂ ∈ Finset.range ((Layer.omToTrig Q₀).L + 1), ∀ s' : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦
            (if s' = 0 then -(Layer.omToTrig Q₀).g l₂ 1 t 0 else (Layer.omToTrig Q₀).g l₂ 0 t 0) *
            (N * l₂ * pd m (X t) 0))
        (Icc a b) ∧
      ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i
        (fun t ↦
            (if s' = 0 then -(Layer.omToTrig Q₀).g l₂ 1 t 0 else (Layer.omToTrig Q₀).g l₂ 0 t 0) *
            (N * l₂ * pd m (X t) 0)) (Icc a b) t| ≤
        ((2 : ℝ) ^ n * (|N| * Q₀.L) * (βv t * δ t)) * ρ ^ i) := by
  have hpdneg : ∀ (f : R2 → ℝ) (m : Fin 2), pd m (fun x ↦ -f x) 0 = -(pd m f 0) := by
    intro f m
    change fderiv ℝ (-f) 0 (e m) = -(fderiv ℝ f 0 (e m))
    rw [fderiv_neg]; rfl
  apply gradient_slot_rows X N (Layer.omToTrig Q₀) hab n βv βg δ ρ hβv hδ hρ ?_ hX
  intro l hl q m
  change l ∈ Finset.range (Q₀.L + 1) at hl
  by_cases hq : q = 0
  · have hv := timeRows_nodeColumn_ring_s_cyl_3_aux_neg_rows hab
        ⟨(hQ l hl 1 m).1, fun i hi t ht ↦ ((hQ l hl 1 m).2.2 i hi t ht).1⟩
    have hg := timeRows_nodeColumn_ring_s_cyl_3_aux_neg_rows hab
        ⟨(hQ l hl 1 m).2.1, fun i hi t ht ↦ ((hQ l hl 1 m).2.2 i hi t ht).2⟩
    have ev : (fun t ↦ (Layer.omToTrig Q₀).g l q t 0) = fun t ↦ -Q₀.g l 1 t 0 := by
      funext t
      simp [Layer.omToTrig, hq]
    have eg : (fun t ↦ pd m ((Layer.omToTrig Q₀).g l q t) 0) =
        fun t ↦ -(pd m (Q₀.g l 1 t) 0) := by
      funext t
      have : (Layer.omToTrig Q₀).g l q t = fun x ↦ -Q₀.g l 1 t x := by
        funext x
        simp [Layer.omToTrig, hq]
      rw [this, hpdneg]
    rw [ev, eg]
    exact ⟨hv.1, hg.1, fun i hi t ht ↦ ⟨hv.2 i hi t ht, hg.2 i hi t ht⟩⟩
  · have ev : (fun t ↦ (Layer.omToTrig Q₀).g l q t 0) = fun t ↦ Q₀.g l 0 t 0 := by
      funext t
      simp [Layer.omToTrig, hq]
    have eg : (fun t ↦ pd m ((Layer.omToTrig Q₀).g l q t) 0) =
        fun t ↦ pd m (Q₀.g l 0 t) 0 := by
      funext t
      have : (Layer.omToTrig Q₀).g l q t = Q₀.g l 0 t := by
        funext x
        simp [Layer.omToTrig, hq]
      rw [this]
    rw [ev, eg]
    exact hQ l hl 0 m

/-- Row O12 at the node, under its time-row hypotheses: smooth after `t₁` with `j'`-th time
derivatives at most `ν l` times `C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_K3cond (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Cv Cq Cx Lb : ℝ) (hCv : 1 ≤ Cv) (hCq : 1 ≤ Cq) (hCx : 1 ≤ Cx) (hLb : 0 ≤ Lb) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → 0 ≤ bbar →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M →
      ((piece Pr p R Nprev j).om.L : ℝ) ≤ Lb →
      ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤ Lb →
      ((sumTo (pieceFam Pr p R Nprev j) j).om.L : ℝ) ≤ Lb →
      (∀ P ∈ ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set
        Analysis.Pres),
        ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2) →
      (∀ Q ∈ ({(piece Pr p R Nprev j).om,
                  (sumTo (pieceFam Pr p R Nprev j) j).om} : Set Analysis.Pres),
        ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (q' m : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ Q.g l₂ q' s 0) (Icc t₁ B.τ) ∧
                  ContDiffOn ℝ ∞ (fun s ↦ pd m (Q.g l₂ q' s) 0) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ Q.g l₂ q' s 0) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N * l₂| * (Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) ∧
          |iteratedDerivWithin a (fun s ↦ pd m (Q.g l₂ q' s) 0) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N * l₂| * (Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t)) →
      (∀ m : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) t| ≤
                  Cx * Real.log p.N ^ Cx * L ^ a) →
      ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
                  (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
            B.nu κ p.N * l *
              (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
                envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, fun p hpβ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10
  obtain ⟨A0, hA0def⟩ : ∃ A0 : ℝ, A0 =
      16 * (Lb + 1) ^ 4 * (2 : ℝ) ^ m0β * (4 + (2 : ℝ) ^ (m0β + 1)) *
      (Cv * Cq * Cx) * 64 := ⟨_, rfl⟩
  have hA0nn : 0 ≤ A0 := by rw [hA0def]; positivity
  obtain ⟨Cbig, hCbig⟩ : ∃ Cbig : ℝ, Cbig = A0 + (Cv + Cq + Cx + Cg) + 1 := ⟨_, rfl⟩
  have hCbig1 : 1 ≤ Cbig := by rw [hCbig]; nlinarith
  refine ⟨Cbig, hCbig1, ?_⟩
  intro p hpβ κ B R K Nprev hH hA i L hi hL t₁ bbar ht₁ ht₁τ hbbar j _ _ hLb1 hLb2 hLb3 HV HQ HX l q
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have hL1 : 1 ≤ L := hNp1.trans hL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set ρ : ℝ := L + bbar * B.sigma κ with hρ
  have hLρ : L ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hab : t₁ < B.τ := ht₁τ
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ0 : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R 1 t := by
    intro t ht
    have ht' : t ∈ Icc B.tIn B.τ :=
      ⟨le_trans (by linarith [inv_pos.2 (lt_of_lt_of_le one_pos hNp1)]) ht.1, ht.2⟩
    unfold envScale; exact mul_nonneg (mul_nonneg (hA t ht').1 hΘ0.le) (Real.rpow_nonneg hNpos.le _)
  have henv1 : ∀ t, envScale p R 1 t = R.growth t * p.thetaSeed := by
    intro t; unfold envScale; simp
  have hm0 : p.m0 = m0β := by change Nat.floor (1 / (8 * p.β)) - 10 = m0β; rw [hpβ]
  have hZj : (pieceFam Pr p R Nprev j j).om = (piece Pr p R Nprev j).om := by rfl
  have hcol : ∀ s, (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0 =
      (Analysis.Pres.Ppos (Analysis.Pres.add
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om m)
          (fun m ↦ Layer.presGrad R.X p.N m
            (Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om)))
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om m)
          (fun m ↦ Layer.presGrad R.X p.N m
            (Layer.omToTrig (pieceFam Pr p R Nprev j j).om))))).g l q s
            0 := fun s ↦ rfl
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Real.log p.N := ⟨_, rfl⟩
  have hlog1' : 1 ≤ G := by rw [hGdef]; exact hlog1
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t ↦ max 0 (envScale p R 1 t) := ⟨_, rfl⟩
  have hE0 : ∀ t, 0 ≤ E t := fun t ↦ by rw [hE]; exact le_max_left _ _
  have hEeq : ∀ t ∈ Icc t₁ B.τ, E t = envScale p R 1 t := fun t ht ↦ by
    rw [hE]; exact max_eq_right (henv t ht)
  obtain ⟨Apar, hApar⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ |B.nu κ p.N| * (Cv * G ^ Cv * E t) / p.N :=
    ⟨_, rfl⟩
  obtain ⟨Aperp, hAperp⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ |B.nu κ p.N| * (Cv * G ^ Cv * E t) / p.N ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨βQ, hβQ⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ |B.nu κ p.N| * Lb * (Cq * G ^ Cq * E t) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ Cx * G ^ Cx := ⟨_, rfl⟩
  have hGC : ∀ C : ℝ, 0 ≤ C → 1 ≤ G ^ C := fun C hC ↦ Real.one_le_rpow hlog1' hC
  have hApar0 : ∀ t, 0 ≤ Apar t := fun t ↦ by rw [hApar]; have := hE0 t; positivity
  have hAperp0 : ∀ t, 0 ≤ Aperp t := fun t ↦ by rw [hAperp]; have := hE0 t; positivity
  have hβQ0 : ∀ t, 0 ≤ βQ t := fun t ↦ by rw [hβQ]; have := hE0 t; positivity
  have hδ0 : ∀ t, 0 ≤ δ t := fun t ↦ by rw [hδ]; positivity
  have hVshape : ∀ P : Analysis.Pres, P ∈
      ({(piece Pr p R Nprev j).om,
         (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set Analysis.Pres) →
      ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q k : Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Apar t * ρ ^ a ∧
        |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Apar t * ρ ^ a ∧
        |iteratedDerivWithin a (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Aperp t * ρ ^ a ∧
        |iteratedDerivWithin a (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Aperp t * ρ ^ a := by
    intro P hP l₁ hl₁ q k
    obtain ⟨c1, c2, c3, c4, hb⟩ := HV P hP l₁ hl₁ q k
    refine ⟨c1, c2, c3, c4, fun a ha t ht ↦ ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb a ha t ht
    have e1 : |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
        a * envScale p R 1 t) / p.N = Apar t * ρ ^ a := by
      rw [hApar]; simp only []; rw [hEeq t ht, hGdef]; ring
    have e2 : |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
        a * envScale p R 1 t) / p.N ^ 2 = Aperp t * ρ ^ a := by
      rw [hAperp]; simp only []; rw [hEeq t ht, hGdef]; ring
    exact ⟨b1.trans e1.le, b2.trans e1.le, b3.trans e2.le, b4.trans e2.le⟩
  have hQshape : ∀ Q₀ : Analysis.Pres, Q₀ ∈
      ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) j).om} : Set
        Analysis.Pres) →
      (Q₀.L : ℝ) ≤ Lb →
      ∀ l₂ ∈ Finset.range (Q₀.L + 1), ∀ (q' m : Fin 2),
      ContDiffOn ℝ ∞ (fun t ↦ Q₀.g l₂ q' t 0) (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun t ↦ pd m (Q₀.g l₂ q' t) 0) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun t ↦ Q₀.g l₂ q' t 0) (Icc t₁ B.τ) t| ≤
        βQ t * ρ ^ a ∧
        |iteratedDerivWithin a (fun t ↦ pd m (Q₀.g l₂ q' t) 0) (Icc t₁ B.τ) t| ≤ βQ t * ρ ^ a := by
    intro Q₀ hQ₀ hLQ l₂ hl₂ q' m
    obtain ⟨c1, c2, hb⟩ := HQ Q₀ hQ₀ l₂ hl₂ q' m
    refine ⟨c1, c2, fun a ha t ht ↦ ?_⟩
    obtain ⟨b1, b2⟩ := hb a ha t ht
    have hl₂' : (l₂ : ℝ) ≤ Lb :=
      (show (l₂ : ℝ) ≤
          Q₀.L by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)).trans hLQ
    have e : |B.nu κ p.N * l₂| *
        (Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) ≤
        βQ t * ρ ^ a := by
      rw [hβQ]; simp only []; rw [hEeq t ht, abs_mul, Nat.abs_cast, hGdef]
      have h1 : |B.nu κ p.N| * (l₂ : ℝ) ≤ |B.nu κ p.N| * Lb :=
        mul_le_mul_of_nonneg_left hl₂' (abs_nonneg _)
      have h2 : 0 ≤ Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t := by
        have := henv t ht; positivity
      calc |B.nu κ p.N| * (l₂ : ℝ) * (Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^
          a * envScale p R 1 t)
          ≤ |B.nu κ p.N| * Lb * (Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^
            a * envScale p R 1 t) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = _ := by ring
    exact ⟨b1.trans e, b2.trans e⟩
  have hXshape : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd m (R.X t) 0) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun t ↦ pd m (R.X t) 0) (Icc t₁ B.τ) t| ≤
        δ t * ρ ^ a := by
    intro m
    refine ⟨(HX m).1, fun a ha t ht ↦ ((HX m).2 a ha t ht).trans ?_⟩
    rw [hδ]; simp only []; rw [hGdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLρ a) (by positivity)
  have hmemP₁ : (pieceFam Pr p R Nprev j j).om ∈
      ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set
        Analysis.Pres) := by
    rw [hZj]; exact Set.mem_insert _ _
  have hmemP₂ : (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om ∈
      ({(piece Pr p R Nprev j).om,
         (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set Analysis.Pres) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hmemQ₁ : (sumTo (pieceFam Pr p R Nprev j) j).om ∈
      ({(piece Pr p R Nprev j).om,
         (sumTo (pieceFam Pr p R Nprev j) j).om} : Set Analysis.Pres) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hmemQ₂ : (pieceFam Pr p R Nprev j j).om ∈
      ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) j).om} : Set
        Analysis.Pres) := by
    rw [hZj]; exact Set.mem_insert _ _
  have hLP₁ : ((pieceFam Pr p R Nprev j j).om.L : ℝ) ≤ Lb := by rw [hZj]; exact hLb1
  have hLQ₂ : ((pieceFam Pr p R Nprev j j).om.L : ℝ) ≤ Lb := hLP₁
  have hbr : ∀ (P Q₀ : Analysis.Pres),
      P ∈
        ({(piece Pr p R Nprev j).om,
           (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set Analysis.Pres) →
      Q₀ ∈
        ({(piece Pr p R Nprev j).om,
           (sumTo (pieceFam Pr p R Nprev j) j).om} : Set Analysis.Pres) →
      (P.L : ℝ) ≤ Lb → (Q₀.L : ℝ) ≤ Lb →
      ContDiffOn ℝ ∞ (fun t ↦ (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N P m)
        (fun m ↦ Layer.presGrad R.X p.N m (Layer.omToTrig Q₀))).g l q t 0) (Icc t₁ B.τ) ∧
      ∀ k ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin k (fun t ↦ (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N P m)
        (fun m ↦ Layer.presGrad R.X p.N m (Layer.omToTrig Q₀))).g l q t 0) (Icc t₁ B.τ) t| ≤
        8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ k *
          ((2 * (Apar t + Aperp t)) * βQ t +
            (2 * Aperp t) * ((2 : ℝ) ^ i * (|p.N| * Lb) * (βQ t * δ t))) * ρ ^ k := by
    intro P Q₀ hP hQ₀ hLP hLQ
    obtain ⟨hVs, hPs⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_vM_slots B.xc R.X p.N p.M P hab i Apar
        Aperp ρ (hVshape P hP)
    obtain ⟨hCs, hΦs⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_grad_slots R.X p.N Q₀ hab i βQ βQ
        δ ρ hβQ0 hδ0 hρ0
      (hQshape Q₀ hQ₀ hLQ) hXshape
    have hb := timeRows_nodeColumn_ring_s_cyl_3_aux_bracket_rows B.xc R.X p.N p.M P
        (Layer.omToTrig Q₀) l q hab i
      (fun t ↦ 2 * (Apar t + Aperp t)) (fun t ↦ 2 * Aperp t) βQ (fun t ↦
        (2 : ℝ) ^ i * (|p.N| * Q₀.L) * (βQ t * δ t)) ρ
      (fun t ↦ by have := hApar0 t; have := hAperp0 t; positivity) (fun t ↦ by
        have := hAperp0 t; positivity) hβQ0
      (fun t ↦ by
        have := hβQ0 t
        have := hδ0 t
        have : (0 : ℝ) ≤ Q₀.L := Nat.cast_nonneg _
        positivity) hρ0 hVs hPs hCs hΦs
    refine ⟨hb.1, fun k hk t ht ↦ (hb.2 k hk t ht).trans ?_⟩
    have hLQ' : ((Layer.omToTrig Q₀).L : ℝ) ≤ Lb := hLQ
    have := hApar0 t; have := hAperp0 t; have := hβQ0 t; have := hδ0 t
    gcongr
  obtain ⟨c₁, r₁⟩ := hbr _ _ hmemP₁ hmemQ₁ hLP₁ hLb3
  obtain ⟨c₂, r₂⟩ := hbr _ _ hmemP₂ hmemQ₂ hLb2 hLQ₂
  set F : ℕ → ℝ → ℝ := fun k t ↦ 8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ k *
      ((2 * (Apar t + Aperp t)) * βQ t +
        (2 * Aperp t) * ((2 : ℝ) ^ i * (|p.N| * Lb) * (βQ t * δ t))) * ρ ^ k with hF
  have hF0 : ∀ k t, 0 ≤ F k t := fun k t ↦ by
    rw [hF]; have := hApar0 t; have := hAperp0 t; have := hβQ0 t; have := hδ0 t; positivity
  have hcolrows := timeRows_nodeColumn_ring_s_cyl_3_aux_Ppos_add_rows _ _ l q hab i F F hF0 hF0
      ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
  have ecol : (fun s ↦ (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) =
      _ := funext hcol
  rw [ecol]
  refine ⟨hcolrows.1, fun j' hj' t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have ez : (fun s ↦ (Analysis.Pres.Ppos (Analysis.Pres.add
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om m)
          (fun m ↦ Layer.presGrad R.X p.N m
            (Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om)))
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om m)
          (fun m ↦ Layer.presGrad R.X p.N m
            (Layer.omToTrig (pieceFam Pr p R Nprev j j).om))))).g 0 q s
            0) = fun _ ↦ (0 : ℝ) := by
      rfl
    rw [ez, iteratedDerivWithin_const]; simp
  refine (hcolrows.2 j' hj' t ht).trans ?_
  clear hcolrows c₁ c₂ r₁ r₂ hbr hVshape hQshape hXshape HV HQ HX hmemP₁ hmemP₂ hmemQ₁
      hmemQ₂ ecol hcol
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hEt : E t = envScale p R 1 t := hEeq t ht
  have henvt : 0 ≤ envScale p R 1 t := henv t ht
  obtain ⟨Xν, hXν⟩ : ∃ X : ℝ, X = |B.nu κ p.N| * envScale p R 1 t := ⟨_, rfl⟩
  have hXν0 : 0 ≤ Xν := by rw [hXν]; positivity
  have hνG : |B.nu κ p.N| ≤ p.N * G ^ Cg := by
    rw [abs_of_nonneg hν0]
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * G ^ Cg
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    obtain ⟨hA1, -⟩ := hG.Aflat
    have hg1 : 1 ≤ p.gauge Cg := hG.Nprev.1.trans hG.Nprev.2
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    have hgG : p.gauge Cg = G ^ Cg := by rw [hGdef]; rfl
    have h2 : Real.sqrt (κ / B.Aflat) ≤ G ^ Cg := by
      rw [← hgG]
      calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
        _ ≤ p.gauge Cg := by
            rw [Real.sqrt_le_left (le_trans zero_le_one hg1)]; nlinarith only [hg1]
    exact mul_le_mul_of_nonneg_left h2 hNpos.le
  have ht' : t ∈ Icc B.tIn B.τ :=
    ⟨by linarith only [ht₁, ht.1, inv_pos.2 (lt_of_lt_of_le one_pos hNp1)], ht.2⟩
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hA64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    have hAt := hA t ht'
    nlinarith only [hAt.2, hθp0]
  have henv64 : envScale p R 1 t ≤ 64 * p.N ^ (-1 + p.β) := by rw [henv1]; exact hA64
  have hkey : Xν * Xν / p.N ≤ Xν * (64 * G ^ Cg * p.N ^ (-1 + p.β)) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hXν0
    rw [hXν, div_le_iff₀ hNpos]
    calc |B.nu κ p.N| * envScale p R 1 t ≤ (p.N * G ^ Cg) * (64 * p.N ^ (-1 + p.β)) :=
          mul_le_mul hνG henv64 henvt (by positivity)
      _ = 64 * G ^ Cg * p.N ^ (-1 + p.β) * p.N := by ring
  have hAp : Apar t = Cv * G ^ Cv * Xν / p.N := by rw [hApar]; simp only []; rw [hEt, hXν]; ring
  have hApe : Aperp t = Cv * G ^ Cv * Xν / p.N ^ 2 := by
    rw [hAperp]; simp only []; rw [hEt, hXν]; ring
  have hβt : βQ t = Lb * Cq * G ^ Cq * Xν := by rw [hβQ]; simp only []; rw [hEt, hXν]; ring
  have hδt : δ t = Cx * G ^ Cx := by rw [hδ]
  have hNN : p.N ≤ p.N ^ 2 := by nlinarith only [hN1]
  have h2k : (2 : ℝ) ^ j' ≤ 2 ^ m0β := pow_le_pow_right₀ (by norm_num) (hj'.trans (hm0 ▸ hi))
  have h2i : (2 : ℝ) ^ i ≤ 2 ^ m0β := pow_le_pow_right₀ (by norm_num) (hm0 ▸ hi)
  have hGv := hGC Cv (by linarith)
  have hGq := hGC Cq (by linarith)
  have hGx := hGC Cx (by linarith)
  have hGg := hGC Cg hCg
  have hGpow : G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg ≤ G ^ Cbig := by
    have hGpos : 0 < G := by linarith only [hlog1']
    rw [← Real.rpow_add hGpos, ← Real.rpow_add hGpos, ← Real.rpow_add hGpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog1' (by rw [hCbig]; linarith only [hA0nn])
  have hNabs : |p.N| = p.N := abs_of_pos hNpos
  have hmain : F j' t + F j' t ≤ A0 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) * Xν * p.N ^
      (-1 + p.β) * ρ ^ j' := by
    rw [hF]; simp only
    rw [hAp, hApe, hβt, hδt, hNabs]
    have hρk : 0 ≤ ρ ^ j' := pow_nonneg hρ0 _
    have t1 : 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) * (Lb * Cq * G ^ Cq * Xν) ≤
        4 * Cv * Cq * Lb * (G ^ Cv * G ^ Cq) * (Xν * Xν / p.N) := by
      have h1 : Cv * G ^ Cv * Xν / p.N ^ 2 ≤ Cv * G ^ Cv * Xν / p.N :=
        div_le_div_of_nonneg_left (by positivity) hNpos hNN
      calc 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) * (Lb * Cq * G ^ Cq * Xν)
          ≤ 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N) *
            (Lb * Cq * G ^ Cq * Xν) := by gcongr
        _ = 4 * Cv * Cq * Lb * (G ^ Cv * G ^ Cq) * (Xν * Xν / p.N) := by ring
    have t2 : 2 * (Cv * G ^ Cv * Xν / p.N ^ 2) *
        (2 ^ i * (p.N * Lb) * (Lb * Cq * G ^ Cq * Xν * (Cx * G ^ Cx))) =
        2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν * Xν / p.N) := by
      have hN0 : p.N ≠ 0 := hNpos.ne'
      have e1 : Xν / p.N ^ 2 * p.N = Xν / p.N := by field_simp
      calc 2 * (Cv * G ^ Cv * Xν / p.N ^ 2) * (2 ^ i * (p.N * Lb) *
          (Lb * Cq * G ^ Cq * Xν * (Cx * G ^ Cx)))
          = 2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) *
            (Xν * (Xν / p.N ^ 2 * p.N)) := by ring
        _ = _ := by rw [e1]; ring
    rw [t2]
    have hLb2 : Lb ≤ (Lb + 1) ^ 2 := by
      have h : 0 ≤ Lb ^ 2 + Lb + 1 := by positivity
      have e : (Lb + 1) ^ 2 = Lb + (Lb ^ 2 + Lb + 1) := by ring
      rw [e]; exact le_add_of_nonneg_right h
    have hLb2' : Lb ^ 2 ≤ (Lb + 1) ^ 2 :=
      pow_le_pow_left₀ hLb (le_add_of_nonneg_right zero_le_one) 2
    have t1' : 4 * Cv * Cq * Lb * (G ^ Cv * G ^ Cq) * (Xν * Xν / p.N) ≤
        4 * Cv * Cq * Cx * (Lb + 1) ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
          (Xν * (64 * p.N ^ (-1 + p.β))) := by
      have s1 : 4 * Cv * Cq * Lb * (G ^ Cv * G ^ Cq) * (Xν * Xν / p.N) ≤
          4 * Cv * Cq * Lb * (G ^ Cv * G ^ Cq) * (Xν * (64 * G ^ Cg * p.N ^ (-1 + p.β))) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      refine s1.trans ?_
      have e : 4 * Cv * Cq * Lb * (G ^ Cv * G ^ Cq) * (Xν * (64 * G ^ Cg * p.N ^ (-1 + p.β))) =
          (4 * Cv * Cq) * ((1 * Lb * 1) *
            ((G ^ Cv * G ^ Cq * G ^ Cg) * (Xν * (64 * p.N ^ (-1 + p.β))))) := by ring
      have e' : 4 * Cv * Cq * Cx * (Lb + 1) ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
          (Xν * (64 * p.N ^ (-1 + p.β))) =
          (4 * Cv * Cq) * ((Cx * (Lb + 1) ^ 2 * G ^ Cx) *
            ((G ^ Cv * G ^ Cq * G ^ Cg) * (Xν * (64 * p.N ^ (-1 + p.β))))) := by ring
      rw [e, e']
      have hCx0 : 0 ≤ Cx := le_trans zero_le_one hCx
      have hmid : 1 * Lb * 1 ≤ Cx * (Lb + 1) ^ 2 * G ^ Cx :=
        mul_le_mul (mul_le_mul hCx hLb2 hLb hCx0) hGx zero_le_one (by positivity)
      have hrest : 0 ≤ (G ^ Cv * G ^ Cq * G ^ Cg) * (Xν * (64 * p.N ^ (-1 + p.β))) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hrest) (by positivity)
    have t2' : 2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν * Xν / p.N) ≤
        2 * 2 ^ m0β * Cv * Cq * Cx * (Lb + 1) ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
          (Xν * (64 * p.N ^ (-1 + p.β))) := by
      have s1 : 2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν * Xν / p.N) ≤
          2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) *
            (Xν * (64 * G ^ Cg * p.N ^ (-1 + p.β))) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      refine s1.trans ?_
      have e : 2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) *
          (Xν * (64 * G ^ Cg * p.N ^ (-1 + p.β))) =
          (2 ^ i * Lb ^ 2) * (2 * Cv * Cq * Cx * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
            (Xν * (64 * p.N ^ (-1 + p.β)))) := by ring
      have e' : 2 * 2 ^ m0β * Cv * Cq * Cx * (Lb + 1) ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
          (Xν * (64 * p.N ^ (-1 + p.β))) =
          (2 ^ m0β * (Lb + 1) ^ 2) *
            (2 * Cv * Cq * Cx * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
              (Xν * (64 * p.N ^ (-1 + p.β)))) := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul h2i hLb2' (by positivity) (by positivity))
          (by positivity)
    have hpre : 8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ j' ≤ 8 * (Lb + 1) ^ 2 * 2 ^ m0β := by
      have e8 : 8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ j' = 8 * (Lb + 1) ^ 2 * 2 ^ j' := by ring
      rw [e8]; exact mul_le_mul_of_nonneg_left h2k (by positivity)
    obtain ⟨_, _⟩ : ∃ Kq : ℝ, Kq =
        Cv * Cq * Cx * (Lb + 1) ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
        (Xν * (64 * p.N ^ (-1 + p.β))) := ⟨_, rfl⟩
    have hsum : 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) *
        (Lb * Cq * G ^ Cq * Xν) +
        2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν * Xν / p.N) ≤
        (4 + 2 * 2 ^ m0β) * Cv * Cq * Cx * (Lb + 1) ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
          (Xν * (64 * p.N ^ (-1 + p.β))) := by
      linarith
    calc _ = 2 * (8 * (Lb + 1) * (Lb + 1) * 2 ^ j') *
          ((2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) * (Lb * Cq * G ^ Cq * Xν) +
          2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν * Xν / p.N)) *
            ρ ^ j') := by ring
      _ ≤ 2 * (8 * (Lb + 1) ^ 2 * 2 ^ m0β) * (((4 + 2 * 2 ^ m0β) * Cv * Cq * Cx * (Lb + 1) ^ 2 *
          (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) * (Xν * (64 * p.N ^ (-1 + p.β)))) * ρ ^ j') := by
          have hT0 : 0 ≤ (2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) *
              (Lb * Cq * G ^ Cq * Xν) +
              2 * 2 ^ i * Cv * Cq * Cx * Lb ^ 2 * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν * Xν / p.N)) *
                ρ ^ j' := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpre (by norm_num))
              (mul_le_mul_of_nonneg_right hsum hρk) hT0 (by positivity)
      _ = A0 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) * Xν * p.N ^ (-1 + p.β) * ρ ^ j' := by grind
  refine hmain.trans ?_
  rw [hXν, abs_of_nonneg hν0]
  have hA0C : A0 ≤ Cbig := by rw [hCbig]; linarith only [hCv, hCq, hCx, hCg]
  have hrest : 0 ≤ envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j' := by positivity
  calc A0 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) * (B.nu κ p.N * envScale p R 1 t) * p.N ^
        (-1 + p.β) * ρ ^ j'
      = (A0 * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg)) * (B.nu κ p.N * 1) *
        (envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j') := by ring
    _ ≤ (Cbig * G ^ Cbig) * (B.nu κ p.N * l) * (envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j') := by
        apply mul_le_mul_of_nonneg_right _ hrest
        apply mul_le_mul (mul_le_mul hA0C hGpow (by positivity) (le_trans zero_le_one hCbig1))
            (mul_le_mul_of_nonneg_left hl1 hν0)
          (by positivity) (by positivity)
    _ = B.nu κ p.N * l * (Cbig * Real.log p.N ^ Cbig * (L + bbar * B.sigma κ) ^ j' *
        envScale p R 1 t * p.N ^ (-1 + p.β)) := by
        grind

/-- A sum of presentations whose summands have at most `Lm` vorticity modes has at most `Lm`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_3_aux_sumL_le (Z : ℕ → Layer.Pres2) (Lm : ℕ)
    (hZ : ∀ i, (Z (i + 1)).om.L ≤ Lm) :
    ∀ n : ℕ, (sumTo Z n).om.L ≤ Lm := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change (Analysis.Pres.add (Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).om (Z (n + 1)).om).L ≤ Lm
    exact max_le ih (hZ n)

/-- Time rows at the node of row O12 of piece `j`, with the bound
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_cyl_3_aux_K3 (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨Cv, hCv, Nv, hFv⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_F12final g Pr β Cg hCg
  obtain ⟨C1, hC1, N1, hF1⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_pieceJets g Pr β Cg hCg
  obtain ⟨C2, hC2, N2, hF2⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_sumToJets g Pr β Cg hCg
  obtain ⟨Cx, hCx, Nx, hFx⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_dXnode g β Cg
  set Cq : ℝ := max C1 C2
  have hCq1 : 1 ≤ Cq := hC1.trans (le_max_left _ _)
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2)
  set Lb : ℝ := (2 : ℝ) ^ Mβ with hLbdef
  have hLb0 : 0 ≤ Lb := by positivity
  obtain ⟨C, hC, hK⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_K3cond g Pr β Cg hCg Cv Cq Cx Lb
      hCv hCq1 hCx hLb0
  refine ⟨C, hC, max (max Nv Nx) (max N1 N2), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j hj hjM l q
  have hNv : Nv ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hNx : Nx ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hN1 : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hN2 : N2 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hM : p.M = Mβ := by change Nat.ceil (1 / p.β ^ 2) = Mβ; rw [hpβ]
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hG.N_ge
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hbands : ∀ n, 1 ≤ n → ((piece Pr p R Nprev n).om.L : ℝ) ≤ 2 ^ n := fun n hn ↦ by
    exact_mod_cast (piece_bands_ring Pr p R Nprev n hn).2.1
  have hLb1 : ((piece Pr p R Nprev j).om.L : ℝ) ≤ Lb := by
    rw [hLbdef]; exact (hbands j hj).trans (pow_le_pow_right₀ (by norm_num) (hM ▸ hjM))
  have hfam : ∀ i', ((pieceFam Pr p R Nprev j (i' + 1)).om.L) ≤ 2 ^ Mβ := by
    intro i'
    rcases Nat.lt_or_ge j (i' + 1) with h | h
    · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j (i' + 1)).2 h]; exact Nat.zero_le _
    · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j (i' + 1)).1 h]
      have h1 := (piece_bands_ring Pr p R Nprev (i' + 1) (by omega)).2.1
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hLbS : ∀ n, ((sumTo (pieceFam Pr p R Nprev j) n).om.L : ℝ) ≤ Lb := fun n ↦ by
    rw [hLbdef]; exact_mod_cast timeRows_nodeColumn_ring_s_cyl_3_aux_sumL_le _ _ hfam n
  have hmonoQ : ∀ {C' : ℝ}, 1 ≤ C' → C' ≤ Cq → ∀ x : ℝ, 0 ≤ x →
      C' * Real.log p.N ^ C' * x ≤ Cq * Real.log p.N ^ Cq * x := fun hC' hle x hx ↦
    mul_le_mul_of_nonneg_right (node_column_ring_s_asm_4_aux_KlogK hlog1 (by linarith) hle hle) hx
  refine hK p hpβ R K Nprev hH hA i L hi hL t₁ bbar ht₁ ht₁τ hbbar j hj hjM hLb1 (hLbS _) (hLbS _)
    (hFv p hpβ hNv R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j hj hjM) ?_ ?_ l q
  · intro Q hQ l₂ hl₂ q' m
    have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
    have hNp1 : 1 ≤ Nprev := hG.Nprev.1
    have hx : ∀ a, ∀ t ∈ Icc t₁ B.τ, 0 ≤ (L + bbar * B.sigma κ) ^ a * envScale p R 1 t := by
      intro a t ht
      have ht' : t ∈ Icc B.tIn B.τ :=
        ⟨by linarith only [ht₁, ht.1, inv_pos.2 (lt_of_lt_of_le one_pos hNp1)], ht.2⟩
      have hΘ0 : 0 < p.thetaSeed := p.thetaSeed_pos
      have he : 0 ≤ envScale p R 1 t := by
        unfold envScale
        exact mul_nonneg (mul_nonneg (hA t ht').1 hΘ0.le) (Real.rpow_nonneg hNpos.le _)
      have : 0 ≤ L + bbar * B.sigma κ := by nlinarith only [hNp1, hL, hbbar, hσ0]
      positivity
    have regrade : ∀ {C' : ℝ} {y : ℝ} {a : ℕ} {t : ℝ}, t ∈ Icc t₁ B.τ → 1 ≤ C' → C' ≤ Cq →
        y ≤ |B.nu κ p.N * l₂| * (C' * Real.log p.N ^ C' * (L + bbar * B.sigma κ) ^
          a * envScale p R 1 t) →
        y ≤ |B.nu κ p.N * l₂| * (Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^
          a * envScale p R 1 t) := by
      intro C' y a t ht hC' hle hy
      refine hy.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      have := hmonoQ hC' hle _ (hx a t ht)
      calc C' * Real.log p.N ^ C' * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t
          = C' * Real.log p.N ^ C' * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t) := by ring
        _ ≤ Cq * Real.log p.N ^ Cq * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t) := this
        _ = _ := by ring
    rcases hQ with rfl | hQ2
    · obtain ⟨c1, c2, hr⟩ :=
        (hF1 p hpβ hN1 R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j hj hjM l₂ q' m).1
      refine ⟨c1, c2, fun a ha t ht ↦ ?_⟩
      obtain ⟨r1, r2⟩ := hr a (Nat.le_succ_of_le ha) t ht
      exact ⟨regrade ht hC1 (le_max_left _ _) r1, regrade ht hC1 (le_max_left _ _) r2⟩
    · rw [Set.mem_singleton_iff] at hQ2; subst hQ2
      obtain ⟨c1, c2, hr⟩ :=
        (hF2 p hpβ hN2 R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j hj
            hjM j le_rfl l₂ q' m).1
      refine ⟨c1, c2, fun a ha t ht ↦ ?_⟩
      obtain ⟨r1, r2⟩ := hr a (Nat.le_succ_of_le ha) t ht
      exact ⟨regrade ht hC2 (le_max_right _ _) r1, regrade ht hC2 (le_max_right _ _) r2⟩
  · intro m
    obtain ⟨c, hr⟩ := hFx p hpβ hNx R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp m
    exact ⟨c, fun a ha t ht ↦ hr a (Nat.le_succ_of_le ha) t ht⟩

/-- Row G4 at the node written through the swirl gradient `G` and the beyond-frozen velocity slots.
-/
theorem timeRows_nodeColumn_ring_s_cyl_1_aux_G4_eq {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2) (t : ℝ) :
    (Def46r.FtG_frozen B R N Z j).g l s t 0 =
      if l ≤ (Z j).om.L then
        ∑ m : Fin 2, Layer.Background.G B.toBackground t m *
          ∑ q : Fin 2, Layer.requad q ((wSRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0) m)
            ((wCRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0) m) s
      else 0 := by
  have hxi : R.xi N t = N • Layer.gradV (R.X t) 0 := by
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt t)
    have hpd : ∀ i : Fin 2, pd i (R.X t) 0 = R.xiN t i := by
      intro i
      fin_cases i
      · exact h.1
      · exact h.2
    have hg : Layer.gradV (R.X t) 0 = R.xiN t := by
      rw [BoussinesqBlowup.eq_smul_e_add_smul_e (R.xiN t)]
      unfold Layer.gradV
      rw [hpd 0, hpd 1]
    rw [hg]; rfl
  have hw : ∀ m : Fin 2, (wMpres g B.xc M R.X N (R.xi N) (Z j).om m).g l s t 0 =
      if l ≤ (Z j).om.L then
        ∑ q : Fin 2, Layer.requad q ((wSRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0) m)
          ((wCRing g (B.xc t) N l (R.X t) ((Z j).om.g l q t) M 0) m) s
      else 0 := by
    intro m
    unfold wMpres
    simp only [Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.neg, vMpres,
        Layer.uFrPres, max_self]
    by_cases hl : l ≤ (Z j).om.L
    · simp only [hl, ite_true]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← sub_eq_add_neg, node_column_ring_s_asm_3_aux_requad_sub]
      congr 1
      unfold wSRing
      rw [hxi]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [hl, ite_false, add_zero]
  have hG : ∀ m : Fin 2, Layer.Background.G B.toBackground t m = pd m (B.Th t) 0 := by
    intro m; fin_cases m <;> simp [Layer.Background.G, e]
  unfold Def46r.FtG_frozen
  dsimp only [Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun]
  have hL : ∀ m : Fin 2, (wMpres g B.xc M R.X N (R.xi N) (Z j).om m).L = (Z j).om.L := fun m ↦ by
    simp [wMpres, Analysis.Pres.add, vMpres, Layer.uFrPres, Analysis.Pres.neg]
  rw [hL 0, hL 1]
  by_cases hl : l ≤ (Z j).om.L
  · simp only [hl, ite_true]
    rw [hw 0, hw 1, ite_eq_left hl, ite_eq_left hl]
    rw [Fin.sum_univ_two (f := fun m ↦ Layer.Background.G B.toBackground t m * _), hG 0, hG 1]
  · simp only [hl, ite_false, add_zero]

/-- Row G5 at the node, under its time-row hypotheses: smooth after `t₁` with time derivatives at
most `C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_cyl_1_aux_G5cond (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Cv Cq Cx Lb : ℝ) (hCv : 1 ≤ Cv) (hCq : 1 ≤ Cq) (hCx : 1 ≤ Cx) (hLb : 0 ≤ Lb) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → 0 ≤ bbar →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M →
      ((piece Pr p R Nprev j).om.L : ℝ) ≤ Lb →
      ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤ Lb →
      ((piece Pr p R Nprev j).th.L : ℝ) ≤ Lb →
      ((sumTo (pieceFam Pr p R Nprev j) j).th.L : ℝ) ≤ Lb →
      (∀ P ∈ ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set
        Analysis.Pres),
        ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2) →
      (∀ Q ∈ ({(piece Pr p R Nprev j).th,
                  (sumTo (pieceFam Pr p R Nprev j) j).th} : Set Analysis.Pres),
        ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (q' m : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ Q.g l₂ q' s 0) (Icc t₁ B.τ) ∧
                  ContDiffOn ℝ ∞ (fun s ↦ pd m (Q.g l₂ q' s) 0) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ Q.g l₂ q' s 0) (Icc t₁ B.τ) t| ≤
              Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t ∧
          |iteratedDerivWithin a (fun s ↦ pd m (Q.g l₂ q' s) 0) (Icc t₁ B.τ) t| ≤
              Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) →
      (∀ m : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) t| ≤
              Cx * Real.log p.N ^ Cx * L ^ a) →
      ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
              (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
            C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
              (-1 + p.β) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, fun p hpβ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10
  obtain ⟨A0, hA0def⟩ : ∃ A0 : ℝ, A0 =
      16 * (Lb + 1) ^ 4 * (2 : ℝ) ^ m0β * (4 + (2 : ℝ) ^ (m0β + 1)) *
      (Cv * Cq * Cx) * 64 := ⟨_, rfl⟩
  have hA0nn : 0 ≤ A0 := by rw [hA0def]; positivity
  obtain ⟨Cbig, hCbig⟩ : ∃ Cbig : ℝ, Cbig = A0 + (Cv + Cq + Cx + Cg) + 1 := ⟨_, rfl⟩
  have hCbig1 : 1 ≤ Cbig := by rw [hCbig]; nlinarith
  refine ⟨Cbig, hCbig1, ?_⟩
  intro p hpβ κ B R K Nprev hH hA i L hi hL t₁ bbar ht₁ ht₁τ hbbar j _ _ hLb1 hLb2 hLb3
      hLb4 HV HQ HX l q
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have hL1 : 1 ≤ L := hNp1.trans hL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set ρ : ℝ := L + bbar * B.sigma κ with hρ
  have hLρ : L ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hab : t₁ < B.τ := ht₁τ
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ0 : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R 1 t := by
    intro t ht
    have ht' : t ∈ Icc B.tIn B.τ :=
      ⟨le_trans (by linarith [inv_pos.2 (lt_of_lt_of_le one_pos hNp1)]) ht.1, ht.2⟩
    unfold envScale; exact mul_nonneg (mul_nonneg (hA t ht').1 hΘ0.le) (Real.rpow_nonneg hNpos.le _)
  have henv1 : ∀ t, envScale p R 1 t = R.growth t * p.thetaSeed := by
    intro t; unfold envScale; simp
  have hm0 : p.m0 = m0β := by change Nat.floor (1 / (8 * p.β)) - 10 = m0β; rw [hpβ]
  have hZj : (pieceFam Pr p R Nprev j j).om = (piece Pr p R Nprev j).om := by rfl
  have hZjth : (pieceFam Pr p R Nprev j j).th = (piece Pr p R Nprev j).th := by rfl
  have hcol : ∀ s, (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0 =
      (Analysis.Pres.Ppos (Analysis.Pres.add
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om m)
          (fun m ↦ Layer.presGrad R.X p.N m (sumTo (pieceFam Pr p R Nprev j) j).th))
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om m)
          (fun m ↦ Layer.presGrad R.X p.N m (pieceFam Pr p R Nprev j j).th)))).g l q s
            0 := fun s ↦ rfl
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Real.log p.N := ⟨_, rfl⟩
  have hlog1' : 1 ≤ G := by rw [hGdef]; exact hlog1
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t ↦ max 0 (envScale p R 1 t) := ⟨_, rfl⟩
  have hE0 : ∀ t, 0 ≤ E t := fun t ↦ by rw [hE]; exact le_max_left _ _
  have hEeq : ∀ t ∈ Icc t₁ B.τ, E t = envScale p R 1 t := fun t ht ↦ by
    rw [hE]; exact max_eq_right (henv t ht)
  obtain ⟨Apar, hApar⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ |B.nu κ p.N| * (Cv * G ^ Cv * E t) / p.N :=
    ⟨_, rfl⟩
  obtain ⟨Aperp, hAperp⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ |B.nu κ p.N| * (Cv * G ^ Cv * E t) / p.N ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨βQ, hβQ⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ Cq * G ^ Cq * E t := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ Cx * G ^ Cx := ⟨_, rfl⟩
  have hGC : ∀ C : ℝ, 0 ≤ C → 1 ≤ G ^ C := fun C hC ↦ Real.one_le_rpow hlog1' hC
  have hApar0 : ∀ t, 0 ≤ Apar t := fun t ↦ by rw [hApar]; have := hE0 t; positivity
  have hAperp0 : ∀ t, 0 ≤ Aperp t := fun t ↦ by rw [hAperp]; have := hE0 t; positivity
  have hβQ0 : ∀ t, 0 ≤ βQ t := fun t ↦ by rw [hβQ]; have := hE0 t; positivity
  have hδ0 : ∀ t, 0 ≤ δ t := fun t ↦ by rw [hδ]; positivity
  have hVshape : ∀ P : Analysis.Pres, P ∈
      ({(piece Pr p R Nprev j).om,
         (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set Analysis.Pres) →
      ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q k : Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
        (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Apar t * ρ ^ a ∧
        |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Apar t * ρ ^ a ∧
        |iteratedDerivWithin a (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Aperp t * ρ ^ a ∧
        |iteratedDerivWithin a (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤ Aperp t * ρ ^ a := by
    intro P hP l₁ hl₁ q k
    obtain ⟨c1, c2, c3, c4, hb⟩ := HV P hP l₁ hl₁ q k
    refine ⟨c1, c2, c3, c4, fun a ha t ht ↦ ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb a ha t ht
    have e1 : |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
        a * envScale p R 1 t) / p.N = Apar t * ρ ^ a := by
      rw [hApar]; simp only []; rw [hEeq t ht, hGdef]; ring
    have e2 : |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
        a * envScale p R 1 t) / p.N ^ 2 = Aperp t * ρ ^ a := by
      rw [hAperp]; simp only []; rw [hEeq t ht, hGdef]; ring
    exact ⟨b1.trans e1.le, b2.trans e1.le, b3.trans e2.le, b4.trans e2.le⟩
  have hQshape : ∀ Q₀ : Analysis.Pres, Q₀ ∈
      ({(piece Pr p R Nprev j).th, (sumTo (pieceFam Pr p R Nprev j) j).th} : Set
        Analysis.Pres) →
      ∀ l₂ ∈ Finset.range (Q₀.L + 1), ∀ (q' m : Fin 2),
      ContDiffOn ℝ ∞ (fun t ↦ Q₀.g l₂ q' t 0) (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun t ↦ pd m (Q₀.g l₂ q' t) 0) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun t ↦ Q₀.g l₂ q' t 0) (Icc t₁ B.τ) t| ≤
        βQ t * ρ ^ a ∧
        |iteratedDerivWithin a (fun t ↦ pd m (Q₀.g l₂ q' t) 0) (Icc t₁ B.τ) t| ≤ βQ t * ρ ^ a := by
    intro Q₀ hQ₀ l₂ hl₂ q' m
    obtain ⟨c1, c2, hb⟩ := HQ Q₀ hQ₀ l₂ hl₂ q' m
    refine ⟨c1, c2, fun a ha t ht ↦ ?_⟩
    obtain ⟨b1, b2⟩ := hb a ha t ht
    have e : Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t =
        βQ t * ρ ^ a := by
      rw [hβQ]; simp only []; rw [hEeq t ht, hGdef]; ring
    exact ⟨b1.trans e.le, b2.trans e.le⟩
  have hXshape : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd m (R.X t) 0) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun t ↦ pd m (R.X t) 0) (Icc t₁ B.τ) t| ≤
        δ t * ρ ^ a := by
    intro m
    refine ⟨(HX m).1, fun a ha t ht ↦ ((HX m).2 a ha t ht).trans ?_⟩
    rw [hδ]; simp only []; rw [hGdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLρ a) (by positivity)
  have hmemP₁ : (pieceFam Pr p R Nprev j j).om ∈
      ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set
        Analysis.Pres) := by
    rw [hZj]; exact Set.mem_insert _ _
  have hmemP₂ : (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om ∈
      ({(piece Pr p R Nprev j).om,
         (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set Analysis.Pres) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hmemQ₁ : (sumTo (pieceFam Pr p R Nprev j) j).th ∈
      ({(piece Pr p R Nprev j).th,
         (sumTo (pieceFam Pr p R Nprev j) j).th} : Set Analysis.Pres) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hmemQ₂ : (pieceFam Pr p R Nprev j j).th ∈
      ({(piece Pr p R Nprev j).th, (sumTo (pieceFam Pr p R Nprev j) j).th} : Set
        Analysis.Pres) := by
    rw [hZjth]; exact Set.mem_insert _ _
  have hLP₁ : ((pieceFam Pr p R Nprev j j).om.L : ℝ) ≤ Lb := by rw [hZj]; exact hLb1
  have hLQ₂ : ((pieceFam Pr p R Nprev j j).th.L : ℝ) ≤ Lb := by rw [hZjth]; exact hLb3
  have hbr : ∀ (P Q₀ : Analysis.Pres),
      P ∈
        ({(piece Pr p R Nprev j).om,
           (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set Analysis.Pres) →
      Q₀ ∈
        ({(piece Pr p R Nprev j).th,
           (sumTo (pieceFam Pr p R Nprev j) j).th} : Set Analysis.Pres) →
      (P.L : ℝ) ≤ Lb → (Q₀.L : ℝ) ≤ Lb →
      ContDiffOn ℝ ∞ (fun t ↦ (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N P m)
        (fun m ↦ Layer.presGrad R.X p.N m Q₀)).g l q t 0) (Icc t₁ B.τ) ∧
      ∀ k ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin k (fun t ↦ (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N P m)
        (fun m ↦ Layer.presGrad R.X p.N m Q₀)).g l q t 0) (Icc t₁ B.τ) t| ≤
        8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ k *
          ((2 * (Apar t + Aperp t)) * βQ t +
            (2 * Aperp t) * ((2 : ℝ) ^ i * (|p.N| * Lb) * (βQ t * δ t))) * ρ ^ k := by
    intro P Q₀ hP hQ₀ hLP hLQ
    obtain ⟨hVs, hPs⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_vM_slots B.xc R.X p.N p.M P hab i Apar
        Aperp ρ (hVshape P hP)
    obtain ⟨hCs, hΦs⟩ := gradient_slot_rows R.X p.N Q₀ hab i βQ βQ
        δ ρ hβQ0 hδ0 hρ0
      (hQshape Q₀ hQ₀) hXshape
    have hb := timeRows_nodeColumn_ring_s_cyl_3_aux_bracket_rows B.xc R.X p.N p.M P Q₀ l q hab i
      (fun t ↦ 2 * (Apar t + Aperp t)) (fun t ↦ 2 * Aperp t) βQ (fun t ↦
        (2 : ℝ) ^ i * (|p.N| * Q₀.L) * (βQ t * δ t)) ρ
      (fun t ↦ by have := hApar0 t; have := hAperp0 t; positivity) (fun t ↦ by
        have := hAperp0 t; positivity) hβQ0
      (fun t ↦ by
        have := hβQ0 t
        have := hδ0 t
        have : (0 : ℝ) ≤ Q₀.L := Nat.cast_nonneg _
        positivity) hρ0 hVs hPs hCs hΦs
    refine ⟨hb.1, fun k hk t ht ↦ (hb.2 k hk t ht).trans ?_⟩
    have := hApar0 t; have := hAperp0 t; have := hβQ0 t; have := hδ0 t
    gcongr
  obtain ⟨c₁, r₁⟩ := hbr _ _ hmemP₁ hmemQ₁ hLP₁ hLb4
  obtain ⟨c₂, r₂⟩ := hbr _ _ hmemP₂ hmemQ₂ hLb2 hLQ₂
  set F : ℕ → ℝ → ℝ := fun k t ↦ 8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ k *
      ((2 * (Apar t + Aperp t)) * βQ t +
        (2 * Aperp t) * ((2 : ℝ) ^ i * (|p.N| * Lb) * (βQ t * δ t))) * ρ ^ k with hF
  have hF0 : ∀ k t, 0 ≤ F k t := fun k t ↦ by
    rw [hF]; have := hApar0 t; have := hAperp0 t; have := hβQ0 t; have := hδ0 t; positivity
  have hcolrows := timeRows_nodeColumn_ring_s_cyl_3_aux_Ppos_add_rows _ _ l q hab i F F hF0 hF0
      ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
  have ecol : (fun s ↦ (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) =
      _ := funext hcol
  rw [ecol]
  refine ⟨hcolrows.1, fun j' hj' t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with hl0 | _
  · subst hl0
    have ez : (fun s ↦ (Analysis.Pres.Ppos (Analysis.Pres.add
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om m)
          (fun m ↦ Layer.presGrad R.X p.N m (sumTo (pieceFam Pr p R Nprev j) j).th))
        (Analysis.Pres.dot (fun m ↦ vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om m)
          (fun m ↦ Layer.presGrad R.X p.N m (pieceFam Pr p R Nprev j j).th)))).g 0 q s 0) =
            fun _ ↦ (0 : ℝ) := by
      rfl
    rw [ez, iteratedDerivWithin_const]
    have := henv t ht; have := Real.rpow_nonneg hNpos.le (-1 + p.β)
    simp only [ite_self, abs_zero, ge_iff_le]
    positivity
  refine (hcolrows.2 j' hj' t ht).trans ?_
  clear hcolrows c₁ c₂ r₁ r₂ hbr hVshape hQshape hXshape HV HQ HX hmemP₁ hmemP₂ hmemQ₁
      hmemQ₂ ecol hcol
  have hEt : E t = envScale p R 1 t := hEeq t ht
  have henvt : 0 ≤ envScale p R 1 t := henv t ht
  obtain ⟨Xν, hXν⟩ : ∃ X : ℝ, X = |B.nu κ p.N| * envScale p R 1 t := ⟨_, rfl⟩
  have hXν0 : 0 ≤ Xν := by rw [hXν]; positivity
  have hνG : |B.nu κ p.N| ≤ p.N * G ^ Cg := by
    rw [abs_of_nonneg hν0]
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * G ^ Cg
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    obtain ⟨hA1, -⟩ := hG.Aflat
    have hg1 : 1 ≤ p.gauge Cg := hG.Nprev.1.trans hG.Nprev.2
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    have hgG : p.gauge Cg = G ^ Cg := by rw [hGdef]; rfl
    have h2 : Real.sqrt (κ / B.Aflat) ≤ G ^ Cg := by
      rw [← hgG]
      calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
        _ ≤ p.gauge Cg := by
            rw [Real.sqrt_le_left (le_trans zero_le_one hg1)]; nlinarith only [hg1]
    exact mul_le_mul_of_nonneg_left h2 hNpos.le
  have ht' : t ∈ Icc B.tIn B.τ :=
    ⟨by linarith only [ht₁, ht.1, inv_pos.2 (lt_of_lt_of_le one_pos hNp1)], ht.2⟩
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hA64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    have hAt := hA t ht'
    nlinarith only [hAt.2, hθp0]
  have henv64 : envScale p R 1 t ≤ 64 * p.N ^ (-1 + p.β) := by rw [henv1]; exact hA64
  obtain ⟨Ev, hEv⟩ : ∃ X : ℝ, X = envScale p R 1 t := ⟨_, rfl⟩
  have hEv0 : 0 ≤ Ev := by rw [hEv]; exact henvt
  have hAp : Apar t = Cv * G ^ Cv * Xν / p.N := by rw [hApar]; simp only []; rw [hEt, hXν]; ring
  have hApe : Aperp t = Cv * G ^ Cv * Xν / p.N ^ 2 := by
    rw [hAperp]; simp only []; rw [hEt, hXν]; ring
  have hβt : βQ t = Cq * G ^ Cq * Ev := by rw [hβQ]; simp only []; rw [hEt, hEv]
  have hδt : δ t = Cx * G ^ Cx := by rw [hδ]
  have hNN : p.N ≤ p.N ^ 2 := by nlinarith only [hN1]
  have h2k : (2 : ℝ) ^ j' ≤ 2 ^ m0β := pow_le_pow_right₀ (by norm_num) (hj'.trans (hm0 ▸ hi))
  have h2i : (2 : ℝ) ^ i ≤ 2 ^ m0β := pow_le_pow_right₀ (by norm_num) (hm0 ▸ hi)
  have hGv := hGC Cv (by linarith)
  have hGq := hGC Cq (by linarith)
  have hGx := hGC Cx (by linarith)
  have hGg := hGC Cg hCg
  have hGpow : G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg ≤ G ^ Cbig := by
    have hGpos : 0 < G := by linarith only [hlog1']
    rw [← Real.rpow_add hGpos, ← Real.rpow_add hGpos, ← Real.rpow_add hGpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog1' (by rw [hCbig]; linarith only [hA0nn])
  have hNabs : |p.N| = p.N := abs_of_pos hNpos
  have hkey' : Xν / p.N ≤ 64 * G ^ Cg * p.N ^ (-1 + p.β) := by
    rw [hXν, div_le_iff₀ hNpos]
    calc |B.nu κ p.N| * envScale p R 1 t ≤ (p.N * G ^ Cg) * (64 * p.N ^ (-1 + p.β)) :=
          mul_le_mul hνG henv64 henvt (by positivity)
      _ = 64 * G ^ Cg * p.N ^ (-1 + p.β) * p.N := by ring
  have t1 : 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) * (Cq * G ^ Cq * Ev) ≤
      4 * Cv * Cq * (G ^ Cv * G ^ Cq) * (Xν / p.N) * Ev := by
    have h1 : Cv * G ^ Cv * Xν / p.N ^ 2 ≤ Cv * G ^ Cv * Xν / p.N :=
      div_le_div_of_nonneg_left (by positivity) hNpos hNN
    calc 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) * (Cq * G ^ Cq * Ev)
        ≤ 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N) * (Cq * G ^ Cq * Ev) := by gcongr
      _ = 4 * Cv * Cq * (G ^ Cv * G ^ Cq) * (Xν / p.N) * Ev := by ring
  have t2 : 2 * (Cv * G ^ Cv * Xν / p.N ^ 2) *
      (2 ^ i * (p.N * Lb) * (Cq * G ^ Cq * Ev * (Cx * G ^ Cx))) =
      2 * 2 ^ i * Cv * Cq * Cx * Lb * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν / p.N) * Ev := by
    have hN0 : p.N ≠ 0 := hNpos.ne'
    field_simp
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ, Kq = Cv * Cq * Cx * (Lb + 1) * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
      (64 * p.N ^ (-1 + p.β)) * Ev := ⟨_, rfl⟩
  have t1' : 4 * Cv * Cq * (G ^ Cv * G ^ Cq) * (Xν / p.N) * Ev ≤ 4 * Kq := by
    rw [hKq]
    have s1 : 4 * Cv * Cq * (G ^ Cv * G ^ Cq) * (Xν / p.N) * Ev ≤
        4 * Cv * Cq * (G ^ Cv * G ^ Cq) * (64 * G ^ Cg * p.N ^ (-1 + p.β)) * Ev :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey' (by positivity)) hEv0
    refine s1.trans ?_
    have e : 4 * Cv * Cq * (G ^ Cv * G ^ Cq) * (64 * G ^ Cg * p.N ^ (-1 + p.β)) * Ev =
        4 * ((Cv * Cq) * (1 * 1 * 1) * (G ^ Cv * G ^ Cq * G ^ Cg) *
          (64 * p.N ^ (-1 + p.β)) * Ev) := by ring
    have e' : 4 * (Cv * Cq * Cx * (Lb + 1) * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
        (64 * p.N ^ (-1 + p.β)) * Ev) =
        4 * ((Cv * Cq) * (Cx * (Lb + 1) * G ^ Cx) * (G ^ Cv * G ^ Cq * G ^ Cg) *
          (64 * p.N ^ (-1 + p.β)) * Ev) := by ring
    rw [e, e']
    have hmid : 1 * 1 * 1 ≤ Cx * (Lb + 1) * G ^ Cx :=
      mul_le_mul (mul_le_mul hCx (by linarith) zero_le_one (le_trans zero_le_one hCx)) hGx
        zero_le_one (by positivity)
    have : 0 ≤ (G ^ Cv * G ^ Cq * G ^ Cg) * (64 * p.N ^ (-1 + p.β)) * Ev := by positivity
    gcongr
  have t2' : 2 * 2 ^ i * Cv * Cq * Cx * Lb * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν / p.N) * Ev ≤
      2 * 2 ^ m0β * Kq := by
    rw [hKq]
    have s1 : 2 * 2 ^ i * Cv * Cq * Cx * Lb * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν / p.N) * Ev ≤
        2 * 2 ^ i * Cv * Cq * Cx * Lb * (G ^ Cv * G ^ Cq * G ^ Cx) *
          (64 * G ^ Cg * p.N ^ (-1 + p.β)) * Ev :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey' (by positivity)) hEv0
    refine s1.trans ?_
    have e : 2 * 2 ^ i * Cv * Cq * Cx * Lb * (G ^ Cv * G ^ Cq * G ^ Cx) *
        (64 * G ^ Cg * p.N ^ (-1 + p.β)) * Ev =
        (2 ^ i * Lb) * (2 * (Cv * Cq * Cx) * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
          (64 * p.N ^ (-1 + p.β)) * Ev) := by ring
    have e' : 2 * 2 ^ m0β * (Cv * Cq * Cx * (Lb + 1) * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
        (64 * p.N ^ (-1 + p.β)) * Ev) =
        (2 ^ m0β * (Lb + 1)) * (2 * (Cv * Cq * Cx) * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
          (64 * p.N ^ (-1 + p.β)) * Ev) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2i (by linarith) hLb (by positivity))
        (by positivity)
  have hpre : 8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ j' ≤ 8 * (Lb + 1) ^ 2 * 2 ^ m0β := by
    have e8 : 8 * (Lb + 1) * (Lb + 1) * (2 : ℝ) ^ j' = 8 * (Lb + 1) ^ 2 * 2 ^ j' := by ring
    rw [e8]; exact mul_le_mul_of_nonneg_left h2k (by positivity)
  have hmain : F j' t + F j' t ≤
      2 * (8 * (Lb + 1) ^ 2 * 2 ^ m0β) * ((4 + 2 * 2 ^ m0β) * Kq) * ρ ^ j' := by
    rw [hF]; simp only
    rw [hAp, hApe, hβt, hδt, hNabs, t2]
    have hρk : 0 ≤ ρ ^ j' := pow_nonneg hρ0 _
    have hsum : 2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) * (Cq * G ^ Cq * Ev) +
        2 * 2 ^ i * Cv * Cq * Cx * Lb * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν / p.N) * Ev ≤
          (4 + 2 * 2 ^ m0β) * Kq := by
      linarith
    calc _ = 2 * (8 * (Lb + 1) * (Lb + 1) * 2 ^ j') *
          ((2 * (Cv * G ^ Cv * Xν / p.N + Cv * G ^ Cv * Xν / p.N ^ 2) * (Cq * G ^ Cq * Ev) +
          2 * 2 ^ i * Cv * Cq * Cx * Lb * (G ^ Cv * G ^ Cq * G ^ Cx) * (Xν / p.N) * Ev) *
            ρ ^ j') := by ring
      _ ≤ 2 * (8 * (Lb + 1) ^ 2 * 2 ^ m0β) * (((4 + 2 * 2 ^ m0β) * Kq) * ρ ^ j') :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpre (by norm_num))
            (mul_le_mul_of_nonneg_right hsum hρk) (by positivity) (by positivity)
      _ = _ := by ring
  refine hmain.trans ?_
  rw [hKq, hEv]
  have hA0C : A0 ≤ Cbig := by rw [hCbig]; linarith only [hCv, hCq, hCx, hCg]
  have hrest : 0 ≤ envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j' := by positivity
  have hshape : 2 * (8 * (Lb + 1) ^ 2 * 2 ^ m0β) * ((4 + 2 * 2 ^ m0β) *
      (Cv * Cq * Cx * (Lb + 1) * (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
        (64 * p.N ^ (-1 + p.β)) * envScale p R 1 t)) * ρ ^ j' =
      (16 * (Lb + 1) ^ 2 * (Lb + 1) * 2 ^ m0β * (4 + 2 * 2 ^ m0β) * (Cv * Cq * Cx) * 64) *
        (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
        (envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j') := by ring
  rw [hshape]
  have hA0ge : 16 * (Lb + 1) ^ 2 * (Lb + 1) * 2 ^ m0β * (4 + 2 * 2 ^ m0β) * (Cv * Cq * Cx) * 64 ≤
      A0 := by
    rw [hA0def]
    have hL3 : (Lb + 1) ^ 2 * (Lb + 1) ≤ (Lb + 1) ^ 4 := by
      have h1 : 1 ≤ Lb + 1 := by linarith
      have e3 : (Lb + 1) ^ 2 * (Lb + 1) = (Lb + 1) ^ 3 := by ring
      rw [e3]; exact pow_le_pow_right₀ h1 (by norm_num)
    have h42 : (4 : ℝ) + 2 * 2 ^ m0β = 4 + 2 ^ (m0β + 1) := by ring
    rw [h42]
    have e1 : 16 * (Lb + 1) ^ 2 * (Lb + 1) * (2 : ℝ) ^ m0β * (4 + 2 ^ (m0β + 1)) *
        (Cv * Cq * Cx) * 64 =
        ((Lb + 1) ^ 2 * (Lb + 1)) *
          (16 * (2 : ℝ) ^ m0β * (4 + 2 ^ (m0β + 1)) * (Cv * Cq * Cx) * 64) := by ring
    have e2 : 16 * (Lb + 1) ^ 4 * (2 : ℝ) ^ m0β * (4 + (2 : ℝ) ^ (m0β + 1)) * (Cv * Cq * Cx) * 64 =
        ((Lb + 1) ^ 4) * (16 * (2 : ℝ) ^ m0β * (4 + 2 ^ (m0β + 1)) * (Cv * Cq * Cx) * 64) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hL3 (by positivity)
  calc (16 * (Lb + 1) ^ 2 * (Lb + 1) * 2 ^ m0β * (4 + 2 * 2 ^ m0β) * (Cv * Cq * Cx) * 64) *
        (G ^ Cv * G ^ Cq * G ^ Cx * G ^ Cg) *
        (envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j')
      ≤ (Cbig * G ^ Cbig) * (envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j') := by
        apply mul_le_mul_of_nonneg_right _ hrest
        exact mul_le_mul (hA0ge.trans hA0C) hGpow (by positivity) (le_trans zero_le_one hCbig1)
    _ = Cbig * Real.log p.N ^ Cbig * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
        (-1 + p.β) := by
        grind

end Layer
end Ring
end EulerBlowup
