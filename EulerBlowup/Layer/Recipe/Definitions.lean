/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.TaylorSmooth
import Mathlib.Analysis.Calculus.FDeriv.WithLp

public import EulerBlowup.Layer.Recipe.Definitions.Recipe
public import EulerBlowup.Layer.Velocity.Node.Values

/-!
# The quadratic rows at the node

Pointwise bounds at the node for the quadratic rows of the ring forces, the first helpers of the
node column bounds. Products and dot products of presentations are bounded by the double sums of
their slot sizes, and the model-velocity dot gradient bracket is split into its parallel and
perpendicular parts, which bounds rows G5 and O12 at the node (`node_column_ring_s_cyl_2_aux_O12`,
`node_column_ring_s_cyl_2_aux_G5_point`). The Hessian of the phase at the node is at most `4 CX`
(`node_column_ring_s_cyl_2_aux_hess`). The definitions of the recipe, the bands of the pieces and
the vanishing rows are in `EulerBlowup.Layer.Recipe.Definitions.Recipe`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The oscillating part of a presentation has envelopes at most the original ones. -/
private theorem node_column_ring_s_cyl_2_aux_Ppos_abs (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    |(Analysis.Pres.Ppos P).g l s t x| ≤ |P.g l s t x| := by
  unfold Analysis.Pres.Ppos; dsimp only; split_ifs <;> simp

/-- Expansion `(|a0| + |a1|)(|b0| + |b1|)` into four products. -/
private theorem node_column_ring_s_cyl_2_aux_quad4 (a0 a1 b0 b1 : ℝ) :
    (|a0| + |a1|) * (|b0| + |b1|) = |a0 * b0| + |a0 * b1| + |a1 * b0| + |a1 * b1| := by grind

/-- One term of a product of presentations is at most `(|a0| + |a1|)(|b0| + |b1|)`. -/
private theorem node_column_ring_s_cyl_2_aux_mul_term (a0 a1 b0 b1 σ : ℝ)
    (hσ : |σ| ≤ 1) (c1 c2 : Prop)
    [Decidable c1] [Decidable c2] (s : Fin 2) :
    |(if s = 0 then
        ((if c1 then (a0 * b1 + a1 * b0) / 2 else 0) +
            (if c2 then σ * (a0 * b1 - a1 * b0) / 2 else 0))
      else
        ((if c1 then (a1 * b1 - a0 * b0) / 2 else 0) +
            (if c2 then (a1 * b1 + a0 * b0) / 2 else 0)))| ≤
      (|a0| + |a1|) * (|b0| + |b1|) := by
  rw [node_column_ring_s_cyl_2_aux_quad4]
  have h00 := abs_nonneg (a0 * b0); have h01 := abs_nonneg (a0 * b1)
  have h10 := abs_nonneg (a1 * b0); have h11 := abs_nonneg (a1 * b1)
  have hA : |a0 * b1 + a1 * b0| ≤ |a0 * b1| + |a1 * b0| := abs_add_le _ _
  have hB : |a0 * b1 - a1 * b0| ≤ |a0 * b1| + |a1 * b0| := abs_sub _ _
  have hC : |a1 * b1 - a0 * b0| ≤ |a1 * b1| + |a0 * b0| := abs_sub _ _
  have hD : |a1 * b1 + a0 * b0| ≤ |a1 * b1| + |a0 * b0| := abs_add_le _ _
  have hσB : |σ * (a0 * b1 - a1 * b0)| ≤ |a0 * b1| + |a1 * b0| := by
    rw [abs_mul]
    calc |σ| * |a0 * b1 - a1 * b0| ≤ 1 * |a0 * b1 - a1 * b0| :=
          mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hB
  split_ifs <;>
    (refine (abs_add_le _ _).trans ?_
     simp only [abs_div, abs_zero, abs_two]
     linarith)

/-- Pointwise bound on the envelopes of a product of presentations by the double sum of products of
slot sizes. -/
private theorem node_column_ring_s_cyl_2_aux_mul_abs (P Q : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    |(Analysis.Pres.mul P Q).g l s t x| ≤
      ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
        (|P.g l₁ 0 t x| + |P.g l₁ 1 t x|) * (|Q.g l₂ 0 t x| + |Q.g l₂ 1 t x|) := by
  unfold Analysis.Pres.mul; dsimp only
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₁ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₂ _ ↦ ?_)
  have := node_column_ring_s_cyl_2_aux_mul_term (P.g l₁ 0 t x) (P.g l₁ 1 t x)
      (Q.g l₂ 0 t x) (Q.g l₂ 1 t x)
    ((((l₁ : ℤ) - l₂).sign : ℤ) : ℝ) (Layer.abs_int_sign_le_one _) (l₁ + l₂ = l)
    (((l₁ : ℤ) - l₂).natAbs = l) s
  convert this using 2

/-- A product of presentations is additive in its left factor, pointwise. -/
theorem node_column_ring_s_cyl_2_aux_mul_add_left (S A Bp Q : Analysis.Pres) (t : ℝ) (x : R2)
    (hL : S.L = A.L)
    (hL' : Bp.L = A.L) (hg : ∀ (l' : ℕ) (s' : Fin 2), S.g l' s' t x =
      A.g l' s' t x + Bp.g l' s' t x)
    (l : ℕ) (s : Fin 2) :
    (Analysis.Pres.mul S Q).g l s t x = (Analysis.Pres.mul A Q).g l s t x +
      (Analysis.Pres.mul Bp Q).g l s t x := by
  unfold Analysis.Pres.mul; dsimp only
  rw [hL, hL', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [hg l₁ 0, hg l₁ 1]
  split_ifs <;> ring

/-- A product of presentations is additive in its right factor, pointwise. -/
theorem node_column_ring_s_cyl_2_aux_mul_add_right (P S A Bp : Analysis.Pres) (t : ℝ) (x : R2)
    (hL : S.L = A.L)
    (hL' : Bp.L = A.L) (hg : ∀ (l' : ℕ) (s' : Fin 2), S.g l' s' t x =
      A.g l' s' t x + Bp.g l' s' t x)
    (l : ℕ) (s : Fin 2) :
    (Analysis.Pres.mul P S).g l s t x = (Analysis.Pres.mul P A).g l s t x +
      (Analysis.Pres.mul P Bp).g l s t x := by
  unfold Analysis.Pres.mul; dsimp only
  rw [hL, hL', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [hg l₂ 0, hg l₂ 1]
  split_ifs <;> ring

/-- Pointwise scalars pull out of both factors of a product of presentations. -/
theorem node_column_ring_s_cyl_2_aux_mul_scale (P A Q Bq : Analysis.Pres) (t : ℝ) (x : R2) (c d : ℝ)
    (hL : P.L = A.L) (hL' : Q.L = Bq.L)
    (hP : ∀ (l' : ℕ) (s' : Fin 2), P.g l' s' t x = c * A.g l' s' t x)
    (hQ : ∀ (l' : ℕ) (s' : Fin 2), Q.g l' s' t x = d * Bq.g l' s' t x) (l : ℕ) (s : Fin 2) :
    (Analysis.Pres.mul P Q).g l s t x = c * d * (Analysis.Pres.mul A Bq).g l s t x := by
  unfold Analysis.Pres.mul; dsimp only
  rw [hL, hL', Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [hP l₁ 0, hP l₁ 1, hQ l₂ 0, hQ l₂ 1]
  split_ifs <;> ring

/-- Pointwise bound on a dot product of presentations after splitting one factor into a scaled part
and a perpendicular part. -/
private theorem node_column_ring_s_cyl_2_aux_dot_transp (U V Perp Vc : Fin 2 → Analysis.Pres)
    (A Bq : Analysis.Pres)
    (w z : Fin 2 → ℝ) (t : ℝ) (x : R2)
    (hUL : ∀ m, (U m).L = A.L) (hPL : ∀ m, (Perp m).L = A.L)
    (hVL : ∀ m, (V m).L = Bq.L) (hVcL : ∀ m, (Vc m).L = Bq.L)
    (hU : ∀ m (l' : ℕ) (s' : Fin 2), (U m).g l' s' t x = w m * A.g l' s' t x + (Perp m).g l' s' t x)
    (hV : ∀ m (l' : ℕ) (s' : Fin 2), (V m).g l' s' t x = (Vc m).g l' s' t x + z m * Bq.g l' s' t x)
    (hwz : w 0 * z 0 + w 1 * z 1 = 0) (l : ℕ) (s : Fin 2) :
    |(Analysis.Pres.dot U V).g l s t x| ≤
      ∑ m : Fin 2,
        (|w m| * ∑ l₁ ∈ Finset.range (A.L + 1), ∑ l₂ ∈ Finset.range ((Vc m).L + 1),
            (|A.g l₁ 0 t x| + |A.g l₁ 1 t x|) * (|(Vc m).g l₂ 0 t x| + |(Vc m).g l₂ 1 t x|) +
          ∑ l₁ ∈ Finset.range ((Perp m).L + 1), ∑ l₂ ∈ Finset.range ((V m).L + 1),
            (|(Perp m).g l₁ 0 t x| + |(Perp m).g l₁ 1 t x|) *
              (|(V m).g l₂ 0 t x| + |(V m).g l₂ 1 t x|)) := by
  have hsplit : ∀ m, (Analysis.Pres.mul (U m) (V m)).g l s t x =
      w m * (Analysis.Pres.mul A (Vc m)).g l s t x +
        w m * z m * (Analysis.Pres.mul A Bq).g l s t x +
        (Analysis.Pres.mul (Perp m) (V m)).g l s t x := by
    intro m
    have h1 := node_column_ring_s_cyl_2_aux_mul_add_left (U m) ⟨A.L, fun l' s' t' x' ↦
        w m * A.g l' s' t' x'⟩
      (Perp m) (V m) t x (hUL m) (hPL m) (fun l' s' ↦ hU m l' s') l s
    have h2 := node_column_ring_s_cyl_2_aux_mul_add_right ⟨A.L, fun l' s' t' x' ↦
        w m * A.g l' s' t' x'⟩
      (V m) (Vc m) ⟨Bq.L, fun l' s' t' x' ↦ z m * Bq.g l' s' t' x'⟩ t x
        ((hVL m).trans (hVcL m).symm) (hVcL m).symm
      (fun l' s' ↦ hV m l' s') l s
    have h3 := node_column_ring_s_cyl_2_aux_mul_scale ⟨A.L, fun l' s' t' x' ↦
        w m * A.g l' s' t' x'⟩ A
      ⟨Bq.L, fun l' s' t' x' ↦ z m * Bq.g l' s' t' x'⟩ Bq t x (w m) (z m) rfl rfl (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) l s
    have h4 := node_column_ring_s_cyl_2_aux_mul_scale ⟨A.L, fun l' s' t' x' ↦
        w m * A.g l' s' t' x'⟩ A
      (Vc m) (Vc m) t x (w m) 1 rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ by ring) l s
    rw [h1, h2, h3, h4]; ring
  have hdot : (Analysis.Pres.dot U V).g l s t x =
      (Analysis.Pres.mul (U 0) (V 0)).coef l s t x +
        (Analysis.Pres.mul (U 1) (V 1)).coef l s t x := rfl
  have hLL : (Analysis.Pres.mul (U 0) (V 0)).L = (Analysis.Pres.mul (U 1) (V 1)).L := by
    change (U 0).L + (V 0).L = (U 1).L + (V 1).L
    rw [hUL, hUL, hVL, hVL]
  have hbd : ∀ m, |w m * (Analysis.Pres.mul A (Vc m)).g l s t x| +
      |(Analysis.Pres.mul (Perp m) (V m)).g l s t x| ≤
      |w m| * ∑ l₁ ∈ Finset.range (A.L + 1), ∑ l₂ ∈ Finset.range ((Vc m).L + 1),
            (|A.g l₁ 0 t x| + |A.g l₁ 1 t x|) * (|(Vc m).g l₂ 0 t x| + |(Vc m).g l₂ 1 t x|) +
          ∑ l₁ ∈ Finset.range ((Perp m).L + 1), ∑ l₂ ∈ Finset.range ((V m).L + 1),
            (|(Perp m).g l₁ 0 t x| + |(Perp m).g l₁ 1 t x|) *
              (|(V m).g l₂ 0 t x| + |(V m).g l₂ 1 t x|) := by
    intro m
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
        (node_column_ring_s_cyl_2_aux_mul_abs _ _ _ _ _ _) (abs_nonneg _))
      (node_column_ring_s_cyl_2_aux_mul_abs _ _ _ _ _ _)
  rw [hdot, Fin.sum_univ_two]
  unfold Analysis.Pres.coef
  rw [← hLL]
  by_cases hl : l ≤ (Analysis.Pres.mul (U 0) (V 0)).L
  · rw [ite_eq_left hl, ite_eq_left hl, hsplit 0, hsplit 1]
    calc |w 0 * (Analysis.Pres.mul A (Vc 0)).g l s t x +
          w 0 * z 0 * (Analysis.Pres.mul A Bq).g l s t x +
            (Analysis.Pres.mul (Perp 0) (V 0)).g l s t x +
          (w 1 * (Analysis.Pres.mul A (Vc 1)).g l s t x +
            w 1 * z 1 * (Analysis.Pres.mul A Bq).g l s t x +
            (Analysis.Pres.mul (Perp 1) (V 1)).g l s t x)|
        = |(w 0 * (Analysis.Pres.mul A (Vc 0)).g l s t x +
          (Analysis.Pres.mul (Perp 0) (V 0)).g l s t x) +
            (w 1 * (Analysis.Pres.mul A (Vc 1)).g l s t x +
              (Analysis.Pres.mul (Perp 1) (V 1)).g l s t x)| := by
          grind
      _ ≤ |w 0 * (Analysis.Pres.mul A (Vc 0)).g l s t x +
          (Analysis.Pres.mul (Perp 0) (V 0)).g l s t x| +
            |w 1 * (Analysis.Pres.mul A (Vc 1)).g l s t x +
                (Analysis.Pres.mul (Perp 1) (V 1)).g l s t x| :=
              abs_add_le _ _
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (hbd 0)) ((abs_add_le _ _).trans (hbd 1))
  · rw [ite_eq_right hl, ite_eq_right hl, add_zero, abs_zero]
    positivity

/-- `Layer.requad` is additive. -/
theorem node_column_ring_s_cyl_2_aux_requad_add (q : Fin 2) (a a' b b' : ℝ) (s : Fin 2) :
    Layer.requad q (a + a') (b + b') s = Layer.requad q a b s + Layer.requad q a' b' s := by
  unfold Layer.requad; split_ifs <;> ring

/-- `Layer.requad` is homogeneous. -/
theorem node_column_ring_s_cyl_2_aux_requad_smul (q : Fin 2) (c a b : ℝ) (s : Fin 2) :
    Layer.requad q (a * c) (b * c) s = c * Layer.requad q a b s := by
  unfold Layer.requad; split_ifs <;> ring

/-- Pointwise bound at the node on the model-velocity dot gradient bracket, through the parallel and
perpendicular parts of the packet velocity. -/
private theorem node_column_ring_s_cyl_2_aux_bracket {g : RingGeom} (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (Mp : ℕ) (P Q : Analysis.Pres)
    (t : ℝ) (l : ℕ) (s : Fin 2) :
    |(Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g l
        s t 0| ≤
      ∑ m : Fin 2,
        (|perpGrad (X t) 0 m| *
            ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
              (|∑ q : Fin 2, Layer.requad q
                    ((g.radN (xc t) 0)⁻¹ * (N * l₁ *
                      (ARing g (xc t) N (Layer.phiL l₁ (X t)) (P.g l₁ q t) Mp 0).re))
                    ((g.radN (xc t) 0)⁻¹ * (N * l₁ *
                      (ARing g (xc t) N (Layer.phiL l₁ (X t)) (P.g l₁ q t) Mp 0).im)) 0| +
                |∑ q : Fin 2, Layer.requad q
                    ((g.radN (xc t) 0)⁻¹ * (N * l₁ *
                      (ARing g (xc t) N (Layer.phiL l₁ (X t)) (P.g l₁ q t) Mp 0).re))
                    ((g.radN (xc t) 0)⁻¹ * (N * l₁ *
                      (ARing g (xc t) N (Layer.phiL l₁ (X t)) (P.g l₁ q t) Mp 0).im)) 1|) *
              (|pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0|) +
          ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
            (|∑ q : Fin 2, Layer.requad q ((vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
                  ((vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) 0| +
              |∑ q : Fin 2, Layer.requad q ((vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m)
                  ((vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0) m) 1|) *
            (|(Layer.presGrad X N m Q).g l₂ 0 t 0| + |(Layer.presGrad X N m Q).g l₂ 1 t 0|)) := by
  have h := node_column_ring_s_cyl_2_aux_dot_transp
    (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)
    (fun m ↦ ⟨P.L, fun l' s' t' x' ↦ ∑ q : Fin 2, Layer.requad q
      ((vPerpSRing g (xc t') N l' (X t') (P.g l' q t') Mp x') m)
      ((vPerpCRing g (xc t') N l' (X t') (P.g l' q t') Mp x') m) s'⟩)
    (fun m ↦ Layer.presGradCoeff m Q)
    ⟨P.L, fun l' s' t' x' ↦ ∑ q : Fin 2, Layer.requad q
      ((g.radN (xc t') x')⁻¹ * (N * l' *
        (ARing g (xc t') N (Layer.phiL l' (X t')) (P.g l' q t') Mp x').re))
      ((g.radN (xc t') x')⁻¹ * (N * l' *
        (ARing g (xc t') N (Layer.phiL l' (X t')) (P.g l' q t') Mp x').im)) s'⟩
    ⟨Q.L, fun l' s' t' x' ↦ if s' =
      0 then -(Q.g l' 1 t' x' * (N * l')) else Q.g l' 0 t' x' * (N * l')⟩
    (fun m ↦ perpGrad (X t) 0 m) (fun m ↦ pd m (X t) 0) t 0
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ ?_ ?_ l s
  · exact h
  · intro m l' s'
    change (∑ q : Fin 2, Layer.requad q ((vSRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m)
        ((vCRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m) s') = _
    dsimp only
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hS : (vSRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m =
        ((g.radN (xc t) 0)⁻¹ * (N * l' *
          (ARing g (xc t) N (Layer.phiL l' (X t)) (P.g l' q t) Mp 0).re)) *
            perpGrad (X t) 0 m + (vPerpSRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m := by rfl
    have hC : (vCRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m =
        ((g.radN (xc t) 0)⁻¹ * (N * l' *
          (ARing g (xc t) N (Layer.phiL l' (X t)) (P.g l' q t) Mp 0).im)) *
            perpGrad (X t) 0 m + (vPerpCRing g (xc t) N l' (X t) (P.g l' q t) Mp 0) m := by rfl
    rw [hS, hC, node_column_ring_s_cyl_2_aux_requad_add, node_column_ring_s_cyl_2_aux_requad_smul]
  · intro m l' s'
    change (Layer.presGrad X N m Q).g l' s' t 0 = (Layer.presGradCoeff m Q).g l' s' t 0 + _
    fin_cases s' <;> simp [Layer.presGrad, Layer.presGradCoeff] <;> ring
  · rw [perpGrad_apply_zero, perpGrad_apply_one]; ring

/-- Row G5 at the node is bounded by the sum of the bounds of its two brackets. -/
private theorem node_column_ring_s_cyl_2_aux_G5 {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2)
    (t : ℝ) (B₁ B₂ : ℝ)
    (h₁ : |(Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (Z j).om m)
        (fun m ↦ Layer.presGrad R.X N m (sumTo Z j).th)).g l s t 0| ≤ B₁)
    (h₂ : |(Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (sumTo Z (j - 1)).om m)
        (fun m ↦ Layer.presGrad R.X N m (Z j).th)).g l s t 0| ≤ B₂) :
    |(Def46r.FtG_quad B R N Z j).g l s t 0| ≤ B₁ + B₂ := by
  unfold Def46r.FtG_quad Def46r.quadG
  exact (node_column_ring_s_cyl_2_aux_Ppos_abs _ _ _ _ _).trans
    ((node_column_ring_s_cyl_2_aux_add_abs _ _ _ _ _ _).trans (add_le_add h₁ h₂))

/-- Row O12 at the node is bounded by the sum of the bounds of its two brackets. -/
theorem node_column_ring_s_cyl_2_aux_O12 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2)
    (t : ℝ) (B₁ B₂ : ℝ)
    (h₁ : |(Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (Z j).om m)
        (fun m ↦ Layer.presGrad R.X N m (Layer.omToTrig (sumTo Z j).om))).g l s t 0| ≤ B₁)
    (h₂ : |(Analysis.Pres.dot (fun m ↦ vMpres g B.xc M R.X N (sumTo Z (j - 1)).om m)
        (fun m ↦ Layer.presGrad R.X N m (Layer.omToTrig (Z j).om))).g l s t 0| ≤ B₂) :
    |(Def46r.FtO_quad B R N Z j).g l s t 0| ≤ B₁ + B₂ := by
  unfold Def46r.FtO_quad Def46r.quadO
  exact (node_column_ring_s_cyl_2_aux_Ppos_abs _ _ _ _ _).trans
    ((node_column_ring_s_cyl_2_aux_add_abs _ _ _ _ _ _).trans (add_le_add h₁ h₂))

/-- A sum of `requad` values is at most the sum of the absolute values of the inputs. -/
private theorem node_column_ring_s_cyl_2_aux_requad_sum_abs (a b : Fin 2 → ℝ) (s : Fin 2) :
    |∑ q : Fin 2, Layer.requad q (a q) (b q) s| ≤ ∑ q : Fin 2, (|a q| + |b q|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  unfold Layer.requad; split_ifs <;> simp [abs_nonneg]

/-- Pointwise bound on the gradient of a presentation: derivatives of the envelopes plus the
envelopes times `|N l ∂_m X|`. -/
private theorem node_column_ring_s_cyl_2_aux_presGrad_abs (X : ℝ → R2 → ℝ) (N : ℝ) (m : Fin 2)
    (Q : Analysis.Pres) (l : ℕ)
    (s : Fin 2) (t : ℝ) (x : R2) :
    |(Layer.presGrad X N m Q).g l s t x| ≤
      (|pd m (Q.g l 0 t) x| + |pd m (Q.g l 1 t) x|) + (|Q.g l 0 t x| + |Q.g l 1 t x|) * |N * l *
        pd m (X t) x| := by
  have h0 := abs_nonneg (pd m (Q.g l 0 t) x); have h1 := abs_nonneg (pd m (Q.g l 1 t) x)
  have h2 := abs_nonneg (Q.g l 0 t x); have h3 := abs_nonneg (Q.g l 1 t x)
  have h4 := abs_nonneg (N * l * pd m (X t) x)
  unfold Layer.presGrad; dsimp only
  split_ifs
  · calc |pd m (Q.g l 0 t) x - Q.g l 1 t x * (N * l * pd m (X t) x)|
        ≤ |pd m (Q.g l 0 t) x| + |Q.g l 1 t x * (N * l * pd m (X t) x)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; nlinarith
  · calc |pd m (Q.g l 1 t) x + Q.g l 0 t x * (N * l * pd m (X t) x)|
        ≤ |pd m (Q.g l 1 t) x| + |Q.g l 0 t x * (N * l * pd m (X t) x)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; nlinarith

/-- The parallel velocity parts at the node in absolute value, as `|∇^⊥X(0)|` times the amplitude
over `r`. -/
private theorem node_column_ring_s_cyl_2_aux_par_pattern {g : RingGeom} (xc : R2)
    (X : R2 → ℝ) (N : ℝ)
    (l : ℕ) (f : R2 → ℝ) (K : ℕ)
    (m : Fin 2) :
    |perpGrad X 0 m| * |(g.radN xc 0)⁻¹ * (N * l * (ARing g xc N (Layer.phiL l X) f K 0).re)| =
        |vParSRing g xc N l X f K 0 m| ∧
      |perpGrad X 0 m| * |(g.radN xc 0)⁻¹ * (N * l * (ARing g xc N (Layer.phiL l X) f K 0).im)| =
        |vParCRing g xc N l X f K 0 m| := by
  constructor <;> simp [vParSRing, vParCRing, abs_mul, mul_comm]

/-- Refined pointwise bound at the node on the bracket, separating envelope derivatives from the
phase factor. -/
private theorem node_column_ring_s_cyl_2_aux_bracket2 {g : RingGeom} (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ) (N : ℝ)
    (Mp : ℕ) (P Q : Analysis.Pres)
    (t : ℝ) (l : ℕ) (s : Fin 2) :
    |(Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g l
        s t 0| ≤
      ∑ m : Fin 2, ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
        (2 * (∑ q : Fin 2, (|vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
              |vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m|)) *
            (|pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0|) +
          2 * (∑ q : Fin 2, (|vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
              |vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m|)) *
            (|(Layer.presGrad X N m Q).g l₂ 0 t 0| + |(Layer.presGrad X N m Q).g l₂ 1 t 0|)) := by
  refine (node_column_ring_s_cyl_2_aux_bracket xc X N Mp P Q t l s).trans
      (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l₁ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l₂ _ ↦ ?_
  set cS : Fin 2 → ℝ := fun q ↦
    (g.radN (xc t) 0)⁻¹ * (N * l₁ * (ARing g (xc t) N (Layer.phiL l₁ (X t)) (P.g l₁ q t) Mp 0).re)
  set cC : Fin 2 → ℝ := fun q ↦
    (g.radN (xc t) 0)⁻¹ * (N * l₁ * (ARing g (xc t) N (Layer.phiL l₁ (X t)) (P.g l₁ q t) Mp 0).im)
  set pS : Fin 2 → ℝ := fun q ↦ vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m
  set pC : Fin 2 → ℝ := fun q ↦ vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m
  have hw0 := abs_nonneg (perpGrad (X t) 0 m)
  have hD0 : 0 ≤ |pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0| := by positivity
  have hG0 : 0 ≤ |(Layer.presGrad X N m Q).g l₂ 0 t 0| + |(Layer.presGrad X N m Q).g l₂ 1 t 0| := by
    positivity
  have hA : |∑ q : Fin 2, Layer.requad q (cS q) (cC q) 0| + |∑ q :
      Fin 2, Layer.requad q (cS q) (cC q) 1| ≤
      2 * ∑ q : Fin 2, (|cS q| + |cC q|) := by
    have := node_column_ring_s_cyl_2_aux_requad_sum_abs cS cC 0
    have := node_column_ring_s_cyl_2_aux_requad_sum_abs cS cC 1
    linarith
  have hpar : |perpGrad (X t) 0 m| * (2 * ∑ q : Fin 2, (|cS q| + |cC q|)) =
      2 * ∑ q : Fin 2, (|vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
        |vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m|) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨h1, h2⟩ := node_column_ring_s_cyl_2_aux_par_pattern (g := g) (xc t) (X t) N l₁
        (P.g l₁ q t) Mp m
    rw [mul_add, h1, h2]
  have hB : |∑ q : Fin 2, Layer.requad q (pS q) (pC q) 0| + |∑ q :
      Fin 2, Layer.requad q (pS q) (pC q) 1| ≤
      2 * ∑ q : Fin 2, (|pS q| + |pC q|) := by
    have := node_column_ring_s_cyl_2_aux_requad_sum_abs pS pC 0
    have := node_column_ring_s_cyl_2_aux_requad_sum_abs pS pC 1
    linarith
  calc |perpGrad (X t) 0 m| *
          ((|∑ q : Fin 2, Layer.requad q (cS q) (cC q) 0| + |∑ q : Fin 2,
            Layer.requad q (cS q) (cC q) 1|) *
            (|pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0|)) +
        (|∑ q : Fin 2, Layer.requad q (pS q) (pC q) 0| + |∑ q : Fin 2,
          Layer.requad q (pS q) (pC q) 1|) *
          (|(Layer.presGrad X N m Q).g l₂ 0 t 0| + |(Layer.presGrad X N m Q).g l₂ 1 t 0|)
      ≤ |perpGrad (X t) 0 m| * ((2 * ∑ q : Fin 2, (|cS q| + |cC q|)) *
        (|pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0|)) +
        (2 * ∑ q : Fin 2, (|pS q| + |pC q|)) *
          (|(Layer.presGrad X N m Q).g l₂ 0 t 0| + |(Layer.presGrad X N m Q).g l₂ 1 t 0|) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hD0) hw0)
          (mul_le_mul_of_nonneg_right hB hG0)
    _ = _ := by rw [← mul_assoc, hpar]

/-- The Taylor polynomial of degree 1 is the affine function with the value and first derivatives at
0. -/
private theorem node_column_ring_s_cyl_2_aux_tT1_affine (f : R2 → ℝ) :
    Analysis.taylorTrunc 1 f = fun x ↦
      Analysis.mixedPartial 0 0 f 0 + Analysis.mixedPartial 1 0 f 0 * x 0 +
      Analysis.mixedPartial 0 1 f 0 * x 1 := by
  funext x
  simp [Analysis.taylorTrunc, Finset.sum_range_succ]
  ring

/-- Partial derivatives of an affine function. -/
private theorem node_column_ring_s_cyl_2_aux_affine_pd (A Bc Cc : ℝ) (b : Fin 2) (x : R2) :
    pd b (fun y : R2 ↦ A + Bc * y 0 + Cc * y 1) x = Bc * (e b : R2) 0 + Cc * (e b : R2) 1 := by
  have h0 : HasFDerivAt (fun y : R2 ↦ y 0) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x :=
    PiLp.hasFDerivAt_apply 2 x 0
  have h1 : HasFDerivAt (fun y : R2 ↦ y 1) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x :=
    PiLp.hasFDerivAt_apply 2 x 1
  have h : HasFDerivAt (fun y : R2 ↦ A + Bc * y 0 + Cc * y 1)
      (Bc • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        Cc • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x :=
    ((h0.const_mul Bc).const_add A).add (h1.const_mul Cc)
  unfold pd
  rw [h.fderiv]
  simp

/-- Second derivatives of a Taylor polynomial of degree 1 vanish. -/
private theorem node_column_ring_s_cyl_2_aux_tT2 (f : R2 → ℝ) (a b : Fin 2) (x : R2) :
    pd a (pd b (Analysis.taylorTrunc 1 f)) x = 0 := by
  rw [node_column_ring_s_cyl_2_aux_tT1_affine]
  have : pd b (fun y : R2 ↦ Analysis.mixedPartial 0 0 f 0 + Analysis.mixedPartial 1 0 f 0 * y 0 +
      Analysis.mixedPartial 0 1 f 0 * y 1) = fun _ ↦
        Analysis.mixedPartial 1 0 f 0 * (e b : R2) 0 + Analysis.mixedPartial 0 1 f 0 *
          (e b : R2) 1 := by
    funext y; exact node_column_ring_s_cyl_2_aux_affine_pd _ _ _ b y
  rw [this]
  unfold pd
  simp

/-- Under the ring phase hypotheses the Hessian size of the phase at the node is at most `4 CX`. -/
theorem node_column_ring_s_cyl_2_aux_hess (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHypRing X M γ CX ℓ')
    (hℓ : 0 < ℓ') (hCX : 0 ≤ CX) : hessSize X ≤ 4 * CX := by
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := contDiff_of_phaseHypRing X M γ CX ℓ' h
  have hTs : ContDiff ℝ (⊤ : ℕ∞) (Analysis.taylorTrunc 1 X) := Analysis.LA12_iii_tTsmooth_aux3 1 X
  have hn := h.nonlin 2 (by omega)
  have hpow : CX * ℓ' ^ (max (2 - 2) 0) = CX := by simp
  rw [hpow] at hn
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
  have hent : ∀ a b : Fin 2, |pd a (pd b X) 0| ≤ CX := by
    intro a b
    have hw := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hCX hn [a, b] (by simp) 0 h0
    have hd : iteratedPartialDeriv [a, b] (fun x ↦ X x - Analysis.taylorTrunc 1 X x) 0 =
        pd a (pd b X) 0 := by
      have hsub : (fun x ↦ X x - Analysis.taylorTrunc 1 X x) =
          fun x ↦ X x + (-1) * Analysis.taylorTrunc 1 X x := by funext x; ring
      have hTs' : ContDiff ℝ (2 : ℕ) (fun x ↦ (-1) * Analysis.taylorTrunc 1 X x) :=
        contDiff_const.mul (contDiff_infty.mp hTs 2)
      rw [hsub, Analysis.iterPartial_add (n := 2) (contDiff_infty.mp hXs 2) hTs' [a, b] (by simp),
        Analysis.iterPartial_const_mul]
      change pd a (pd b X) 0 + (-1) * pd a (pd b (Analysis.taylorTrunc 1 X)) 0 = _
      rw [node_column_ring_s_cyl_2_aux_tT2]; ring
    rw [hd] at hw
    exact hw
  unfold hessSize
  simp only [Fin.sum_univ_two]
  linarith [hent 0 0, hent 0 1, hent 1 0, hent 1 1]

/-- The swirl envelopes of a sum of pieces are at most the sums of the envelopes of the pieces. -/
theorem node_column_ring_s_cyl_2_aux_sumTo_th_abs (Z : ℕ → Layer.Pres2) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    ∀ n : ℕ, |(sumTo Z n).th.g l s t x| ≤ ∑ i ∈ Finset.range n, |(Z (i + 1)).th.g l s t x|
  | 0 => by simp [sumTo, Layer.Pres2.sum, Layer.Pres2.zero, Analysis.Pres.zero]
  | n + 1 => by
    rw [Finset.sum_range_succ]
    change |(Analysis.Pres.add (Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).th (Z (n + 1)).th).g l s
        t x| ≤ _
    exact (node_column_ring_s_cyl_2_aux_add_abs _ _ _ _ _ _).trans
      (add_le_add (node_column_ring_s_cyl_2_aux_sumTo_th_abs Z l s t x n) le_rfl)

/-- The vorticity envelopes of a sum of pieces are at most the sums of the envelopes of the pieces.
-/
theorem node_column_ring_s_cyl_2_aux_sumTo_om_abs (Z : ℕ → Layer.Pres2) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    ∀ n : ℕ, |(sumTo Z n).om.g l s t x| ≤ ∑ i ∈ Finset.range n, |(Z (i + 1)).om.g l s t x|
  | 0 => by simp [sumTo, Layer.Pres2.sum, Layer.Pres2.zero, Analysis.Pres.zero]
  | n + 1 => by
    rw [Finset.sum_range_succ]
    change |(Analysis.Pres.add (Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).om (Z (n + 1)).om).g l s
        t x| ≤ _
    exact (node_column_ring_s_cyl_2_aux_add_abs _ _ _ _ _ _).trans
      (add_le_add (node_column_ring_s_cyl_2_aux_sumTo_om_abs Z l s t x n) le_rfl)

/-- A derivative of a presentation coefficient is at most that of its envelope. -/
private theorem node_column_ring_s_cyl_2_aux_pd_coef_abs (P : Analysis.Pres) (l : ℕ)
    (s : Fin 2) (t : ℝ)
    (m : Fin 2) (x : R2) :
    |pd m (P.coef l s t) x| ≤ |pd m (P.g l s t) x| := by
  unfold Analysis.Pres.coef
  by_cases h : l ≤ P.L
  · simp [h]
  · have : (fun x ↦ if l ≤ P.L then P.g l s t x else 0) = fun _ ↦ (0 : ℝ) := by funext y; simp [h]
    rw [this]; unfold pd; simp

/-- Derivatives at the node of the swirl envelopes of a sum of pieces are at most the sums for the
pieces. -/
theorem node_column_ring_s_cyl_2_aux_sumTo_th_pd_abs (Z : ℕ → Layer.Pres2) (l : ℕ) (s : Fin 2)
    (t : ℝ) (m : Fin 2)
    (hd : ∀ i, Differentiable ℝ ((Z i).th.g l s t)) :
    ∀ n : ℕ, Differentiable ℝ ((sumTo Z n).th.g l s t) ∧
      |pd m ((sumTo Z n).th.g l s t) 0| ≤ ∑ i ∈ Finset.range n,
          |pd m ((Z (i + 1)).th.g l s t) 0|
  | 0 => by
    refine ⟨?_, ?_⟩
    · change Differentiable ℝ fun _ : R2 ↦ (0 : ℝ)
      exact differentiable_const _
    · change |pd m (fun _ : R2 ↦ (0 : ℝ)) 0| ≤ _
      unfold pd; simp
  | n + 1 => by
    obtain ⟨hdn, hbn⟩ := node_column_ring_s_cyl_2_aux_sumTo_th_pd_abs Z l s t m hd n
    have hc1 : Differentiable ℝ ((Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).th.coef l s t) := by
      unfold Analysis.Pres.coef; split_ifs
      · exact hdn
      · exact differentiable_const _
    have hc2 : Differentiable ℝ ((Z (n + 1)).th.coef l s t) := by
      unfold Analysis.Pres.coef; split_ifs
      · exact hd (n + 1)
      · exact differentiable_const _
    refine ⟨?_, ?_⟩
    · change Differentiable ℝ fun x ↦ (Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).th.coef l s t x +
          (Z (n + 1)).th.coef l s t x
      exact hc1.add hc2
    · rw [Finset.sum_range_succ]
      change |pd m (fun x ↦ (Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).th.coef l s t x +
          (Z (n + 1)).th.coef l s t x) 0| ≤ _
      unfold pd
      rw [fderiv_fun_add (hc1 0) (hc2 0)]
      simp only [add_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (node_column_ring_s_cyl_2_aux_pd_coef_abs _ l s t m 0).trans hbn
      · exact node_column_ring_s_cyl_2_aux_pd_coef_abs _ l s t m 0

/-- Derivatives at the node of the vorticity envelopes of a sum of pieces are at most the sums for
the pieces. -/
theorem node_column_ring_s_cyl_2_aux_sumTo_om_pd_abs (Z : ℕ → Layer.Pres2) (l : ℕ) (s : Fin 2)
    (t : ℝ) (m : Fin 2)
    (hd : ∀ i, Differentiable ℝ ((Z i).om.g l s t)) :
    ∀ n : ℕ, Differentiable ℝ ((sumTo Z n).om.g l s t) ∧
      |pd m ((sumTo Z n).om.g l s t) 0| ≤ ∑ i ∈ Finset.range n,
          |pd m ((Z (i + 1)).om.g l s t) 0|
  | 0 => by
    refine ⟨?_, ?_⟩
    · change Differentiable ℝ fun _ : R2 ↦ (0 : ℝ)
      exact differentiable_const _
    · change |pd m (fun _ : R2 ↦ (0 : ℝ)) 0| ≤ _
      unfold pd; simp
  | n + 1 => by
    obtain ⟨hdn, hbn⟩ := node_column_ring_s_cyl_2_aux_sumTo_om_pd_abs Z l s t m hd n
    have hc1 : Differentiable ℝ ((Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).om.coef l s t) := by
      unfold Analysis.Pres.coef; split_ifs
      · exact hdn
      · exact differentiable_const _
    have hc2 : Differentiable ℝ ((Z (n + 1)).om.coef l s t) := by
      unfold Analysis.Pres.coef; split_ifs
      · exact hd (n + 1)
      · exact differentiable_const _
    refine ⟨?_, ?_⟩
    · change Differentiable ℝ fun x ↦ (Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).om.coef l s t x +
          (Z (n + 1)).om.coef l s t x
      exact hc1.add hc2
    · rw [Finset.sum_range_succ]
      change |pd m (fun x ↦ (Layer.Pres2.sum (fun i ↦ Z (i + 1)) n).om.coef l s t x +
          (Z (n + 1)).om.coef l s t x) 0| ≤ _
      unfold pd
      rw [fderiv_fun_add (hc1 0) (hc2 0)]
      simp only [add_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (node_column_ring_s_cyl_2_aux_pd_coef_abs _ l s t m 0).trans hbn
      · exact node_column_ring_s_cyl_2_aux_pd_coef_abs _ l s t m 0

/-- Size of the bracket at the node: at most `32 (P.L + 1)(Q.L + 1)(Vpar D + Vperp (D + G0 Ξ))` from
bounds on the velocity parts, envelopes and phase gradient. -/
private theorem node_column_ring_s_cyl_2_aux_bracket_size {g : RingGeom} (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ)
    (N : ℝ) (Mp : ℕ) (P Q : Analysis.Pres)
    (t : ℝ) (l : ℕ) (s : Fin 2) (Vpar Vperp D G0 Ξ : ℝ) (hVpar : 0 ≤ Vpar)
    (hVperp : 0 ≤ Vperp) (hD : 0 ≤ D)
    (hG0 : 0 ≤ G0)
    (hpar : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q m : Fin 2),
      |vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
          |vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| ≤ Vpar)
    (hperp : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
          |vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| ≤ Vperp)
    (hQd : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (s' m : Fin 2), |pd m (Q.g l₂ s' t) 0| ≤ D)
    (hQ0 : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (s' : Fin 2), |Q.g l₂ s' t 0| ≤ G0)
    (hX : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (m : Fin 2), |N * l₂ * pd m (X t) 0| ≤ Ξ) :
    |(Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g l
        s t 0| ≤
      32 * (P.L + 1) * (Q.L + 1) * (Vpar * D + Vperp * (D + G0 * Ξ)) := by
  refine (node_column_ring_s_cyl_2_aux_bracket2 xc X N Mp P Q t l s).trans ?_
  have hterm : ∀ (m : Fin 2), ∀ l₁ ∈ Finset.range (P.L + 1), ∀ l₂ ∈ Finset.range (Q.L + 1),
      (2 * (∑ q : Fin 2, (|vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
              |vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m|)) *
            (|pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0|) +
          2 * (∑ q : Fin 2, (|vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
              |vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m|)) *
            (|(Layer.presGrad X N m Q).g l₂ 0 t 0| + |(Layer.presGrad X N m Q).g l₂ 1 t 0|)) ≤
        16 * (Vpar * D + Vperp * (D + G0 * Ξ)) := by
    intro m l₁ hl₁ l₂ hl₂
    have h1 : ∑ q : Fin 2, (|vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
        |vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m|) ≤ 2 * Vpar := by
      rw [Fin.sum_univ_two]; linarith [hpar l₁ hl₁ 0 m, hpar l₁ hl₁ 1 m]
    have h2 : ∑ q : Fin 2, (|vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
        |vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m|) ≤ 2 * Vperp := by
      rw [Fin.sum_univ_two]; linarith [hperp l₁ hl₁ 0 m, hperp l₁ hl₁ 1 m]
    have h3 : |pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0| ≤ 2 * D := by grind
    have hq : (|Q.g l₂ 0 t 0| + |Q.g l₂ 1 t 0|) * |N * l₂ * pd m (X t) 0| ≤ (2 * G0) * Ξ :=
      mul_le_mul (by linarith [hQ0 l₂ hl₂ 0, hQ0 l₂ hl₂ 1]) (hX l₂ hl₂ m) (abs_nonneg _)
        (by positivity)
    have e0 := (node_column_ring_s_cyl_2_aux_presGrad_abs X N m Q l₂ 0 t 0).trans (add_le_add h3 hq)
    have e1 := (node_column_ring_s_cyl_2_aux_presGrad_abs X N m Q l₂ 1 t 0).trans (add_le_add h3 hq)
    have h4 : |(Layer.presGrad X N m Q).g l₂ 0 t 0| + |(Layer.presGrad X N m Q).g l₂ 1 t 0| ≤
        (2 * D + 2 * G0 * Ξ) + (2 * D + 2 * G0 * Ξ) := add_le_add e0 e1
    have hs3 : 0 ≤ |pd m (Q.g l₂ 0 t) 0| + |pd m (Q.g l₂ 1 t) 0| := by positivity
    have hs4 : 0 ≤ |(Layer.presGrad X N m Q).g l₂ 0 t 0| +
        |(Layer.presGrad X N m Q).g l₂ 1 t 0| := by
      positivity
    have p1 := mul_le_mul h1 h3 hs3 (by positivity : (0 : ℝ) ≤ 2 * Vpar)
    have p2 := mul_le_mul h2 h4 hs4 (by positivity : (0 : ℝ) ≤ 2 * Vperp)
    nlinarith [p1, p2, mul_nonneg hVpar hD, mul_nonneg hVperp hD]
  calc ∑ m : Fin 2, ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), _
      ≤ ∑ m : Fin 2, ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1),
          16 * (Vpar * D + Vperp * (D + G0 * Ξ)) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l₁ hl₁ ↦ Finset.sum_le_sum fun l₂ hl₂ ↦
          hterm m l₁ hl₁ l₂ hl₂
    _ = 32 * (P.L + 1) * (Q.L + 1) * (Vpar * D + Vperp * (D + G0 * Ξ)) := by cas

/-- The bracket at the node is at most `96 (Lb + 1)³ A³ g² (ν' / N) μ'` when the envelopes carry a
factor `μ'`. -/
theorem node_column_ring_s_cyl_2_aux_quad_close_mu {g : RingGeom} (xc : ℝ → R2) (X : ℝ → R2 → ℝ)
    (N : ℝ) (Mp : ℕ) (P Q : Analysis.Pres)
    (t : ℝ) (l : ℕ) (s : Fin 2) (A 𝔤 Lb ν' μ' : ℝ) (hA : 1 ≤ A) (h𝔤 : 0 ≤ 𝔤) (hN : 1 ≤ N)
    (hν : 0 ≤ ν') (hμ : 0 ≤ μ')
    (hLP : (P.L : ℝ) ≤ Lb) (hLQ : (Q.L : ℝ) ≤ Lb)
    (hpar : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q m : Fin 2),
      |vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
          |vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| ≤
        ν' * (A * 𝔤) / N)
    (hperp : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
          |vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| ≤
        ν' * (A * 𝔤) / N ^ 2)
    (hQd : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (s' m : Fin 2), |pd m (Q.g l₂ s' t) 0| ≤ μ' * (A * 𝔤))
    (hQ0 : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (s' : Fin 2), |Q.g l₂ s' t 0| ≤ μ' * (A * 𝔤))
    (hX : ∀ (m : Fin 2), |pd m (X t) 0| ≤ A) :
    |(Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g l
        s t 0| ≤
      96 * (Lb + 1) ^ 3 * A ^ 3 * 𝔤 ^ 2 * (ν' / N) * μ' := by
  have hN0 : 0 < N := by linarith
  have hP0 : (0 : ℝ) ≤ P.L := Nat.cast_nonneg _
  have hLb : 0 ≤ Lb := hP0.trans hLP
  have hΞ : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (m : Fin 2), |N * l₂ * pd m (X t) 0| ≤
      A * N * (Lb + 1) := by
    intro l₂ hl₂ m
    have hl : (l₂ : ℝ) ≤ Lb := by
      have := Finset.mem_range.mp hl₂
      have : (l₂ : ℝ) ≤ Q.L := by exact_mod_cast (by omega : l₂ ≤ Q.L)
      linarith
    rw [abs_mul, abs_mul, abs_of_pos hN0, abs_of_nonneg (Nat.cast_nonneg l₂)]
    calc N * l₂ * |pd m (X t) 0| ≤ N * (Lb + 1) * A :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hN0.le) (hX m) (abs_nonneg _)
            (by positivity)
      _ = A * N * (Lb + 1) := by ring
  have h := node_column_ring_s_cyl_2_aux_bracket_size (g := g) xc X N Mp P Q t l s
      (ν' * (A * 𝔤) / N)
    (ν' * (A * 𝔤) / N ^ 2) (μ' * (A * 𝔤)) (μ' * (A * 𝔤)) (A * N * (Lb + 1)) (by positivity)
      (by positivity)
    (by positivity) (by positivity) hpar hperp hQd hQ0 hΞ
  refine h.trans ?_
  have hin : ν' * (A * 𝔤) / N * (μ' * (A * 𝔤)) +
        ν' * (A * 𝔤) / N ^ 2 * (μ' * (A * 𝔤) + μ' * (A * 𝔤) * (A * N * (Lb + 1))) ≤
      3 * (Lb + 1) * A ^ 3 * 𝔤 ^ 2 * (ν' / N) * μ' := by
    have e1 : ν' * (A * 𝔤) / N * (μ' * (A * 𝔤)) = A ^ 2 * 𝔤 ^ 2 * (ν' / N) * μ' := by field_simp
    have e2 : ν' * (A * 𝔤) / N ^ 2 * (μ' * (A * 𝔤) * (A * N * (Lb + 1))) =
        (Lb + 1) * A ^ 3 * 𝔤 ^ 2 * (ν' / N) * μ' := by field_simp
    have e3 : ν' * (A * 𝔤) / N ^ 2 * (μ' * (A * 𝔤)) = A ^ 2 * 𝔤 ^ 2 * (ν' / N) * μ' / N := by
      field_simp
    have hbase : 0 ≤ A ^ 2 * 𝔤 ^ 2 * (ν' / N) * μ' := by positivity
    have h3 : A ^ 2 * 𝔤 ^ 2 * (ν' / N) * μ' / N ≤ A ^ 2 * 𝔤 ^ 2 * (ν' / N) * μ' :=
      div_le_self hbase hN
    have h4 : A ^ 2 * 𝔤 ^ 2 * (ν' / N) * μ' ≤ (Lb + 1) * A ^ 3 * 𝔤 ^ 2 * (ν' / N) * μ' := by
      have : A ^ 2 ≤ (Lb + 1) * A ^ 3 := by
        calc A ^ 2 = 1 * (A ^ 2 * 1) := by ring
          _ ≤ (Lb + 1) * (A ^ 2 * A) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hA (by positivity)) (by positivity)
              (by positivity)
          _ = (Lb + 1) * A ^ 3 := by ring
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 𝔤 ^ 2 * (ν' / N) * μ' by positivity)
      nlinarith
    rw [mul_add (ν' * (A * 𝔤) / N ^ 2), e1, e2, e3]
    linarith
  have hbands : (32 : ℝ) * (P.L + 1) * (Q.L + 1) ≤ 32 * (Lb + 1) ^ 2 := by nlinarith
  have hin0 : 0 ≤ ν' * (A * 𝔤) / N * (μ' * (A * 𝔤)) +
      ν' * (A * 𝔤) / N ^ 2 * (μ' * (A * 𝔤) + μ' * (A * 𝔤) * (A * N * (Lb + 1))) := by positivity
  calc (32 : ℝ) * (P.L + 1) * (Q.L + 1) *
        (ν' * (A * 𝔤) / N * (μ' * (A * 𝔤)) +
          ν' * (A * 𝔤) / N ^ 2 * (μ' * (A * 𝔤) + μ' * (A * 𝔤) * (A * N * (Lb + 1))))
      ≤ 32 * (Lb + 1) ^ 2 * (3 * (Lb + 1) * A ^ 3 * 𝔤 ^ 2 * (ν' / N) * μ') :=
        mul_le_mul hbands hin hin0 (by positivity)
    _ = 96 * (Lb + 1) ^ 3 * A ^ 3 * 𝔤 ^ 2 * (ν' / N) * μ' := by ring

/-- The bracket at the node is at most `96 (Lb + 1)³ A³ g² (ν' / N)`. -/
private theorem node_column_ring_s_cyl_2_aux_quad_close {g : RingGeom} (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ)
    (N : ℝ) (Mp : ℕ) (P Q : Analysis.Pres)
    (t : ℝ) (l : ℕ) (s : Fin 2) (A 𝔤 Lb ν' : ℝ) (hA : 1 ≤ A) (h𝔤 : 0 ≤ 𝔤) (hN : 1 ≤ N) (hν : 0 ≤ ν')
    (hLP : (P.L : ℝ) ≤ Lb) (hLQ : (Q.L : ℝ) ≤ Lb)
    (hpar : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q m : Fin 2),
      |vParSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
          |vParCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| ≤
        ν' * (A * 𝔤) / N)
    (hperp : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| +
          |vPerpCRing g (xc t) N l₁ (X t) (P.g l₁ q t) Mp 0 m| ≤
        ν' * (A * 𝔤) / N ^ 2)
    (hQd : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (s' m : Fin 2), |pd m (Q.g l₂ s' t) 0| ≤ A * 𝔤)
    (hQ0 : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (s' : Fin 2), |Q.g l₂ s' t 0| ≤ A * 𝔤)
    (hX : ∀ (m : Fin 2), |pd m (X t) 0| ≤ A) :
    |(Analysis.Pres.dot (fun m ↦ vMpres g xc Mp X N P m) (fun m ↦ Layer.presGrad X N m Q)).g l
        s t 0| ≤
      96 * (Lb + 1) ^ 3 * A ^ 3 * 𝔤 ^ 2 * (ν' / N) := by
  have h := node_column_ring_s_cyl_2_aux_quad_close_mu (g := g) xc X N Mp P Q t l s A 𝔤 Lb ν' 1 hA
      h𝔤 hN hν zero_le_one
    hLP hLQ hpar hperp (by simpa only [one_mul] using hQd) (by simpa only [one_mul] using hQ0) hX
  simpa only [mul_one] using h

/-- Row G5 at the node is at most `192 (Lb + 1)³ A³ g² (ν' / N)`. -/
theorem node_column_ring_s_cyl_2_aux_G5_point {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) (A 𝔤 Lb ν' : ℝ) (hA : 1 ≤ A) (h𝔤 : 0 ≤ 𝔤) (hN : 1 ≤ N) (hν : 0 ≤ ν')
    (hL1 : ((Z j).om.L : ℝ) ≤ Lb) (hL2 : ((sumTo Z j).th.L : ℝ) ≤ Lb)
    (hL3 : ((sumTo Z (j - 1)).om.L : ℝ) ≤ Lb) (hL4 : ((Z j).th.L : ℝ) ≤ Lb)
    (hpar1 : ∀ l₁ ∈ Finset.range ((Z j).om.L + 1), ∀ (q m : Fin 2),
      |vParSRing g (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| +
        |vParCRing g (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| ≤ ν' * (A * 𝔤) / N)
    (hperp1 : ∀ l₁ ∈ Finset.range ((Z j).om.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing g (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| +
        |vPerpCRing g (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| ≤ ν' * (A * 𝔤) / N ^ 2)
    (hpar2 : ∀ l₁ ∈ Finset.range ((sumTo Z (j - 1)).om.L + 1), ∀ (q m : Fin 2),
      |vParSRing g (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| +
        |vParCRing g (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| ≤
            ν' * (A * 𝔤) / N)
    (hperp2 : ∀ l₁ ∈ Finset.range ((sumTo Z (j - 1)).om.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing g (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| +
        |vPerpCRing g (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| ≤
          ν' * (A * 𝔤) / N ^ 2)
    (hQd1 : ∀ l₂ ∈ Finset.range ((sumTo Z j).th.L + 1), ∀ (s' m : Fin 2),
      |pd m ((sumTo Z j).th.g l₂ s' t) 0| ≤ A * 𝔤)
    (hQ01 : ∀ l₂ ∈ Finset.range ((sumTo Z j).th.L + 1), ∀ (s' : Fin 2),
      |(sumTo Z j).th.g l₂ s' t 0| ≤ A * 𝔤)
    (hQd2 : ∀ l₂ ∈ Finset.range ((Z j).th.L + 1), ∀ (s' m : Fin 2),
          |pd m ((Z j).th.g l₂ s' t) 0| ≤ A * 𝔤)
    (hQ02 : ∀ l₂ ∈ Finset.range ((Z j).th.L + 1), ∀ (s' : Fin 2), |(Z j).th.g l₂ s' t 0| ≤ A * 𝔤)
    (hX : ∀ (m : Fin 2), |pd m (R.X t) 0| ≤ A) :
    |(Def46r.FtG_quad B R N Z j).g l s t 0| ≤ 192 * (Lb + 1) ^ 3 * A ^ 3 * 𝔤 ^ 2 * (ν' / N) := by
  have h1 := node_column_ring_s_cyl_2_aux_quad_close (g := g) B.xc R.X N M (Z j).om
      (sumTo Z j).th t l s
    A 𝔤 Lb ν' hA h𝔤 hN hν hL1 hL2 hpar1 hperp1 hQd1 hQ01 hX
  have h2 := node_column_ring_s_cyl_2_aux_quad_close (g := g) B.xc R.X N M
      (sumTo Z (j - 1)).om (Z j).th t l s
    A 𝔤 Lb ν' hA h𝔤 hN hν hL3 hL4 hpar2 hperp2 hQd2 hQ02 hX
  have := node_column_ring_s_cyl_2_aux_G5 (g := g) R N Z j l s t _ _ h1 h2
  linarith

/-- The bound of `node_column_ring_s_cyl_2_aux_G5_point` with the layer sizes put in, absorbed into
a power of `log N` times `θ_seed growth N ^ (-1 + β)`. -/
theorem node_column_ring_s_cyl_2_aux_G5_absorb (p : Layer.LayerParams) (Cg Cw Lb ν gr : ℝ)
    (hCg : 0 ≤ Cg) (hCw : 1 ≤ Cw)
    (hLb : 0 ≤ Lb) (hlog : 1 ≤ Real.log p.N) (hN : 1 ≤ p.N) (hgr : 0 ≤ gr)
    (hamp : gr * p.thetaSeed ≤ 64 * p.thetaPark) (hnu : 0 ≤ ν ∧ ν ≤ p.N * p.gauge Cg) :
    192 * (Lb + 1) ^ 3 * (Cw * Real.log p.N ^ Cw) ^ 3 * (gr * p.thetaSeed) ^ 2 * (ν / p.N) ≤
      (12288 * (Lb + 1) ^ 3 * Cw ^ 3 + 3 * Cw + Cg) * Real.log p.N ^
        (12288 * (Lb + 1) ^ 3 * Cw ^ 3 + 3 * Cw + Cg) *
        p.thetaSeed * gr * p.N ^ (-1 + p.β) := by
  have hNpos : 0 < p.N := by linarith
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hg : 0 ≤ gr * p.thetaSeed := mul_nonneg hgr hts
  have hpark : p.thetaPark = p.N ^ (-1 + p.β) := rfl
  have hνN : ν / p.N ≤ Real.log p.N ^ Cg := by
    rw [div_le_iff₀ hNpos]; unfold Layer.LayerParams.gauge at hnu; linarith [hnu.2]
  have hνN0 : 0 ≤ ν / p.N := div_nonneg hnu.1 hNpos.le
  have hA3 : (Cw * Real.log p.N ^ Cw) ^ 3 = Cw ^ 3 * Real.log p.N ^ (3 * Cw) := by
    rw [mul_pow, ← Real.rpow_natCast (Real.log p.N ^ Cw) 3, ← Real.rpow_mul hlog0]
    push_cast
    ring_nf
  have hg2 : (gr * p.thetaSeed) ^ 2 ≤ gr * p.thetaSeed * (64 * p.N ^ (-1 + p.β)) := by nlinarith
  set K0 : ℝ := 12288 * (Lb + 1) ^ 3 * Cw ^ 3 + 3 * Cw + Cg with hK0
  have hK0a : 12288 * (Lb + 1) ^ 3 * Cw ^ 3 ≤ K0 := by rw [hK0]; nlinarith
  have hK0e : 3 * Cw + Cg ≤ K0 := by
    rw [hK0]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Lb + 1) 3,
        pow_nonneg (by linarith : (0 : ℝ) ≤ Cw) 3]
  have hK00 : 0 ≤ K0 := by linarith [hK0e]
  have hlogs : Real.log p.N ^ (3 * Cw) * Real.log p.N ^ Cg ≤ Real.log p.N ^ K0 := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog hK0e
  calc 192 * (Lb + 1) ^ 3 * (Cw * Real.log p.N ^ Cw) ^ 3 * (gr * p.thetaSeed) ^ 2 * (ν / p.N)
      ≤ 192 * (Lb + 1) ^ 3 * (Cw ^ 3 * Real.log p.N ^ (3 * Cw)) *
        (gr * p.thetaSeed * (64 * p.N ^ (-1 + p.β))) *
          Real.log p.N ^ Cg := by
        rw [hA3]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg2 (by positivity)) hνN hνN0 (by positivity)
    _ = (12288 * (Lb + 1) ^ 3 * Cw ^ 3) * (Real.log p.N ^ (3 * Cw) * Real.log p.N ^ Cg) *
          (p.thetaSeed * gr * p.N ^ (-1 + p.β)) := by ring
    _ ≤ K0 * Real.log p.N ^ K0 * (p.thetaSeed * gr * p.N ^ (-1 + p.β)) :=
        mul_le_mul (mul_le_mul hK0a hlogs (by positivity) hK00) le_rfl (by positivity)
          (by positivity)
    _ = K0 * Real.log p.N ^ K0 * p.thetaSeed * gr * p.N ^ (-1 + p.β) := by ring

end Layer
end Ring
end EulerBlowup
