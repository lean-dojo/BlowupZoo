/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.TailWeights
public import DeGregorio.Certificates.Residual.Convolution.GlobalRemainder

/-!
# The continuum contribution to IF1 between one and five

The certified raw derivative bound is sufficient away from zero. Bounding the
weight on each whole cell and integrating the squared midpoint distance retains
the factor `h³/12`. Both finite sums use the existing checked data.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines CAS.Continuum
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The normalized candidate square is integrable on every subinterval of `[0,5]`. -/
theorem intervalIntegrable_normalized_sq {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 5)
    (hb : b ∈ Icc (0 : ℝ) 5) :
    IntervalIntegrable (fun x ↦ candidateLeftNormalizedResidual x ^ 2) volume a b := by
  have h : IntervalIntegrable (fun x ↦ candidateLeftNormalizedResidual x ^ 2)
      volume (0 : ℝ) 5 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      memLp_candidateLeftNormalizedResidual.integrable_sq
  exact h.mono_set (by simpa using uIcc_subset_Icc ha hb)

/-- Every tail panel lies wholly between one and five. -/
private theorem tailPanel_endpoints (i : Fin 3200) :
    referenceMesh.panelLeft (tailPanel i) ∈ Icc (1 : ℝ) 5 ∧
      referenceMesh.panelRight (tailPanel i) ∈ Icc (1 : ℝ) 5 := by
  have hi : (i.val : ℝ) ≤ 3199 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  simp only [tailPanel, referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Fin.val_castAdd,
    Fin.val_natAdd, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mem_Icc]
  constructor <;> constructor <;> linarith

/-- The tail weight is exactly the reciprocal fourth power of the panel's left endpoint. -/
private theorem tailWeight_eq (i : Fin 3200) :
    (tailWeight (tailPanel i).val : ℝ) = 1 / (referenceMesh.panelLeft (tailPanel i)) ^ 4 := by
  have hi : 800 + i.val < 4000 := by omega
  simp only [tailWeight, tailPanel, Fin.val_castAdd, Fin.val_natAdd,
    Nat.le_add_right, hi, and_self, ↓reduceIte, referenceMesh, StrictKnotMesh.panelLeft,
    StrictKnotMesh.knot, Fin.val_castSucc, Rat.cast_pow, Rat.cast_div,
    Rat.cast_ofNat, Nat.cast_add, Nat.cast_ofNat]
  cas

/-- A tail cell's continuum integral is bounded using the raw derivative certificate. -/
private theorem integral_normalized_sq_tailPanel_le (i : Fin 3200) :
    (∫ x in referenceMesh.panelLeft (tailPanel i)..referenceMesh.panelRight (tailPanel i),
      candidateLeftNormalizedResidual x ^ 2) ≤
        (tailWeight (tailPanel i).val : ℝ) *
          (7 * (1 / 800) *
            candidatePanelResidual (tailPanel i) (referenceMidpointQ (tailPanel i)) ^ 2 +
              (7 / 6) * (1 / 80) ^ 2 * (1 / 800) ^ 3 / 12) := by
  let j := tailPanel i
  let a := referenceMesh.panelLeft j
  let b := referenceMesh.panelRight j
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) (tailPanel_endpoints i).1.1
  have hab : a < b := by
    have h := referenceMesh_panel_width j
    change b - a = 1 / 800 at h
    linarith
  have hm : (a + b) / 2 = (referenceMidpointQ j : ℝ) := by
    simp only [a, b, referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      referenceMidpointQ, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat]
    cas
  have hf : IntervalIntegrable (fun x ↦ candidatePanelResidual j x ^ 2) volume a b :=
    ((continuous_candidatePanelResidual j).pow 2).intervalIntegrable a b
  have hraw : (∫ x in a..b, candidatePanelResidual j x ^ 2) ≤
      7 * (1 / 800) * candidatePanelResidual j (referenceMidpointQ j) ^ 2 +
        (7 / 6) * (1 / 80) ^ 2 * (1 / 800) ^ 3 / 12 := by
    have h := integral_sq_le_of_midpoint_bound (g := candidatePanelResidual j)
      (A := 7) (B := (7 / 6) * (1 / 80) ^ 2) (C := 0) hab.le hf (by
        intro x hx
        have hv := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le
          (fun y hy ↦ (hasDerivAt_candidatePanelResidual j hy).differentiableAt)
          (C := (1 / 80 : ℝ)) (fun y hy ↦ by
            simpa only [Real.norm_eq_abs] using abs_deriv_candidatePanelResidual_le j hy)
          (show (a + b) / 2 ∈ Ioo a b by constructor <;> linarith) hx
        simp only [Real.norm_eq_abs] at hv
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hv 2
        rw [mul_pow, sq_abs, sq_abs] at hsq
        nlinarith [sq_nonneg (6 * candidatePanelResidual j ((a + b) / 2) -
          (candidatePanelResidual j x - candidatePanelResidual j ((a + b) / 2)))])
    have hwidth : b - a = 1 / 800 := referenceMesh_panel_width j
    simpa only [hm, hwidth, zero_mul, add_zero] using h
  have hn := intervalIntegrable_normalized_sq
    (show a ∈ Icc (0 : ℝ) 5 from ⟨ha.le, (tailPanel_endpoints i).1.2⟩)
    (show b ∈ Icc (0 : ℝ) 5 from
      ⟨ha.le.trans hab.le, (tailPanel_endpoints i).2.2⟩)
  have hcmp := intervalIntegral.integral_mono_on_of_le_Ioo hab.le hn
    (hf.div_const (a ^ 4)) (fun x hx ↦ ?_)
  · rw [intervalIntegral.integral_div] at hcmp
    have hd := div_le_div_of_nonneg_right hraw (pow_nonneg ha.le 4)
    rw [tailWeight_eq]
    exact hcmp.trans (hd.trans_eq (by dsimp only [j, a]; cas))
  · rw [candidateLeftNormalizedResidual_eq_panel j (Ioo_subset_Icc_self hx), div_pow]
    have hpow : a ^ 4 ≤ (x ^ 2) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ ha.le hx.1.le 4
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos ha 4) hpow

/-- The tail of the candidate IF1 integral is at most `10⁻¹¹`. -/
theorem integral_normalized_sq_one_five_le :
    (∫ x in (1 : ℝ)..5, candidateLeftNormalizedResidual x ^ 2) ≤ 1 / 10 ^ 11 := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 3200)
    (a := fun k ↦ (800 + (k : ℝ)) / 800)
    (f := fun x ↦ candidateLeftNormalizedResidual x ^ 2) (μ := volume) (fun k hk ↦ by
      have hk' : (k : ℝ) ≤ 3199 := by exact_mod_cast Nat.le_of_lt_succ hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      apply intervalIntegrable_normalized_sq <;> constructor <;>
        push_cast <;> linarith)
  rw [Finset.sum_range] at hsum
  have hl (i : Fin 3200) :
      (800 + (i.val : ℝ)) / 800 = referenceMesh.panelLeft (tailPanel i) := by
    simp [tailPanel, referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot]
  have hr (i : Fin 3200) :
      (800 + ((i.val + 1 : ℕ) : ℝ)) / 800 =
        referenceMesh.panelRight (tailPanel i) := by
    simp [tailPanel, referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot, add_assoc]
  simp only [hl, hr] at hsum
  norm_num at hsum
  rw [← hsum]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ integral_normalized_sq_tailPanel_le i)
  have hs := tail_midpoint_square_sum_le
  have hw := sum_tailWeight_le
  simp_rw [mul_add] at h
  rw [Finset.sum_add_distrib] at h
  have he :
      (∑ i : Fin 3200, (tailWeight (tailPanel i).val : ℝ) *
        (7 * (1 / 800) *
          candidatePanelResidual (tailPanel i) (referenceMidpointQ (tailPanel i)) ^ 2)) =
        7 * ((1 / 800) * (∑ i : Fin 3200, (tailWeight (tailPanel i).val : ℝ) *
          candidatePanelResidual (tailPanel i) (referenceMidpointQ (tailPanel i)) ^ 2)) := by
    calc
      _ = ∑ i : Fin 3200, (7 * (1 / 800) : ℝ) *
          ((tailWeight (tailPanel i).val : ℝ) *
            candidatePanelResidual (tailPanel i) (referenceMidpointQ (tailPanel i)) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  rw [he, ← Finset.sum_mul] at h
  norm_num at h hs hw ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
