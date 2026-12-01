/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Integration.DerivativeEnergy
public import DeGregorio.Certificates.Residual.Enclosures.MidpointTable
public import DeGregorio.Certificates.Residual.Quadrature.LogSquareBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (bare `cas` interval-integral route)

/-!
# Integrated midpoint variation at the support endpoint

The support logarithm is unbounded on the last cell, but its square is
integrable there. We integrate that cell separately. On the remaining cells,
the midpoint estimate reduces the sum to the integral of `(10 - x)⁻²`.
The rational support term uses the exact second moment of each cell.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

private def shiftedLogSquarePrimitive (c x : ℝ) : ℝ :=
  logSquarePrimitive x - 2 * c * (x * Real.log x - x) + c ^ 2 * x

private theorem continuousOn_shiftedLogSquarePrimitive (c : ℝ) :
    ContinuousOn (shiftedLogSquarePrimitive c) (Ici 0) :=
  (continuousOn_logSquarePrimitive_nonneg.sub
    ((Real.continuous_mul_log.sub continuous_id).const_mul (2 * c)).continuousOn).add
      (continuous_const.mul continuous_id).continuousOn

private theorem hasDerivAt_shiftedLogSquarePrimitive (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (shiftedLogSquarePrimitive c) ((Real.log x - c) ^ 2) x := by
  unfold shiftedLogSquarePrimitive logSquarePrimitive
  cas using hx

private theorem memLp_support_log {a b : ℝ} (hab : a ≤ b) :
    MemLp (fun x : ℝ ↦ Real.log (10 - x)) 2 (volume.restrict (Ioc a b)) := by
  have heq : (fun x : ℝ ↦ Real.log (10 - x)) = fun x ↦ Real.log (x - 10) := by
    funext x
    rw [show 10 - x = -(x - 10) by ring, Real.log_neg_eq_log]
  rw [heq]
  exact memLp_log_sub hab 10

private theorem integral_log_sub_const_sq {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    (∫ x in 0..h, (Real.log x - c) ^ 2) = shiftedLogSquarePrimitive c h := by
  have hm : MemLp (fun x : ℝ ↦ Real.log x) 2 (volume.restrict (Ioc 0 h)) := by
    simpa only [sub_zero] using memLp_log_sub hh 0
  have hi : IntervalIntegrable (fun x : ℝ ↦ (Real.log x - c) ^ 2) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).2
      (hm.sub (memLp_const c)).integrable_sq
  simpa only [shiftedLogSquarePrimitive, logSquarePrimitive, Real.log_zero,
    zero_mul, mul_zero, sub_zero, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh
      ((continuousOn_shiftedLogSquarePrimitive c).mono Icc_subset_Ici_self)
      (fun x hx ↦ hasDerivAt_shiftedLogSquarePrimitive c hx.1.ne') hi

private theorem integral_endpoint_log_midpoint_sq_le {h : ℝ} (hh : 0 < h) :
    (∫ x in 10 - h..10,
      |Real.log (10 - x) - Real.log (h / 2)| ^ 2) ≤ 2 * h := by
  simp_rw [sq_abs]
  rw [intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ (Real.log x - Real.log (h / 2)) ^ 2) 10]
  simp only [sub_self, sub_sub_cancel]
  rw [integral_log_sub_const_sq hh.le]
  have hlog : Real.log (h / 2) = Real.log h - Real.log 2 :=
    Real.log_div hh.ne' (by norm_num)
  have hlo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hhi : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have heq : shiftedLogSquarePrimitive (Real.log (h / 2)) h =
      h * (Real.log 2 ^ 2 - 2 * Real.log 2 + 2) := by
    unfold shiftedLogSquarePrimitive logSquarePrimitive
    rw [hlog]
    ring
  rw [heq]
  have hs : Real.log 2 ^ 2 ≤ 2 * Real.log 2 := by nlinarith
  nlinarith

private theorem support_midpoint_eq (i : Fin 8000) :
    (referenceMesh.panelLeft i + referenceMesh.panelRight i) / 2 =
      (referenceMidpointQ i : ℝ) := by
  norm_num [StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
    referenceMesh, referenceMidpointQ]
  ring

private theorem hasDerivAt_support_log {x : ℝ} (hx : x < 10) :
    HasDerivAt (fun y : ℝ ↦ Real.log (10 - y)) (-(10 - x)⁻¹) x := by
  have hp : 0 < 10 - x := by linarith
  cas using hp

private theorem intervalIntegrable_support_reciprocal_sq {a b : ℝ}
    (hab : a ≤ b) (hb : b < 10) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / (10 - x) ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro x hx
  exact continuousWithinAt_const.div
    ((continuousWithinAt_const.sub continuousWithinAt_id).pow 2)
    (pow_ne_zero 2 (by linarith [hx.2]))

private theorem integral_support_reciprocal_sq {a b : ℝ}
    (hab : a ≤ b) (hb : b < 10) :
    (∫ x in a..b, 1 / (10 - x) ^ 2) = (10 - b)⁻¹ - (10 - a)⁻¹ := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · intro x hx
    exact (continuousWithinAt_const.sub continuousWithinAt_id).inv₀
      (by change 10 - x ≠ 0; linarith [hx.2])
  · intro x hx
    have hp : 0 < 10 - x := by linarith [hx.2]
    cas using hp
  · exact intervalIntegrable_support_reciprocal_sq hab hb

private theorem integral_regular_support_log_sq_le {a b : ℝ}
    (hab : a < b) (hb : b < 10) :
    (∫ x in a..b, |Real.log (10 - x) - Real.log (10 - (a + b) / 2)| ^ 2) ≤
      (b - a) ^ 2 / 8 * ∫ x in a..b, 1 / (10 - x) ^ 2 := by
  have hc : ContinuousOn (fun x : ℝ ↦ -(10 - x)⁻¹) (Icc a b) := by
    intro x hx
    exact ((continuousWithinAt_const.sub continuousWithinAt_id).inv₀
      (by change 10 - x ≠ 0; linarith [hx.2])).neg
  have hm : MemLp (fun x : ℝ ↦ -(10 - x)⁻¹) 2 (volume.restrict (Ioc a b)) :=
    hc.memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have heq : deriv (fun x : ℝ ↦ Real.log (10 - x)) =ᵐ[volume.restrict (Ioc a b)]
      (fun x ↦ -(10 - x)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hasDerivAt_support_log (hx.2.trans_lt hb)).deriv
  have he := (memLp_congr_ae heq).2 hm
  have h := integral_sub_midpoint_sq_le_deriv_energy hab
    (fun x hx ↦ (hasDerivAt_support_log (hx.2.trans hb)).differentiableAt)
    (memLp_support_log hab.le) he
  have hi : (∫ x in a..b, deriv (fun y : ℝ ↦ Real.log (10 - y)) x ^ 2) =
      ∫ x in a..b, 1 / (10 - x) ^ 2 := by
    simp only [intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
    simp only [neg_sq, inv_pow, one_div]
  simpa only [sq_abs, hi] using h

private theorem integral_midpoint_ratio_sq {a b : ℝ} :
    (∫ x in a..b, (x - (a + b) / 2) ^ 2 / (10 - (a + b) / 2) ^ 2) =
      (b - a) ^ 3 / (12 * (10 - (a + b) / 2) ^ 2) := by
  rw [intervalIntegral.integral_div]
  have h : (∫ x in a..b, (x - (a + b) / 2) ^ 2) = (b - a) ^ 3 / 12 := by
    cas
  rw [h, div_div]

private theorem integral_regular_midpoint_ratio_sq_le {a b : ℝ}
    (hab : a < b) (hb : b < 10) :
    (∫ x in a..b, (x - (a + b) / 2) ^ 2 / (10 - (a + b) / 2) ^ 2) ≤
      (b - a) ^ 2 / 12 * ∫ x in a..b, 1 / (10 - x) ^ 2 := by
  rw [integral_midpoint_ratio_sq, integral_support_reciprocal_sq hab.le hb]
  have ha : 0 < 10 - a := by linarith
  have hb' : 0 < 10 - b := by linarith
  have hden : (10 - a) * (10 - b) ≤ (10 - (a + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (b - a)]
  have heq : (10 - b)⁻¹ - (10 - a)⁻¹ =
      (b - a) / ((10 - a) * (10 - b)) := by
    cas using ha.ne' hb'.ne'
  rw [heq]
  calc
    _ ≤ (b - a) ^ 3 / (12 * ((10 - a) * (10 - b))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hden (by norm_num)
    _ = _ := by cas using ha.ne' hb'.ne'

private theorem regular_panel_right_lt (i : Fin 7999) :
    referenceMesh.panelRight i.castSucc < 10 := by
  have hi : (i.val : ℝ) < 7999 := by exact_mod_cast i.isLt
  simp only [StrictKnotMesh.panelRight, StrictKnotMesh.knot, referenceMesh,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  linarith

private theorem sum_integral_regular_support_reciprocal_sq :
    (∑ i : Fin 7999,
      ∫ x in referenceMesh.panelLeft i.castSucc..referenceMesh.panelRight i.castSucc,
        1 / (10 - x) ^ 2) = 7999 / 10 := by
  have hint (k : ℕ) (hk : k < 7999) :
      IntervalIntegrable (fun x : ℝ ↦ 1 / (10 - x) ^ 2)
        volume ((k : ℝ) / 800) ((k + 1 : ℕ) / 800) := by
    have hk' : (k : ℝ) < 7999 := by exact_mod_cast hk
    apply intervalIntegrable_support_reciprocal_sq
    · push_cast
      linarith
    · push_cast
      linarith
  have hs := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [Finset.sum_range] at hs
  have he : (∑ i : Fin 7999,
      ∫ x in referenceMesh.panelLeft i.castSucc..referenceMesh.panelRight i.castSucc,
        1 / (10 - x) ^ 2) =
      ∫ x in (0 : ℝ)..(7999 / 800 : ℝ), 1 / (10 - x) ^ 2 := by
    simpa only [StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot, referenceMesh, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_zero, zero_div, Nat.cast_ofNat] using hs
  rw [he, integral_support_reciprocal_sq (by norm_num) (by norm_num)]
  norm_num

/-- The total squared support-log variation on all 8000 cells is at most `1/320`.
The last cell is handled by an integrable logarithmic primitive. -/
theorem sum_integral_support_log_midpoint_sq_le :
    (∑ i : Fin 8000,
      ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
        |Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))| ^ 2) ≤
      1 / 320 := by
  have hregular :
      (∑ i : Fin 7999,
        ∫ x in referenceMesh.panelLeft i.castSucc..referenceMesh.panelRight i.castSucc,
          |Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i.castSucc : ℝ))| ^ 2) ≤
        (1 / 800 : ℝ) ^ 2 / 8 * (7999 / 10) := by
    calc
      _ ≤ ∑ i : Fin 7999, (1 / 800 : ℝ) ^ 2 / 8 *
          ∫ x in referenceMesh.panelLeft i.castSucc..referenceMesh.panelRight i.castSucc,
            1 / (10 - x) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := integral_regular_support_log_sq_le
          (referenceMesh.panelLeft_lt_panelRight i.castSucc) (regular_panel_right_lt i)
        rwa [support_midpoint_eq, referenceMesh_panel_width] at h
      _ = _ := by
        rw [← Finset.mul_sum, sum_integral_regular_support_reciprocal_sq]
  have hlast :
      (∫ x in referenceMesh.panelLeft (Fin.last 7999)..referenceMesh.panelRight (Fin.last 7999),
        |Real.log (10 - x) -
          Real.log (10 - (referenceMidpointQ (Fin.last 7999) : ℝ))| ^ 2) ≤ 1 / 400 := by
    have h := integral_endpoint_log_midpoint_sq_le (by norm_num : (0 : ℝ) < 1 / 800)
    norm_num [StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      referenceMesh, referenceMidpointQ] at h ⊢
    exact h
  rw [Fin.sum_univ_castSucc]
  linarith

/-- Summing the exact cell second moments gives the support-ratio budget `1/1600`. -/
theorem sum_integral_support_midpoint_ratio_sq_le :
    (∑ i : Fin 8000,
      ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
        (x - (referenceMidpointQ i : ℝ)) ^ 2 / (10 - (referenceMidpointQ i : ℝ)) ^ 2) ≤
      1 / 1600 := by
  have hregular :
      (∑ i : Fin 7999,
        ∫ x in referenceMesh.panelLeft i.castSucc..referenceMesh.panelRight i.castSucc,
          (x - (referenceMidpointQ i.castSucc : ℝ)) ^ 2 /
            (10 - (referenceMidpointQ i.castSucc : ℝ)) ^ 2) ≤
        (1 / 800 : ℝ) ^ 2 / 12 * (7999 / 10) := by
    calc
      _ ≤ ∑ i : Fin 7999, (1 / 800 : ℝ) ^ 2 / 12 *
          ∫ x in referenceMesh.panelLeft i.castSucc..referenceMesh.panelRight i.castSucc,
            1 / (10 - x) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := integral_regular_midpoint_ratio_sq_le
          (referenceMesh.panelLeft_lt_panelRight i.castSucc) (regular_panel_right_lt i)
        rwa [support_midpoint_eq, referenceMesh_panel_width] at h
      _ = _ := by
        rw [← Finset.mul_sum, sum_integral_regular_support_reciprocal_sq]
  have hlast :
      (∫ x in referenceMesh.panelLeft (Fin.last 7999)..referenceMesh.panelRight (Fin.last 7999),
        (x - (referenceMidpointQ (Fin.last 7999) : ℝ)) ^ 2 /
          (10 - (referenceMidpointQ (Fin.last 7999) : ℝ)) ^ 2) = 1 / 2400 := by
    rw [← support_midpoint_eq, integral_midpoint_ratio_sq]
    norm_num [StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      referenceMesh]
  rw [Fin.sum_univ_castSucc, hlast]
  linarith

end DeGregorio.Certificates.Residual
