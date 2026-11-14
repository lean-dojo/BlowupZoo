/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.SolutionConstruction.FanRing.ErrGBase.BaseRows

/-!
# Rows of the derivatives of the stage control

Helpers of the slow fan step. The derivatives in `c` and in `u` of the hold control and of the flat
over-tilt control, through the over-tilt profile `flatBeta` and the flat step, have rows along the
child coefficient in both phases of the realized control. Along the tower a crossing has `sv > 1`
and slope at most `3.31`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The derivative in `c` of the hold control. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_dc_hold_eq (ψ₀ c : ℝ)
    (hψ : 0 < ψ₀) (hc : c ≠ 0) :
    deriv (fun c' ↦ holdControl ψ₀ c') c = -1 / (c ^ 2 * (1 + (ψ₀ / c) ^ 2)) := by
  have hin : HasDerivAt (fun c' : ℝ ↦ ψ₀ / c') ((0 * c - ψ₀ * 1) / c ^ 2) c :=
    (hasDerivAt_const c ψ₀).div (hasDerivAt_id' c) hc
  have h := (hin.arctan).div_const ψ₀
  have e : (fun c' : ℝ ↦ Real.arctan (ψ₀ / c') / ψ₀) = fun c' ↦
      holdControl ψ₀ c' := by funext c'; rfl
  rw [e] at h
  rw [h.deriv]
  field_simp
  ring

/-- The derivative in `c` of the flat over-tilt control. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_dc_ot_eq (ψ₀ σv D u c : ℝ)
    (hψ : 0 < ψ₀) (hc : c ≠ 0) :
    deriv (fun c' ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u c') c =
      -((1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0)) /
        (c ^ 2 * (1 + (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c / c) ^ 2)) := by
  have hβ : HasDerivAt (fun c' ↦ ReducedSystem.flatBeta ψ₀ σv D u c')
      (Real.tan ψ₀ / ψ₀ * (1 - flatStep (u / ReducedSystem.u0))) c := by
    have h :=
      (((hasDerivAt_id' c).mul_const (Real.tan ψ₀ / ψ₀)).mul_const
          (1 - flatStep (u / ReducedSystem.u0))).add_const
      ((1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0))
    have e : (fun c' : ℝ ↦ c' * (Real.tan ψ₀ / ψ₀) * (1 - flatStep (u / ReducedSystem.u0)) +
        (1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0)) =
        fun c' ↦ ReducedSystem.flatBeta ψ₀ σv D u c' := by
      funext c'; unfold ReducedSystem.flatBeta; ring
    rw [e] at h
    exact h.congr_deriv (by ring)
  have hin : HasDerivAt (fun c' ↦ ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c' / c')
      ((ψ₀ * (Real.tan ψ₀ / ψ₀ * (1 - flatStep (u / ReducedSystem.u0))) * c -
        ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c * 1) / c ^ 2) c :=
    (hβ.const_mul ψ₀).div (hasDerivAt_id' c) hc
  have h := (hin.arctan).div_const ψ₀
  have e : (fun c' : ℝ ↦ Real.arctan (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c' / c') / ψ₀) =
      fun c' ↦
      ReducedSystem.flatOverTiltControl ψ₀ σv D u c' := by
    rfl
  rw [e] at h
  rw [h.deriv]
  have hnum : ψ₀ * (Real.tan ψ₀ / ψ₀ * (1 - flatStep (u / ReducedSystem.u0))) * c -
      ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c * 1 =
      -(ψ₀ * ((1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0))) := by
    unfold ReducedSystem.flatBeta; ring
  rw [hnum]
  field_simp

/-- That derivative is at most `(1 + σM DM) / Clo²` for `c ≥ Clo`. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_dc_ot_bound (ψ₀ σv D u c σM DM Clo : ℝ)
    (hψ : 0 < ψ₀)
    (hσ : |σv| ≤ σM)
    (hD : 0 < D) (hDM : D ≤ DM) (hu : 0 ≤ u) (huD : u ≤ D) (hClo : 0 < Clo) (hc : Clo ≤ c) :
    |deriv (fun c' ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u c') c| ≤
        (1 + σM * DM) / Clo ^ 2 := by
  have hc0 : 0 < c := hClo.trans_le hc
  rw [fan_step_slow_ring_s_unq_4_aux_p3c_dc_ot_eq ψ₀ σv D u c hψ hc0.ne', abs_div, abs_neg,
    abs_of_pos
      (by positivity : 0 < c ^ 2 * (1 + (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c / c) ^ 2))]
  have hH1 := ReducedSystem.flatRealizedControl_smooth_step_aux (u / ReducedSystem.u0)
  have hH2 := ReducedSystem.flatRealizedControl_smooth_step_aux
      ((u - D + ReducedSystem.u0) / ReducedSystem.u0)
  have hl : 0 ≤ 1 - u / D ∧ 1 - u / D ≤ 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hD]; exact huD
    · linarith [div_nonneg hu hD.le]
  have hb : |bProfile σv D u| ≤ σM * DM := by
    unfold bProfile
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (sq_nonneg (1 - u / D))]
    have h1 : (1 - u / D) ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
    calc |σv| * u * (1 - u / D) ^ 2 ≤ σM * DM * 1 := by
          refine mul_le_mul (mul_le_mul hσ (huD.trans hDM) hu ((abs_nonneg σv).trans hσ)) h1
              (sq_nonneg _) ?_
          exact mul_nonneg ((abs_nonneg σv).trans hσ) (hu.trans (huD.trans hDM))
      _ = σM * DM := by ring
  have hN : |(1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0)| ≤
      1 + σM * DM := by
    rw [abs_mul, abs_of_nonneg hH1.1]
    have hh : |ReducedSystem.flatHump σv D u| ≤ σM * DM := by
      unfold ReducedSystem.flatHump; rw [abs_mul,
          abs_of_nonneg
            (by linarith [hH2.2] : 0 ≤
                 1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0))]
      calc |bProfile σv D u| * (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0)) ≤
            σM * DM * 1 :=
            mul_le_mul hb (by linarith [hH2.1]) (by linarith [hH2.2])
              (by nlinarith [abs_nonneg σv, hu.trans (huD.trans hDM)])
        _ = σM * DM := by ring
    have h1 : |1 + ReducedSystem.flatHump σv D u| ≤ 1 + σM * DM :=
      (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    calc |1 + ReducedSystem.flatHump σv D u| * flatStep (u / ReducedSystem.u0) ≤
          (1 + σM * DM) * 1 :=
          mul_le_mul h1 hH1.2 hH1.1 (by nlinarith [abs_nonneg σv, hu.trans (huD.trans hDM)])
      _ = 1 + σM * DM := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Clo ^ 2 ≤ c ^ 2 := by nlinarith
  have hQ1 : Clo ^ 2 ≤ c ^ 2 * (1 + (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c / c) ^ 2) := by
    nlinarith
  have h0 : 0 ≤ 1 + σM * DM := by nlinarith [abs_nonneg σv, hu.trans (huD.trans hDM)]
  calc |(1 + ReducedSystem.flatHump σv D u) * flatStep (u / ReducedSystem.u0)| * Clo ^ 2 ≤
        (1 + σM * DM) * Clo ^ 2 :=
        mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ ≤ (1 + σM * DM) * (c ^ 2 * (1 + (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c / c) ^ 2)) :=
      mul_le_mul_of_nonneg_left hQ1 h0

/-- The derivative in `u` of the flat over-tilt profile `flatBeta`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_dbeta_eq (ψ₀ σv D u c : ℝ) :
    HasDerivAt (fun u' ↦ ReducedSystem.flatBeta ψ₀ σv D u' c)
      ((c * Real.tan ψ₀ / ψ₀) * (-(deriv flatStep (u / ReducedSystem.u0) / ReducedSystem.u0))
        + ((σv * (1 - u / D) ^ 2 - 2 * σv * u * (1 - u / D) / D) *
          (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0))
            - bProfile σv D u *
              (deriv flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0) / ReducedSystem.u0)) *
              flatStep (u / ReducedSystem.u0)
        + (1 + ReducedSystem.flatHump σv D u) *
          (deriv flatStep (u / ReducedSystem.u0) / ReducedSystem.u0)) u := by
  have hdH : ∀ x : ℝ, HasDerivAt flatStep (deriv flatStep x) x := fun x ↦
    ((ReducedSystem.flatStep_contDiff.differentiable (by simp)) x).hasDerivAt
  have hH1 : HasDerivAt (fun u' : ℝ ↦ flatStep (u' / ReducedSystem.u0))
      (deriv flatStep (u / ReducedSystem.u0) * (1 / ReducedSystem.u0)) u :=
    ((hdH (u / ReducedSystem.u0)).comp u
      ((hasDerivAt_id' u).div_const ReducedSystem.u0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)
  have hH2 : HasDerivAt (fun u' : ℝ ↦ flatStep ((u' - D + ReducedSystem.u0) / ReducedSystem.u0))
      (deriv flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0) * (1 / ReducedSystem.u0)) u :=
    ((hdH ((u - D + ReducedSystem.u0) / ReducedSystem.u0)).comp u
      ((((hasDerivAt_id' u).sub_const D).add_const ReducedSystem.u0).div_const
        ReducedSystem.u0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)
  have hq : HasDerivAt (fun u' : ℝ ↦ 1 - u' / D) (0 - 1 / D) u :=
    (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).div_const D)
  have hb : HasDerivAt (fun u' : ℝ ↦ bProfile σv D u') (σv * 1 * (1 - u / D) ^ 2 +
      σv * u * (↑(2 : ℕ) * (1 - u / D) ^ (2 - 1) * (0 - 1 / D))) u :=
    (((hasDerivAt_id' u).const_mul σv).mul (hq.pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)
  have hhump : HasDerivAt (fun u' : ℝ ↦ ReducedSystem.flatHump σv D u') _ u :=
    (hb.mul ((hasDerivAt_const u (1 : ℝ)).sub hH2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)
  have hβ : HasDerivAt (fun u' : ℝ ↦ ReducedSystem.flatBeta ψ₀ σv D u' c) _ u :=
    (((hasDerivAt_const u (c * Real.tan ψ₀ / ψ₀)).mul ((hasDerivAt_const u (1 : ℝ)).sub hH1)).add
      (((hasDerivAt_const u (1 : ℝ)).add hhump).mul hH1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ rfl)
  refine hβ.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_ofNat]
  ring

/-- The derivative in `u` of the flat over-tilt control through `flatBeta`. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_du_ot_eq (ψ₀ σv D u c : ℝ)
    (hψ : 0 < ψ₀) (hc : c ≠ 0) :
    deriv (fun u' ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u' c) u =
      deriv (fun u' ↦ ReducedSystem.flatBeta ψ₀ σv D u' c) u /
        (c * (1 + (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D u c / c) ^ 2)) := by
  have hβ := fan_step_slow_ring_s_unq_4_aux_p3c_dbeta_eq ψ₀ σv D u c
  rw [hβ.deriv]
  have hf : HasDerivAt (fun u' : ℝ ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u' c) _ u :=
    (((hβ.const_mul ψ₀).div_const c).arctan.div_const ψ₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)
  rw [hf.deriv]
  field_simp

/-- At a crossing after the coast, `sv > 1` and the crossing slope is at most
`(M + 7L + E) tan ψ₀ / ψ₀`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_sigmav_abs (ψ₀ sv σv S M L E : ℝ)
    (C Φf Λf ηf : ℝ → ℝ)
    (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100) (hsv : 0 < sv) (hsvS : sv < S)
    (hz : ∀ s ∈ Ioo 0 S, HasDerivAt C (Φf s + Λf s * C s + ηf s) s)
    (hat : overTilt ψ₀ (flatControl sv) (C sv) = 1)
    (hσ : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) σv (Iic sv) sv)
    (hcoast : ∀ s ∈ Icc (0 : ℝ) 1, s < S → C s ≤ 3 / 5)
    (hM : |Φf sv| ≤ M) (hL : |Λf sv| ≤ L) (hE : |ηf sv| ≤ E) (hC7 : |C sv| ≤ 7) :
    1 < sv ∧ |σv| ≤ (M + 7 * L + E) * (Real.tan ψ₀ / ψ₀) := by
  obtain ⟨htanpos, _, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ hψ1
  have hτ0 : 0 ≤ Real.tan ψ₀ / ψ₀ := by positivity
  have hsv1 : 1 < sv := by
    by_contra h
    push Not at h
    have hC := hcoast sv ⟨hsv.le, h⟩ hsvS
    have hp := ReducedSystem.flatRealizedControl_smooth_step_aux sv
    have hψpi : ψ₀ < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have htan_le : Real.tan (ψ₀ * flatStep sv) ≤ Real.tan ψ₀ := by
      have h0 : 0 ≤ ψ₀ * flatStep sv := mul_nonneg hψ.le hp.1
      have h1 : ψ₀ * flatStep sv ≤ ψ₀ := by nlinarith [hp.2]
      rcases eq_or_lt_of_le h1 with he | hl
      · rw [he]
      · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], hψpi⟩ hl).le
    have htan0 : 0 ≤ Real.tan (ψ₀ * flatStep sv) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hψ.le hp.1)
        (by nlinarith [hp.2, hψpi.le])
    have hlt : overTilt ψ₀ (flatControl sv) (C sv) < 1 := by
      unfold overTilt flatControl
      rw [div_lt_one hψ]
      rcases le_or_gt 0 (C sv) with hC0 | hC0
      · calc C sv * Real.tan (ψ₀ * flatStep sv) ≤
              3 / 5 * Real.tan ψ₀ := mul_le_mul hC htan_le htan0 (by norm_num)
          _ < ψ₀ := by
            have : Real.tan ψ₀ ≤ 1.0001 * ψ₀ := by rw [div_le_iff₀ hψ] at hτ2; linarith
            nlinarith
      · have : C sv * Real.tan (ψ₀ * flatStep sv) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0.le htan0
        linarith
    linarith
  refine ⟨hsv1, ?_⟩
  have hg : HasDerivWithinAt (fun s ↦ C s * (Real.tan ψ₀ / ψ₀))
      ((Φf sv + Λf sv * C sv + ηf sv) * (Real.tan ψ₀ / ψ₀)) (Iic sv) sv :=
    ((hz sv ⟨hsv, hsvS⟩).mul_const _).hasDerivWithinAt
  have hfg : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s))
      ((Φf sv + Λf sv * C sv + ηf sv) * (Real.tan ψ₀ / ψ₀))
      (Iic sv) sv := by
    refine hg.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsv1)] with s hs
      unfold overTilt flatControl
      rw [ReducedSystem.flatStep_of_one_le s (le_of_lt hs), mul_one]; ring
    · unfold overTilt flatControl
      rw [ReducedSystem.flatStep_of_one_le sv hsv1.le, mul_one]; ring
  have huniq : σv = (Φf sv + Λf sv * C sv + ηf sv) * (Real.tan ψ₀ / ψ₀) :=
    (uniqueDiffOn_Iic sv sv Set.self_mem_Iic).eq_deriv _ hσ hfg
  rw [huniq, abs_mul, abs_of_nonneg hτ0]
  refine mul_le_mul_of_nonneg_right ?_ hτ0
  have h1 : |Λf sv * C sv| ≤ L * 7 := by
    rw [abs_mul]; exact mul_le_mul hL hC7 (abs_nonneg _) ((abs_nonneg _).trans hL)
  calc |Φf sv + Λf sv * C sv + ηf sv| ≤ |Φf sv + Λf sv * C sv| + |ηf sv| := abs_add_le _ _
    _ ≤ |Φf sv| + |Λf sv * C sv| + |ηf sv| := by linarith [abs_add_le (Φf sv) (Λf sv * C sv)]
    _ ≤ M + 7 * L + E := by linarith

/-- Algebraic rewriting of the `c` derivative of the over-tilt control. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_aux_alg_dc (ψ₀ τ C H₁ H₂ P : ℝ)
    (hψ : ψ₀ ≠ 0) (hC : C ≠ 0) :
    -((1 + P * (1 - H₂)) * H₁) /
      (C ^ 2 * (1 + (ψ₀ * ((C * τ / ψ₀) * (1 - H₁) + (1 + P * (1 - H₂)) * H₁) / C) ^ 2)) =
      0 - (1 + (ψ₀ * (τ / ψ₀ * (1 - H₁) + (1 + P * (1 - H₂)) * H₁ * C⁻¹)) ^ 2)⁻¹ *
        ((1 + P * (1 - H₂)) * H₁ * C⁻¹ * C⁻¹) := by
  cas

/-- The derivatives of `y ↦ (1 + (ψ y)²)⁻¹` are bounded uniformly in `ψ ≤ 1/100` on `[-Y, Y]`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_aux_garcp (n : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : ℝ, 0 < ψ → ψ ≤ 1 / 100 → ∀ i ≤ n, ∀ y ∈ Icc (-Y) Y,
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ (1 + (ψ * y) ^ 2)⁻¹) y‖ ≤ A := by
  obtain ⟨A, hA0, hA⟩ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_gpsi (n + 1) Y hY
  refine ⟨A, hA0, fun ψ hψ hψ1 i hi y hy ↦ ?_⟩
  have hψ0 : ψ ≠ 0 := hψ.ne'
  have hd : deriv (fun y : ℝ ↦ Real.arctan (ψ * y) / ψ) = fun y ↦ (1 + (ψ * y) ^ 2)⁻¹ := by
    funext z
    have h := (((hasDerivAt_id' z).const_mul ψ).arctan).div_const ψ
    rw [h.deriv]
    field_simp
  have h := hA ψ hψ hψ1 (i + 1) (by omega) y hy
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', hd] at h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h

/-- Iterated derivatives within an interval of a function equal to `q` on `V` are those of `q`
within `V`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_within {p q : ℝ → ℝ} {V : Set ℝ} {lo hi x : ℝ}
    (hV : IsOpen V)
    (hVs : V ⊆ Icc lo hi) (hx : x ∈ V) (hpq : EqOn p q V) (i : ℕ) :
    |iteratedDerivWithin i p (Icc lo hi) x| = ‖iteratedFDerivWithin ℝ i q V x‖ := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      ← iteratedFDerivWithin_inter_open hV hx,
    Set.inter_eq_right.2 hVs, iteratedFDerivWithin_congr hpq hx]

/-- Bounds `B^i` on the derivatives of the child coefficient give `(1 + B)^i` bounds within `V`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_Cbd {Cfun : ℝ → ℝ} {V : Set ℝ}
    {lo hi x B M : ℝ} {J : ℕ}
    (hV : IsOpen V)
    (hVs : V ⊆ Icc lo hi) (hx : x ∈ V) (hB : 0 ≤ B) (hM : 1 ≤ M) (hCx : |Cfun x| ≤ M)
    (hCd : ∀ i, 1 ≤ i → i ≤ J →
      ∀ s ∈ Icc lo hi, |iteratedDerivWithin i Cfun (Icc lo hi) s| ≤ B ^ i) :
    (∀ i, 1 ≤ i → i ≤ J → ‖iteratedFDerivWithin ℝ i Cfun V x‖ ≤ 1 * (1 + B) ^ i) ∧
    (∀ i ≤ J, ‖iteratedFDerivWithin ℝ i Cfun V x‖ ≤ M * (1 + B) ^ i) := by
  have key : ∀ i, ‖iteratedFDerivWithin ℝ i Cfun V x‖ =
      |iteratedDerivWithin i Cfun (Icc lo hi) x| := fun i ↦
    (fan_step_slow_ring_s_unq_4_aux_p3c_within hV hVs hx (fun _ _ ↦ rfl) i).symm
  have hpow : ∀ i : ℕ, B ^ i ≤ (1 + B) ^ i := fun i ↦ pow_le_pow_left₀ hB (by linarith) i
  have h1 : ∀ i, 1 ≤ i → i ≤ J → ‖iteratedFDerivWithin ℝ i Cfun V x‖ ≤ 1 * (1 + B) ^ i := by grind
  refine ⟨h1, fun i hiJ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [key, iteratedDerivWithin_zero, pow_zero, mul_one]; exact hCx
  · have := h1 i hpos hiJ
    have h1B : (1 : ℝ) ≤ (1 + B) ^ i := one_le_pow₀ (by linarith)
    nlinarith

/-- Rows of the `c` derivative of the hold control along the child coefficient, after the
over-tilt. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_rows_dc_hold_core {J : ℕ} {Clo CM Y A Ci : ℝ}
    (hClo : 0 < Clo) (hCM : 1 ≤ CM)
    (hY : 1 / Clo ≤ Y) (hA0 : 0 ≤ A)
    (hA : ∀ ψ : ℝ, 0 < ψ → ψ ≤ 1 / 100 → ∀ i ≤ J, ∀ y ∈ Icc (-Y) Y,
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ (1 + (ψ * y) ^ 2)⁻¹) y‖ ≤ A)
    (hCi0 : 0 ≤ Ci) (hCi : ∀ i ≤ J, ∀ c ∈ Icc Clo CM,
      ‖iteratedFDerivWithin ℝ i (fun c : ℝ ↦ c⁻¹) (Ioi (Clo / 2)) c‖ ≤ Ci) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ₀ D sv lo hi B : ℝ) (Cfun : ℝ → ℝ), 0 < ψ₀ → ψ₀ ≤ 1 / 100 → 0 < D →
    0 < sv → 0 ≤ B →
      ContDiffOn ℝ ∞ Cfun (Icc lo hi) → (∀ s ∈ Icc lo hi, sv ≤ s → Clo ≤ Cfun s ∧ Cfun s ≤ CM) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc lo hi, |iteratedDerivWithin i Cfun (Icc lo hi) s| ≤ B ^ i) →
      ∀ x ∈ Ioi (sv + D), lo < x → x < hi → ∀ i ≤ J,
        |iteratedDerivWithin i (fun s ↦ deriv (fun c ↦ holdControl ψ₀ c) (Cfun s)) (Icc lo hi) x| ≤
            K * (1 + B) ^ i := by
  set Kinv : ℝ := (Nat.factorial J : ℝ) * Ci
  set Kg : ℝ := (Nat.factorial J : ℝ) * A * (max 1 Kinv) ^ J
  have hKinv0 : 0 ≤ Kinv := by positivity
  have hKg0 : 0 ≤ Kg := by positivity
  refine ⟨|(0 : ℝ)| + 2 ^ J * Kg * (2 ^ J * Kinv * Kinv), by positivity, ?_⟩
  intro ψ₀ D sv lo hi B Cfun hψ hψ1 hD0 _ hB hCs hCI hCd x hxI hlox hxhi
  set V := Ioi (sv + D) ∩ Ioo lo hi
  have hV : IsOpen V := isOpen_Ioi.inter isOpen_Ioo
  have hVs : V ⊆ Icc lo hi := fun s hs ↦ ⟨hs.2.1.le, hs.2.2.le⟩
  have hCI' : ∀ s ∈ V, Clo ≤ Cfun s ∧ Cfun s ≤ CM := fun s hs ↦
    hCI s (hVs hs) (by have h1 : sv + D < s := hs.1; linarith)
  have hx : x ∈ V := ⟨hxI, ⟨hlox, hxhi⟩⟩
  have hCpos : ∀ s ∈ V, 0 < Cfun s := fun s hs ↦ hClo.trans_le (hCI' s hs).1
  have hCV : ContDiffOn ℝ ∞ Cfun V := hCs.mono hVs
  have hicV : ContDiffOn ℝ ∞ (fun s ↦ (Cfun s)⁻¹) V := hCV.inv (fun s hs ↦ (hCpos s hs).ne')
  obtain ⟨hC1, -⟩ := fan_step_slow_ring_s_unq_4_aux_p3c_Cbd (J := J) hV hVs hx hB hCM
    (by rw [abs_of_pos (hCpos x hx)]; exact (hCI' x hx).2) hCd
  have hic := ReducedSystem.flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := fun c : ℝ ↦ c⁻¹)
      (f := Cfun) hV isOpen_Ioi
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind))
    hCV (fun s hs ↦ by simp only [mem_Ioi]; linarith [(hCI' s hs).1]) hx hCi0 le_rfl hB
    (fun i hi ↦ hCi i hi (Cfun x) ⟨(hCI' x hx).1, (hCI' x hx).2⟩) hC1
  rw [one_pow, mul_one] at hic
  have hic' : ∀ i ≤ J, ‖iteratedFDerivWithin ℝ i (fun s ↦ (Cfun s)⁻¹) V x‖ ≤
      Kinv * (1 + B) ^ i := hic
  have hg : ContDiff ℝ ∞ (fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹) :=
    (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).inv (fun y ↦ by positivity)
  have hrange : (Cfun x)⁻¹ ∈ Icc (-Y) Y := by
    have h0 : 0 < (Cfun x)⁻¹ := inv_pos.2 (hCpos x hx)
    have h1 : (Cfun x)⁻¹ ≤ 1 / Clo := by rw [one_div]; exact inv_anti₀ hClo (hCI' x hx).1
    exact ⟨by linarith, by linarith⟩
  have hcomp := ReducedSystem.flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹)
    (f := fun s ↦ (Cfun s)⁻¹) hV isOpen_univ hg.contDiffOn hicV (fun _ _ ↦ mem_univ _) hx hA0
      (le_max_left _ _) hB
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hA ψ₀ hψ hψ1 i hi _ hrange)
    (fun i _ hi ↦ (hic' i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hii := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J) hV
      hicV hicV hx hKinv0
      hKinv0 hB hic' hic'
  have hgA : ContDiffOn ℝ ∞ ((fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹) ∘ fun s ↦ (Cfun s)⁻¹) V :=
    hg.comp_contDiffOn hicV
  have hprod := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J) hV hgA
      (hicV.mul hicV) hx
      hKg0 (by positivity) hB hcomp hii
  have hneg := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J) hV contDiffOn_const
      (hgA.mul (hicV.mul hicV)) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 0 V x hB i) hprod
  have hEq : EqOn (fun s ↦ deriv (fun c ↦ holdControl ψ₀ c) (Cfun s))
      (fun y ↦ (0 : ℝ) - ((fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹) ∘ fun s ↦ (Cfun s)⁻¹) y *
        ((Cfun y)⁻¹ * (Cfun y)⁻¹)) V := by
    intro s hs
    have hCs0 : Cfun s ≠ 0 := (hCpos s hs).ne'
    simp only [Function.comp]
    rw [fan_step_slow_ring_s_unq_4_aux_p3c_dc_hold_eq ψ₀ (Cfun s) hψ hCs0]
    field_simp
    ring
  intro i hi
  rw [fan_step_slow_ring_s_unq_4_aux_p3c_within hV hVs hx hEq i]
  exact hneg i hi

/-- Rows of the `c` derivative of the over-tilt control along the child coefficient, during the
over-tilt. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_rows_dc_ot_core {J : ℕ}
    {σM Dlo DM Clo CM Y MH A Ci : ℝ}
    (hσM : 1 ≤ σM) (hDlo : 0 < Dlo) (hDM : 1 ≤ DM) (hClo : 0 < Clo) (hCM : 1 ≤ CM)
    (hY : 2 + (1 + σM * DM) / Clo + 1 / Clo ≤ Y)
    (hMH0 : 0 ≤ MH) (hMH : ∀ i ≤ J, ∀ y : ℝ, ‖iteratedFDeriv ℝ i flatStep y‖ ≤ MH)
    (hA0 : 0 ≤ A) (hA : ∀ ψ : ℝ, 0 < ψ → ψ ≤ 1 / 100 → ∀ i ≤ J, ∀ y ∈ Icc (-Y) Y,
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ (1 + (ψ * y) ^ 2)⁻¹) y‖ ≤ A)
    (hCi0 : 0 ≤ Ci) (hCi : ∀ i ≤ J, ∀ c ∈ Icc Clo CM,
      ‖iteratedFDerivWithin ℝ i (fun c : ℝ ↦ c⁻¹) (Ioi (Clo / 2)) c‖ ≤ Ci) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ₀ σv D sv lo hi B : ℝ) (Cfun : ℝ → ℝ), 0 < ψ₀ → ψ₀ ≤ 1 / 100 → |σv| ≤ σM →
      Dlo ≤ D → D ≤ DM → 0 < sv → lo < hi → 0 ≤ B → ContDiffOn ℝ ∞ Cfun (Icc lo hi) →
      (∀ s ∈ Icc lo hi, sv ≤ s → Clo ≤ Cfun s ∧ Cfun s ≤ CM) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc lo hi, |iteratedDerivWithin i Cfun (Icc lo hi) s| ≤ B ^ i) →
      ∀ x ∈ Ioo sv (sv + D), lo < x → x < hi → ∀ i ≤ J,
        |iteratedDerivWithin i (fun s ↦
            deriv (fun c ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) c)
              (Cfun s)) (Icc lo hi) x|
          ≤ K * (1 + B) ^ i := by
  set KH : ℝ := (Nat.factorial J : ℝ) * MH * 5 ^ J
  set Ka : ℝ := σM * (1 + DM) with hKa
  set Kl : ℝ := 1 + 1 / Dlo with hKl
  set KbP : ℝ := 2 ^ J * (2 ^ J * Ka * Kl) * Kl
  set Kbt : ℝ := 2 ^ J * KbP * (1 + KH)
  set Kinv : ℝ := (Nat.factorial J : ℝ) * Ci
  set KT2 : ℝ := 2 ^ J * (2 ^ J * (1 + Kbt) * KH) * Kinv
  set KT1 : ℝ := 2 ^ J * 2 * (1 + KH)
  set KA : ℝ := max 1 (KT1 + KT2)
  set Kg : ℝ := (Nat.factorial J : ℝ) * A * KA ^ J
  set K3 : ℝ := 2 ^ J * KT2 * Kinv
  have hKH0 : 0 ≤ KH := by positivity
  have hKa0 : 0 ≤ Ka := by positivity
  have hKl0 : 0 ≤ Kl := by positivity
  have hKbP0 : 0 ≤ KbP := by positivity
  have hKinv0 : 0 ≤ Kinv := by positivity
  refine ⟨|(0 : ℝ)| + 2 ^ J * Kg * K3, by positivity, ?_⟩
  intro ψ₀ σv D sv lo hi B Cfun hψ hψ1 hσ hDl hDu _ _ hB hCs hCI hCd x hx hlox hxhi
  have hD0 : 0 < D := hDlo.trans_le hDl
  set V := Ioo sv (sv + D) ∩ Ioo lo hi
  have hV : IsOpen V := isOpen_Ioo.inter isOpen_Ioo
  have hx' : x ∈ Ioo sv (sv + D) := hx
  have hx : x ∈ V := ⟨hx', ⟨hlox, hxhi⟩⟩
  have hVs : V ⊆ Icc lo hi := fun s hs ↦ ⟨hs.2.1.le, hs.2.2.le⟩
  have hCI' : ∀ s ∈ V, Clo ≤ Cfun s ∧ Cfun s ≤ CM := fun s hs ↦ hCI s (hVs hs) hs.1.1.le
  obtain ⟨htanpos, _, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ hψ1
  have hCpos : ∀ s ∈ V, 0 < Cfun s := fun s hs ↦ hClo.trans_le (hCI' s hs).1
  have haff : ∀ a b : ℝ, ContDiff ℝ ∞ (fun s : ℝ ↦ a * s + b) := fun a b ↦
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hHs : ∀ a b : ℝ, ContDiffOn ℝ ∞ (fun s : ℝ ↦ flatStep (a * s + b)) V := fun a b ↦
    (ReducedSystem.flatStep_contDiff.comp (haff a b)).contDiffOn
  have hCV : ContDiffOn ℝ ∞ Cfun V := hCs.mono hVs
  have hicV : ContDiffOn ℝ ∞ (fun s ↦ (Cfun s)⁻¹) V := hCV.inv (fun s hs ↦ (hCpos s hs).ne')
  have e5 : max 1 |(5 : ℝ)| = 5 := by norm_num
  have hH₁ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_H hV hx 5 (-(5 * sv))
      B MH hB hMH0 hMH
  have hH₂ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_H hV hx 5 (-(5 * (sv + D)) + 1)
      B MH hB hMH0 hMH
  rw [e5] at hH₁ hH₂
  have hxs : 0 < x - sv ∧ x - sv < D := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hfa := ReducedSystem.flatRealizedControl_derivs_bounded_aux_affV hV hx σv
      (-(σv * sv)) Ka B hB
    (by
      rw [show σv * x + -(σv * sv) = σv * (x - sv) by ring, abs_mul, hKa]
      have : |x - sv| ≤ DM := by rw [abs_of_pos hxs.1]; linarith
      calc |σv| * |x - sv| ≤ σM * DM := mul_le_mul hσ this (abs_nonneg _) (by linarith)
        _ ≤ σM * (1 + DM) := by nlinarith)
    (by rw [hKa]; nlinarith)
  have hfl := ReducedSystem.flatRealizedControl_derivs_bounded_aux_affV hV hx (-(1 / D))
      (1 + sv / D) Kl B hB
    (by
      have e : -(1 / D) * x + (1 + sv / D) = 1 - (x - sv) / D := by ring
      rw [e, hKl]
      have h1 : 0 ≤ 1 - (x - sv) / D := by rw [sub_nonneg, div_le_one hD0]; linarith
      have h2 : 1 - (x - sv) / D ≤ 1 := by linarith [div_nonneg hxs.1.le hD0.le]
      rw [abs_of_nonneg h1]; have := one_div_pos.2 hDlo; linarith)
    (by rw [abs_neg, abs_of_pos (one_div_pos.2 hD0), hKl]
        have := one_div_le_one_div_of_le hDlo hDl; linarith)
  have hbP1 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J) hV
      (haff σv _).contDiffOn
      (haff _ _).contDiffOn hx hKa0 hKl0 hB
    (fun i _ ↦ hfa i) (fun i _ ↦ hfl i)
  have hbP := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)))
    hV ((haff σv _).mul (haff _ _)).contDiffOn (haff _ _).contDiffOn hx (by positivity) hKl0 hB hbP1
      (fun i _ ↦ hfl i)
  have h1H₂ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J) hV
      contDiffOn_const (hHs 5 _) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hH₂
  rw [abs_one] at h1H₂
  have hbt := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)))
    (g := fun y ↦ 1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))
    hV (((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn
      (contDiffOn_const.sub (hHs 5 _)) hx hKbP0
    (by positivity) hB hbP h1H₂
  have h1bt := ReducedSystem.flatRealizedControl_derivs_bounded_aux_add (n := J) hV contDiffOn_const
    ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _))) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hbt
  rw [abs_one] at h1bt
  have hP := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ 1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))))
    (g := fun y ↦ flatStep (5 * y + -(5 * sv)))
    hV (contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))) (hHs 5 _) hx (by positivity) hKH0 hB h1bt hH₁
  obtain ⟨hC1, _⟩ := fan_step_slow_ring_s_unq_4_aux_p3c_Cbd (J := J) hV hVs hx hB hCM
    (by rw [abs_of_pos (hCpos x hx)]; exact (hCI' x hx).2) hCd
  have hic := ReducedSystem.flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := fun c : ℝ ↦ c⁻¹)
      (f := Cfun) hV isOpen_Ioi
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind))
    hCV (fun s hs ↦ by simp only [mem_Ioi]; linarith [(hCI' s hs).1]) hx hCi0 le_rfl hB
    (fun i hi ↦ hCi i hi (Cfun x) ⟨(hCI' x hx).1, (hCI' x hx).2⟩) hC1
  rw [one_pow, mul_one] at hic
  have hT2 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y + -(5 * sv)))
    (g := fun y ↦ (Cfun y)⁻¹)
    hV ((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)) hicV hx (by positivity) hKinv0 hB hP hic
  have hτc : ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ Real.tan ψ₀ / ψ₀) V x‖ ≤
      2 * (1 + B) ^ i := fun i ↦
    (ReducedSystem.flatRealizedControl_derivs_bounded_aux_const _ V x hB i).trans
      (mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by positivity)]; linarith) (by positivity))
  have h1H₁ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J) hV
      contDiffOn_const (hHs 5 _) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hH₁
  rw [abs_one] at h1H₁
  have hT1 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun _ : ℝ ↦ Real.tan ψ₀ / ψ₀)
    (g := fun y ↦ 1 - flatStep (5 * y + -(5 * sv))) hV contDiffOn_const
      (contDiffOn_const.sub (hHs 5 _)) hx
    (by norm_num) (by positivity) hB (fun i _ ↦ hτc i) h1H₁
  set Af : ℝ → ℝ := fun y ↦ Real.tan ψ₀ / ψ₀ * (1 - flatStep (5 * y + -(5 * sv))) +
    (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y +
        -(5 * sv)) * (Cfun y)⁻¹ with hAf
  have hAfs : ContDiffOn ℝ ∞ Af V :=
    (contDiffOn_const.mul (contDiffOn_const.sub (hHs 5 _))).add
      (((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
        (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV)
  have hAfb := ReducedSystem.flatRealizedControl_derivs_bounded_aux_add (n := J) hV
      (contDiffOn_const.mul (contDiffOn_const.sub (hHs 5 _)))
    (((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV) hx hT1 hT2
  have hH01 : ∀ z : ℝ, 0 ≤ flatStep z ∧ flatStep z ≤ 1 :=
    ReducedSystem.flatRealizedControl_smooth_step_aux
  have hAfx : Af x ∈ Icc (-Y) Y := by
    have h1 := hH01 (5 * x + -(5 * sv))
    have h2 := hH01 (5 * x + (-(5 * (sv + D)) + 1))
    have hl : 0 ≤ -(1 / D) * x + (1 + sv / D) ∧ -(1 / D) * x + (1 + sv / D) ≤ 1 := by
      have e : -(1 / D) * x + (1 + sv / D) = 1 - (x - sv) / D := by ring
      rw [e]; exact ⟨by rw [sub_nonneg, div_le_one hD0]; linarith,
          by linarith [div_nonneg hxs.1.le hD0.le]⟩
    have ha : |σv * x + -(σv * sv)| ≤ σM * DM := by
      rw [show σv * x + -(σv * sv) = σv * (x - sv) by ring, abs_mul]
      have : |x - sv| ≤ DM := by rw [abs_of_pos hxs.1]; linarith
      exact mul_le_mul hσ this (abs_nonneg _) (by linarith)
    have hbPx : |(σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
        (-(1 / D) * x + (1 + sv / D))| ≤ σM * DM := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl.1]
      calc |σv * x + -(σv * sv)| * (-(1 / D) * x + (1 + sv / D)) * (-(1 / D) * x + (1 + sv / D))
          ≤ σM * DM * 1 * 1 := by
            refine mul_le_mul (mul_le_mul ha hl.2 hl.1 (by positivity)) hl.2 hl.1 (by positivity)
        _ = σM * DM := by ring
    have hCx : 0 < Cfun x := hCpos x hx
    have hinv : (Cfun x)⁻¹ ≤ 1 / Clo := by rw [one_div]; exact inv_anti₀ hClo (hCI' x hx).1
    have hinv0 : 0 ≤ (Cfun x)⁻¹ := by positivity
    have hT1x : |Real.tan ψ₀ / ψ₀ * (1 - flatStep (5 * x + -(5 * sv)))| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (by linarith [h1.2])]
      have := mul_le_mul hτ2 (by linarith [h1.1] : 1 - flatStep (5 * x + -(5 * sv)) ≤ 1)
          (by linarith [h1.2]) (by norm_num)
      linarith
    have hq : |1 + (σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
        (-(1 / D) * x + (1 + sv / D)) *
        (1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))| ≤ 1 + σM * DM := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg
          (by linarith [h2.2] : 0 ≤ 1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))]
      have :=
        mul_le_mul hbPx (by linarith [h2.1] : 1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)) ≤ 1)
        (by linarith [h2.2]) (by positivity)
      linarith
    have hT2x : |(1 + (σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
        (-(1 / D) * x + (1 + sv / D)) *
        (1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))) * flatStep (5 * x +
          -(5 * sv)) * (Cfun x)⁻¹| ≤
        (1 + σM * DM) / Clo := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg hinv0]
      calc _ ≤ (1 + σM * DM) * 1 * (1 / Clo) :=
            mul_le_mul (mul_le_mul hq h1.2 h1.1 (by positivity)) hinv hinv0 (by positivity)
        _ = (1 + σM * DM) / Clo := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add hT1x hT2x)
    have hY' : 2 + (1 + σM * DM) / Clo ≤ Y := by have := one_div_pos.2 hClo; linarith
    simp only [hAf]
    exact ⟨by linarith [(abs_le.mp (hsum.trans hY')).1], (abs_le.mp (hsum.trans hY')).2⟩
  have hg : ContDiff ℝ ∞ (fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹) :=
    (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).inv (fun y ↦ by positivity)
  have hKA1 : 1 ≤ KA := le_max_left _ _
  have hcomp := ReducedSystem.flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹) (f := Af)
    hV isOpen_univ hg.contDiffOn hAfs (fun _ _ ↦ mem_univ _) hx hA0 hKA1 hB
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hA ψ₀ hψ hψ1 i hi (Af x) hAfx)
    (fun i _ hi ↦ (hAfb i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hT3 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y + -(5 * sv)) * (Cfun y)⁻¹)
    (g := fun y ↦ (Cfun y)⁻¹)
    hV (((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV) hicV hx (by positivity)
        hKinv0 hB hT2 hic
  have hNs : ContDiffOn ℝ ∞ (fun y ↦
      (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y + -(5 * sv)) * (Cfun y)⁻¹ *
        (Cfun y)⁻¹) V :=
    ((((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV).mul hicV)
  have hgA : ContDiffOn ℝ ∞ ((fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹) ∘ Af) V := hg.comp_contDiffOn hAfs
  have hprod := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J) hV hgA hNs hx
      (by positivity)
      (by positivity) hB hcomp hT3
  have hneg := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J) hV contDiffOn_const
      (hgA.mul hNs) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 0 V x hB i) hprod
  have hEq :
      EqOn (fun s ↦ deriv (fun c ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) c) (Cfun s))
      (fun y ↦ (0 : ℝ) - ((fun y : ℝ ↦ (1 + (ψ₀ * y) ^ 2)⁻¹) ∘ Af) y *
        ((1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
          (-(1 / D) * y + (1 + sv / D)) *
          (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y +
            -(5 * sv)) * (Cfun y)⁻¹ * (Cfun y)⁻¹)) V := by
    intro s hs
    have hCs0 : Cfun s ≠ 0 := (hCpos s hs).ne'
    simp only [Function.comp, hAf]
    rw [fan_step_slow_ring_s_unq_4_aux_p3c_dc_ot_eq ψ₀ σv D (s - sv) (Cfun s) hψ hCs0]
    unfold ReducedSystem.flatBeta ReducedSystem.flatHump bProfile
    have e1 : (s - sv) / ReducedSystem.u0 = 5 * s + -(5 * sv) := by unfold ReducedSystem.u0; ring
    have e2 : (s - sv - D + ReducedSystem.u0) / ReducedSystem.u0 =
        5 * s + (-(5 * (sv + D)) + 1) := by unfold ReducedSystem.u0; ring
    have e3 : σv * (s - sv) * (1 - (s - sv) / D) ^ 2 =
        (σv * s + -(σv * sv)) * (-(1 / D) * s + (1 + sv / D)) *
          (-(1 / D) * s + (1 + sv / D)) := by ring
    rw [e1, e2, e3]
    exact fan_step_slow_ring_s_unq_4_aux_p3c_aux_alg_dc ψ₀ (Real.tan ψ₀) (Cfun s)
        (flatStep (5 * s + -(5 * sv)))
      (flatStep (5 * s + (-(5 * (sv + D)) + 1)))
        ((σv * s + -(σv * sv)) * (-(1 / D) * s + (1 + sv / D)) * (-(1 / D) * s + (1 + sv / D)))
      hψ.ne' hCs0
  intro i hi
  rw [fan_step_slow_ring_s_unq_4_aux_p3c_within hV hVs hx hEq i]
  exact hneg i hi

/-- Rows of the `c` derivative of the realized control in both phases. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_rows_dc (J : ℕ) (σlo σhi Dlo Dhi Clo Chi : ℝ)
    (hD : 0 < Dlo) (hC : 0 < Clo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ₀ σv D sv lo hi B : ℝ) (Cfun : ℝ → ℝ),
      0 < ψ₀ → ψ₀ ≤ 1 / 100 → σv ∈ Icc σlo σhi → D ∈ Icc Dlo Dhi → 0 < sv → lo < hi → 0 ≤ B →
      ContDiffOn ℝ ∞ Cfun (Icc lo hi) → (∀ s ∈ Icc lo hi, sv ≤ s → Cfun s ∈ Icc Clo Chi) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc lo hi, |iteratedDerivWithin i Cfun (Icc lo hi) s| ≤ B ^ i) →
      (∀ x ∈ Ioo sv (sv + D), lo < x → x < hi → ∀ i ≤ J,
        |iteratedDerivWithin i (fun s ↦
            deriv (fun c ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) c)
              (Cfun s)) (Icc lo hi) x|
          ≤ K * (1 + B) ^ i) ∧
      (∀ x ∈ Ioi (sv + D), lo < x → x < hi → ∀ i ≤ J,
        |iteratedDerivWithin i (fun s ↦ deriv (fun c ↦ holdControl ψ₀ c) (Cfun s)) (Icc lo hi) x| ≤
            K * (1 + B) ^ i) := by
  set σM : ℝ := max |σlo| |σhi| + 1 with hσM
  set DM : ℝ := max Dhi 1
  set CM : ℝ := max (max |Chi| Clo) 1
  set Y : ℝ := 2 + (1 + σM * DM) / Clo + 1 / Clo with hYdef
  have hσM1 : 1 ≤ σM := by rw [hσM]; have := le_max_left |σlo| |σhi|; linarith [abs_nonneg σlo]
  have hDM1 : 1 ≤ DM := le_max_right _ _
  have hCM1 : 1 ≤ CM := le_max_right _ _
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hYC : 1 / Clo ≤ Y := by rw [hYdef]; exact le_add_of_nonneg_left (by positivity)
  obtain ⟨MH, hMH0, hMH⟩ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_flat J
  obtain ⟨A, hA0, hA⟩ := fan_step_slow_ring_s_unq_4_aux_p3c_aux_garcp J Y hY0
  obtain ⟨Ci, hCi0, hCi⟩ :=
    ReducedSystem.flatRealizedControl_derivs_bounded_aux_cpt (f := fun c : ℝ ↦ c⁻¹)
      (isOpen_Ioi (a := Clo / 2))
    (isCompact_Icc (a := Clo) (b := CM)) (fun c hc ↦ by simp only [mem_Ioi]; linarith [hc.1])
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind)) J
  obtain ⟨Kot, hKot0, hot⟩ :=
    fan_step_slow_ring_s_unq_4_aux_p3c_rows_dc_ot_core (J := J) hσM1 hD hDM1 hC hCM1 (le_refl Y)
    hMH0 hMH hA0 hA hCi0 hCi
  obtain ⟨Kh, hKh0, hhold⟩ :=
    fan_step_slow_ring_s_unq_4_aux_p3c_rows_dc_hold_core (J := J) hC hCM1 hYC hA0 hA hCi0 hCi
  refine ⟨Kot + Kh, by positivity, ?_⟩
  intro ψ₀ σv D sv slo shi B Cfun hψ hψ1 hσ hDm hsv hlohi hB hCs hCI hCd
  have hσ' : |σv| ≤ σM := by
    rw [hσM]; have := abs_le_max_abs_abs hσ.1 hσ.2; linarith
  have hCI' : ∀ s ∈ Icc slo shi, sv ≤ s → Clo ≤ Cfun s ∧ Cfun s ≤ CM := fun s hs hsvs ↦
    ⟨(hCI s hs hsvs).1, (hCI s hs hsvs).2.trans
      ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
  have hD0 : 0 < D := hD.trans_le hDm.1
  refine ⟨fun x hx hlox hxhi i hi ↦ ?_, fun x hx hlox hxhi i hi ↦ ?_⟩
  · have h := hot ψ₀ σv D sv slo shi B Cfun hψ hψ1 hσ' hDm.1 (hDm.2.trans (le_max_left _ _)) hsv
        hlohi hB hCs hCI' hCd x hx hlox hxhi i hi
    have h1B : (0 : ℝ) ≤ (1 + B) ^ i := by positivity
    exact h.trans (by nlinarith)
  · have h := hhold ψ₀ D sv slo shi B Cfun hψ hψ1 hD0 hsv hB hCs hCI' hCd x hx hlox hxhi i hi
    have h1B : (0 : ℝ) ≤ (1 + B) ^ i := by positivity
    exact h.trans (by nlinarith)

/-- The derivatives of the flat step derivative are bounded. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_du_dflat (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ n, ∀ x : ℝ, ‖iteratedFDeriv ℝ i (deriv flatStep) x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_flat (n + 1)
  refine ⟨M, hM0, fun i hi x ↦ ?_⟩
  have h := hM (i + 1) (by omega) x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h ⊢
  rwa [iteratedDeriv_succ'] at h

/-- Rows of `s ↦ flatStep'(a s + b)`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_du_dH {V : Set ℝ} (hV : IsOpen V)
    {x : ℝ} (hx : x ∈ V)
    (a b B M : ℝ) {n : ℕ}
    (hB : 0 ≤ B) (hM0 : 0 ≤ M)
    (hM : ∀ i ≤ n, ∀ y : ℝ, ‖iteratedFDeriv ℝ i (deriv flatStep) y‖ ≤ M) :
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun s : ℝ ↦ deriv flatStep (a * s + b)) V x‖ ≤
      ((Nat.factorial n : ℝ) * M * (max 1 |a|) ^ n) * (1 + B) ^ i := by
  have hdc : ContDiff ℝ ∞ (deriv flatStep) := by
    have h := ReducedSystem.flatStep_contDiff.iterate_deriv 1
    simpa using h
  have e : (fun s : ℝ ↦ deriv flatStep (a * s + b)) =
      deriv flatStep ∘ (fun s : ℝ ↦ a * s + b) := rfl
  rw [e]
  have haff : ContDiff ℝ ∞ (fun s : ℝ ↦ a * s + b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  refine ReducedSystem.flatRealizedControl_derivs_bounded_aux_comp (f := fun s : ℝ ↦ a * s + b) hV
      isOpen_univ hdc.contDiffOn
    haff.contDiffOn (fun _ _ ↦ mem_univ _) hx hM0 (le_max_left _ _) hB
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hM i hi _) ?_
  intro i hi1 _
  rw [iteratedFDerivWithin_of_isOpen i hV hx,
      ReducedSystem.flatRealizedControl_derivs_bounded_aux_affine]
  have h1B : (1 : ℝ) ≤ (1 + B) ^ i := one_le_pow₀ (by linarith)
  have hm : |a| ≤ max 1 |a| := le_max_right _ _
  have hm1 : (1 : ℝ) ≤ max 1 |a| := le_max_left _ _
  split_ifs
  · omega
  · nlinarith
  · positivity

set_option maxHeartbeats 800000 in
-- 286710 heartbeats: 40 `positivity`, 26 `linarith`; 416-line proof, 19-line statement
/-- Rows of the `u` derivative of the over-tilt control along the child coefficient. -/
private theorem fan_step_slow_ring_s_unq_4_aux_p3c_du_ot {J : ℕ}
    {σM Dlo DM Clo CM Y MH MH' A' Ci : ℝ}
    (hσM : 1 ≤ σM) (hDlo : 0 < Dlo) (hDM : 1 ≤ DM) (hClo : 0 < Clo) (hCM : 1 ≤ CM)
    (hY : 2 + (1 + σM * DM) / Clo + 1 / Clo ≤ Y)
    (hMH0 : 0 ≤ MH) (hMH : ∀ i ≤ J, ∀ y : ℝ, ‖iteratedFDeriv ℝ i flatStep y‖ ≤ MH)
    (hMH0' : 0 ≤ MH') (hMH' : ∀ i ≤ J, ∀ y : ℝ, ‖iteratedFDeriv ℝ i (deriv flatStep) y‖ ≤ MH')
    (hA0 : 0 ≤ A') (hA : ∀ ψ : ℝ, 0 < ψ → ψ ≤ 1 / 100 → ∀ i ≤ J, ∀ y ∈ Icc (-Y) Y,
      ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ (1 + (ψ * y) ^ 2)⁻¹) y‖ ≤ A')
    (hCi0 : 0 ≤ Ci) (hCi : ∀ i ≤ J, ∀ c ∈ Icc Clo CM,
      ‖iteratedFDerivWithin ℝ i (fun c : ℝ ↦ c⁻¹) (Ioi (Clo / 2)) c‖ ≤ Ci) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ₀ σv D sv lo hi B : ℝ) (Cfun : ℝ → ℝ), 0 < ψ₀ → ψ₀ ≤ 1 / 100 → |σv| ≤ σM →
      Dlo ≤ D → D ≤ DM → 0 < sv → lo < hi → 0 ≤ B → ContDiffOn ℝ ∞ Cfun (Icc lo hi) →
      (∀ s ∈ Icc lo hi, sv ≤ s → Clo ≤ Cfun s ∧ Cfun s ≤ CM) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc lo hi, |iteratedDerivWithin i Cfun (Icc lo hi) s| ≤ B ^ i) →
      ∀ x ∈ Ioo sv (sv + D), lo < x → x < hi → ∀ i ≤ J,
        |iteratedDerivWithin i (fun s ↦
            deriv (fun u ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u (Cfun s)) (s - sv))
              (Icc lo hi) x| ≤
          K * (1 + B) ^ i := by
  refine ⟨(2 ^ J *
      ((2 ^ J * (2 ^ J * CM * 2) * (2 ^ J * 5 * ((Nat.factorial J : ℝ) * MH' * 5 ^ J))) +
        (2 ^ J *
          ((2 ^ J * ((2 ^ J * (2 ^ J * σM * (1 + 1 / Dlo)) * (1 + 1 / Dlo)) +
            (2 ^ J * (2 ^ J * (2 ^ J * 2 * (σM * (1 + DM))) * (1 + 1 / Dlo)) * (1 / Dlo))) *
      (1 + ((Nat.factorial J : ℝ) * MH * 5 ^ J))) +
      (2 ^ J * (2 ^ J * (2 ^ J * (σM * (1 + DM)) * (1 + 1 / Dlo)) * (1 + 1 / Dlo)) *
        (2 ^ J * 5 * ((Nat.factorial J : ℝ) * MH' * 5 ^ J)))) *
          ((Nat.factorial J : ℝ) * MH * 5 ^ J)) +
        (2 ^ J * (1 + (2 ^ J * (2 ^ J * (2 ^ J * (σM * (1 + DM)) * (1 + 1 / Dlo)) * (1 + 1 / Dlo)) *
          (1 + ((Nat.factorial J : ℝ) * MH * 5 ^ J)))) *
      (2 ^ J * 5 * ((Nat.factorial J : ℝ) * MH' * 5 ^ J)))) *
      (2 ^ J * ((Nat.factorial J : ℝ) * Ci) *
        ((Nat.factorial J : ℝ) * A' *
          (max 1 ((2 ^ J * 2 * (1 + ((Nat.factorial J : ℝ) * MH * 5 ^ J))) +
            (2 ^ J *
              (2 ^ J *
                (1 + (2 ^ J * (2 ^ J * (2 ^ J * (σM * (1 + DM)) * (1 + 1 / Dlo)) * (1 + 1 / Dlo)) *
                  (1 + ((Nat.factorial J : ℝ) * MH * 5 ^ J)))) *
                ((Nat.factorial J : ℝ) * MH * 5 ^ J)) * ((Nat.factorial J : ℝ) * Ci)))) ^ J))),
      by positivity, ?_⟩
  intro ψ₀ σv D sv lo hi B Cfun hψ hψ1 hσ hDl hDu _ _ hB hCs hCI hCd x hxI hlox hxhi
  have hD0 : 0 < D := hDlo.trans_le hDl
  set V := Ioo sv (sv + D) ∩ Ioo lo hi
  have hV : IsOpen V := isOpen_Ioo.inter isOpen_Ioo
  have hVs : V ⊆ Icc lo hi := fun s hs ↦ ⟨hs.2.1.le, hs.2.2.le⟩
  have hCI' : ∀ s ∈ V, Clo ≤ Cfun s ∧ Cfun s ≤ CM := fun s hs ↦ hCI s (hVs hs) hs.1.1.le
  have hx : x ∈ V := ⟨hxI, ⟨hlox, hxhi⟩⟩
  obtain ⟨htanpos, _, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ hψ1
  have hCpos : ∀ s ∈ V, 0 < Cfun s := fun s hs ↦ hClo.trans_le (hCI' s hs).1
  have haff : ∀ a b : ℝ, ContDiff ℝ ∞ (fun s : ℝ ↦ a * s + b) := fun a b ↦
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hHs : ∀ a b : ℝ, ContDiffOn ℝ ∞ (fun s : ℝ ↦ flatStep (a * s + b)) V := fun a b ↦
    (ReducedSystem.flatStep_contDiff.comp (haff a b)).contDiffOn
  have hCV : ContDiffOn ℝ ∞ Cfun V := hCs.mono hVs
  have hicV : ContDiffOn ℝ ∞ (fun s ↦ (Cfun s)⁻¹) V := hCV.inv (fun s hs ↦ (hCpos s hs).ne')
  set KH : ℝ := (Nat.factorial J : ℝ) * MH * 5 ^ J with hKH
  set Ka : ℝ := σM * (1 + DM) with hKa
  set Kl : ℝ := 1 + 1 / Dlo with hKl
  set KbP : ℝ := 2 ^ J * (2 ^ J * Ka * Kl) * Kl with hKbP
  set Kbt : ℝ := 2 ^ J * KbP * (1 + KH) with hKbt
  set Kinv : ℝ := (Nat.factorial J : ℝ) * Ci with hKinv
  set KT2 : ℝ := 2 ^ J * (2 ^ J * (1 + Kbt) * KH) * Kinv with hKT2
  set KT1 : ℝ := 2 ^ J * 2 * (1 + KH) with hKT1
  set KA : ℝ := max 1 (KT1 + KT2) with hKA
  have hKH0 : 0 ≤ KH := by positivity
  have hKa0 : 0 ≤ Ka := by positivity
  have hKl0 : 0 ≤ Kl := by positivity
  have hKbP0 : 0 ≤ KbP := by positivity
  have hKinv0 : 0 ≤ Kinv := by positivity
  have e5 : max 1 |(5 : ℝ)| = 5 := by norm_num
  have hH₁ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_H hV hx 5 (-(5 * sv))
      B MH hB hMH0 hMH
  have hH₂ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_H hV hx 5 (-(5 * (sv + D)) + 1)
      B MH hB hMH0 hMH
  have hdc : ContDiff ℝ ∞ (deriv flatStep) := by
    have h := ReducedSystem.flatStep_contDiff.iterate_deriv 1
    simpa using h
  have hdHs : ∀ a b : ℝ, ContDiffOn ℝ ∞ (fun s : ℝ ↦ deriv flatStep (a * s + b)) V := fun a b ↦
    (hdc.comp (haff a b)).contDiffOn
  have hdH₁ := fan_step_slow_ring_s_unq_4_aux_p3c_du_dH hV hx 5 (-(5 * sv)) B MH' hB hMH0' hMH'
  have hdH₂ := fan_step_slow_ring_s_unq_4_aux_p3c_du_dH hV hx 5 (-(5 * (sv + D)) + 1) B
      MH' hB hMH0' hMH'
  rw [e5] at hH₁ hH₂ hdH₁ hdH₂
  set KdH : ℝ := (Nat.factorial J : ℝ) * MH' * 5 ^ J with hKdH
  have hKdH0 : 0 ≤ KdH := by positivity
  have hxs : 0 < x - sv ∧ x - sv < D := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  have hfa := ReducedSystem.flatRealizedControl_derivs_bounded_aux_affV hV hx σv
      (-(σv * sv)) Ka B hB
    (by
      rw [show σv * x + -(σv * sv) = σv * (x - sv) by ring, abs_mul, hKa]
      have : |x - sv| ≤ DM := by rw [abs_of_pos hxs.1]; linarith
      calc |σv| * |x - sv| ≤ σM * DM := mul_le_mul hσ this (abs_nonneg _) (by linarith)
        _ ≤ σM * (1 + DM) := by nlinarith)
    (by rw [hKa]; nlinarith)
  have hfl := ReducedSystem.flatRealizedControl_derivs_bounded_aux_affV hV hx (-(1 / D))
      (1 + sv / D) Kl B hB
    (by
      have e : -(1 / D) * x + (1 + sv / D) = 1 - (x - sv) / D := by ring
      rw [e, hKl]
      have h1 : 0 ≤ 1 - (x - sv) / D := by rw [sub_nonneg, div_le_one hD0]; linarith
      have h2 : 1 - (x - sv) / D ≤ 1 := by linarith [div_nonneg hxs.1.le hD0.le]
      rw [abs_of_nonneg h1]; have := one_div_pos.2 hDlo; linarith)
    (by rw [abs_neg, abs_of_pos (one_div_pos.2 hD0), hKl]
        have := one_div_le_one_div_of_le hDlo hDl; linarith)
  have hbP1 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J) hV
      (haff σv _).contDiffOn
      (haff _ _).contDiffOn hx hKa0 hKl0 hB
    (fun i _ ↦ hfa i) (fun i _ ↦ hfl i)
  have hbP := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)))
    hV ((haff σv _).mul (haff _ _)).contDiffOn (haff _ _).contDiffOn hx (by positivity) hKl0 hB hbP1
      (fun i _ ↦ hfl i)
  have h1H₂ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J) hV
      contDiffOn_const (hHs 5 _) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hH₂
  rw [abs_one] at h1H₂
  have hbt := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)))
    (g := fun y ↦ 1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))
    hV (((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn
      (contDiffOn_const.sub (hHs 5 _)) hx hKbP0
    (by positivity) hB hbP h1H₂
  have h1bt := ReducedSystem.flatRealizedControl_derivs_bounded_aux_add (n := J) hV contDiffOn_const
    ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _))) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hbt
  rw [abs_one] at h1bt
  have hP := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ 1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))))
    (g := fun y ↦ flatStep (5 * y + -(5 * sv)))
    hV (contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))) (hHs 5 _) hx (by positivity) hKH0 hB h1bt hH₁
  obtain ⟨hC1, hC0'⟩ := fan_step_slow_ring_s_unq_4_aux_p3c_Cbd (J := J) hV hVs hx hB hCM
    (by rw [abs_of_pos (hCpos x hx)]; exact (hCI' x hx).2) hCd
  have hic := ReducedSystem.flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := fun c : ℝ ↦ c⁻¹)
      (f := Cfun) hV isOpen_Ioi
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind))
    hCV (fun s hs ↦ by simp only [mem_Ioi]; linarith [(hCI' s hs).1]) hx hCi0 le_rfl hB
    (fun i hi ↦ hCi i hi (Cfun x) ⟨(hCI' x hx).1, (hCI' x hx).2⟩) hC1
  rw [one_pow, mul_one] at hic
  have hT2 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
    (f := fun y ↦ (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
      (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y + -(5 * sv)))
    (g := fun y ↦ (Cfun y)⁻¹)
    hV ((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)) hicV hx (by positivity) hKinv0 hB hP hic
  have hτc : ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ Real.tan ψ₀ / ψ₀) V x‖ ≤
      2 * (1 + B) ^ i := fun i ↦
    (ReducedSystem.flatRealizedControl_derivs_bounded_aux_const _ V x hB i).trans
      (mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by positivity)]; linarith) (by positivity))
  have h1H₁ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J) hV
      contDiffOn_const (hHs 5 _) hx
    (fun i _ ↦ ReducedSystem.flatRealizedControl_derivs_bounded_aux_const 1 V x hB i) hH₁
  rw [abs_one] at h1H₁
  have hT1 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun _ : ℝ ↦ Real.tan ψ₀ / ψ₀)
    (g := fun y ↦ 1 - flatStep (5 * y + -(5 * sv))) hV contDiffOn_const
      (contDiffOn_const.sub (hHs 5 _)) hx
    (by norm_num) (by positivity) hB (fun i _ ↦ hτc i) h1H₁
  set Af : ℝ → ℝ := fun y ↦ Real.tan ψ₀ / ψ₀ * (1 - flatStep (5 * y + -(5 * sv))) +
    (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y +
        -(5 * sv)) * (Cfun y)⁻¹ with hAf
  have hAfs : ContDiffOn ℝ ∞ Af V :=
    (contDiffOn_const.mul (contDiffOn_const.sub (hHs 5 _))).add
      (((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
        (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV)
  have hAfb := ReducedSystem.flatRealizedControl_derivs_bounded_aux_add (n := J) hV
      (contDiffOn_const.mul (contDiffOn_const.sub (hHs 5 _)))
    (((contDiffOn_const.add ((((haff σv _).mul (haff _ _)).mul (haff _ _)).contDiffOn.mul
      (contDiffOn_const.sub (hHs 5 _)))).mul (hHs 5 _)).mul hicV) hx hT1 hT2
  have hH01 : ∀ z : ℝ, 0 ≤ flatStep z ∧ flatStep z ≤ 1 :=
    ReducedSystem.flatRealizedControl_smooth_step_aux
  have hAfx : Af x ∈ Icc (-Y) Y := by
    have h1 := hH01 (5 * x + -(5 * sv))
    have h2 := hH01 (5 * x + (-(5 * (sv + D)) + 1))
    have hl : 0 ≤ -(1 / D) * x + (1 + sv / D) ∧ -(1 / D) * x + (1 + sv / D) ≤ 1 := by
      have e : -(1 / D) * x + (1 + sv / D) = 1 - (x - sv) / D := by ring
      rw [e]; exact ⟨by rw [sub_nonneg, div_le_one hD0]; linarith,
          by linarith [div_nonneg hxs.1.le hD0.le]⟩
    have ha : |σv * x + -(σv * sv)| ≤ σM * DM := by
      rw [show σv * x + -(σv * sv) = σv * (x - sv) by ring, abs_mul]
      have : |x - sv| ≤ DM := by rw [abs_of_pos hxs.1]; linarith
      exact mul_le_mul hσ this (abs_nonneg _) (by linarith)
    have hbPx : |(σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
        (-(1 / D) * x + (1 + sv / D))| ≤ σM * DM := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl.1]
      calc |σv * x + -(σv * sv)| * (-(1 / D) * x + (1 + sv / D)) * (-(1 / D) * x + (1 + sv / D))
          ≤ σM * DM * 1 * 1 := by
            refine mul_le_mul (mul_le_mul ha hl.2 hl.1 (by positivity)) hl.2 hl.1 (by positivity)
        _ = σM * DM := by ring
    have hCx : 0 < Cfun x := hCpos x hx
    have hinv : (Cfun x)⁻¹ ≤ 1 / Clo := by rw [one_div]; exact inv_anti₀ hClo (hCI' x hx).1
    have hinv0 : 0 ≤ (Cfun x)⁻¹ := by positivity
    have hT1x : |Real.tan ψ₀ / ψ₀ * (1 - flatStep (5 * x + -(5 * sv)))| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (by linarith [h1.2])]
      have := mul_le_mul hτ2 (by linarith [h1.1] : 1 - flatStep (5 * x + -(5 * sv)) ≤ 1)
          (by linarith [h1.2]) (by norm_num)
      linarith
    have hq : |1 + (σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
        (-(1 / D) * x + (1 + sv / D)) *
        (1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))| ≤ 1 + σM * DM := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg
          (by linarith [h2.2] : 0 ≤ 1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))]
      have :=
        mul_le_mul hbPx (by linarith [h2.1] : 1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)) ≤ 1)
        (by linarith [h2.2]) (by positivity)
      linarith
    have hT2x : |(1 + (σv * x + -(σv * sv)) * (-(1 / D) * x + (1 + sv / D)) *
        (-(1 / D) * x + (1 + sv / D)) *
        (1 - flatStep (5 * x + (-(5 * (sv + D)) + 1)))) * flatStep (5 * x +
          -(5 * sv)) * (Cfun x)⁻¹| ≤
        (1 + σM * DM) / Clo := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg hinv0]
      calc _ ≤ (1 + σM * DM) * 1 * (1 / Clo) :=
            mul_le_mul (mul_le_mul hq h1.2 h1.1 (by positivity)) hinv hinv0 (by positivity)
        _ = (1 + σM * DM) / Clo := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add hT1x hT2x)
    have hY' : 2 + (1 + σM * DM) / Clo ≤ Y := by have := one_div_pos.2 hClo; linarith
    simp only [hAf]
    exact ⟨by linarith [(abs_le.mp (hsum.trans hY')).1], (abs_le.mp (hsum.trans hY')).2⟩
  have hgp : ContDiff ℝ ∞ (fun z : ℝ ↦ (1 + (ψ₀ * z) ^ 2)⁻¹) :=
    (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).inv (fun z ↦ by positivity)
  have hKA1 : 1 ≤ KA := le_max_left _ _
  have hcomp := ReducedSystem.flatRealizedControl_derivs_bounded_aux_comp (n := J)
      (g := (fun z : ℝ ↦ (1 + (ψ₀ * z) ^ 2)⁻¹)) (f := Af)
    hV isOpen_univ hgp.contDiffOn hAfs (fun _ _ ↦ mem_univ _) hx hA0 hKA1 hB
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hA ψ₀ hψ hψ1 i hi (Af x) hAfx)
    (fun i _ hi ↦ (hAfb i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hig := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ (Cfun y)⁻¹)
      (g := (fun z : ℝ ↦ (1 + (ψ₀ * z) ^ 2)⁻¹) ∘ Af) hV hicV (hgp.comp_contDiffOn hAfs) hx hKinv0
    (by positivity) hB hic hcomp
  have hc5 : ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ (5 : ℝ)) V x‖ ≤
      5 * (1 + B) ^ i := fun i ↦ by
    have h := ReducedSystem.flatRealizedControl_derivs_bounded_aux_const (5 : ℝ) V x hB i;
        rwa [abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h
  have hc2 : ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ (2 : ℝ)) V x‖ ≤
      2 * (1 + B) ^ i := fun i ↦ by
    have h := ReducedSystem.flatRealizedControl_derivs_bounded_aux_const (2 : ℝ) V x hB i;
        rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have hcσ : ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ σv) V x‖ ≤ σM * (1 + B) ^ i := fun i ↦
    (ReducedSystem.flatRealizedControl_derivs_bounded_aux_const σv V x hB i).trans
      (mul_le_mul_of_nonneg_right hσ (by positivity))
  have hcD : ∀ i : ℕ, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ ↦ -(1 / D)) V x‖ ≤
      (1 / Dlo) * (1 + B) ^ i := fun i ↦
    (ReducedSystem.flatRealizedControl_derivs_bounded_aux_const (-(1 / D)) V x hB i).trans
      (mul_le_mul_of_nonneg_right
      (by rw [abs_neg, abs_of_pos (one_div_pos.2 hD0)]; exact one_div_le_one_div_of_le hDlo hDl)
        (by positivity))
  have hσM0 : (0 : ℝ) ≤ σM := by linarith
  have hCM0 : (0 : ℝ) ≤ CM := by linarith
  have h5d1 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun _ : ℝ ↦ (5 : ℝ))
      (g := fun y ↦ deriv flatStep (5 * y + -(5 * sv))) hV contDiffOn_const (hdHs 5 _) hx
    (by norm_num) hKdH0 hB (fun i _ ↦ hc5 i) hdH₁
  have h5d2 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun _ : ℝ ↦ (5 : ℝ))
      (g := fun y ↦ deriv flatStep (5 * y + (-(5 * (sv + D)) + 1))) hV
      contDiffOn_const (hdHs 5 _) hx
    (by norm_num) hKdH0 hB (fun i _ ↦ hc5 i) hdH₂
  have hCt := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J) (f := Cfun)
      (g := fun _ : ℝ ↦ Real.tan ψ₀ / ψ₀) hV hCV contDiffOn_const hx hCM0 (by norm_num) hB
    hC0' (fun i _ ↦ hτc i)
  have hU1 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ Cfun y * (Real.tan ψ₀ / ψ₀))
      (g := fun y ↦ 5 * deriv flatStep (5 * y + -(5 * sv))) hV
    (hCV.mul contDiffOn_const) (contDiffOn_const.mul (hdHs 5 _)) hx (by positivity)
      (by positivity) hB hCt h5d1
  have hσl := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun _ : ℝ ↦ σv)
      (g := fun y ↦ (-(1 / D) * y + (1 + sv / D))) hV contDiffOn_const (haff _ _).contDiffOn
      hx hσM0 hKl0 hB
    (fun i _ ↦ hcσ i) (fun i _ ↦ hfl i)
  have hσll := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ σv * (-(1 / D) * y + (1 + sv / D)))
      (g := fun y ↦ (-(1 / D) * y + (1 + sv / D))) hV (contDiffOn_const.mul (haff _ _).contDiffOn)
      (haff _ _).contDiffOn hx
    (by positivity) hKl0 hB hσl (fun i _ ↦ hfl i)
  have h2fa := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun _ : ℝ ↦ (2 : ℝ))
      (g := fun y ↦ (σv * y + -(σv * sv))) hV contDiffOn_const (haff σv _).contDiffOn hx
      (by norm_num) hKa0 hB
    (fun i _ ↦ hc2 i) (fun i _ ↦ hfa i)
  have h2fal := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ 2 * (σv * y + -(σv * sv)))
      (g := fun y ↦ (-(1 / D) * y + (1 + sv / D))) hV (contDiffOn_const.mul (haff σv _).contDiffOn)
      (haff _ _).contDiffOn hx
    (by positivity) hKl0 hB h2fa (fun i _ ↦ hfl i)
  have h2falD := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ 2 * (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)))
      (g := fun _ : ℝ ↦ -(1 / D)) hV
    ((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn) contDiffOn_const hx
      (by positivity) (by positivity) hB h2fal (fun i _ ↦ hcD i)
  have hbd := ReducedSystem.flatRealizedControl_derivs_bounded_aux_add (n := J) hV
      ((contDiffOn_const.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn)
    (((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn).mul contDiffOn_const)
      hx hσll h2falD
  have hb1 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ (σv * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) +
        2 * (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D))))
      (g := fun y ↦ 1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))) hV
    (((contDiffOn_const.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).add
      (((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn).mul
        contDiffOn_const))
    (contDiffOn_const.sub (hHs 5 _)) hx (by positivity) (by positivity) hB hbd h1H₂
  have hb2 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
        (-(1 / D) * y + (1 + sv / D)))
      (g := fun y ↦ 5 * deriv flatStep (5 * y + (-(5 * (sv + D)) + 1))) hV
    (((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn)
      (contDiffOn_const.mul (hdHs 5 _)) hx hKbP0 (by positivity) hB hbP h5d2
  have hb3 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J) hV
    ((((contDiffOn_const.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).add
      (((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn).mul
        contDiffOn_const)).mul
      (contDiffOn_const.sub (hHs 5 _)))
    ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
      (contDiffOn_const.mul (hdHs 5 _))) hx hb1 hb2
  have hU2 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ (σv * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) +
        2 * (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D))) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))) - (σv * y + -(σv * sv)) *
      (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
      (5 * deriv flatStep (5 * y + (-(5 * (sv + D)) + 1))))
      (g := fun y ↦ flatStep (5 * y + -(5 * sv))) hV
    (((((contDiffOn_const.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).add
      (((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn).mul
        contDiffOn_const)).mul
      (contDiffOn_const.sub (hHs 5 _))).sub
        ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
          (contDiffOn_const.mul (hdHs 5 _))))
    (hHs 5 _) hx (by positivity) hKH0 hB hb3 hH₁
  have hU3 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J)
      (f := fun y ↦ 1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) *
        (-(1 / D) * y + (1 + sv / D)) * (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))))
      (g := fun y ↦ 5 * deriv flatStep (5 * y + -(5 * sv))) hV
    (contDiffOn_const.add
      ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
        (contDiffOn_const.sub (hHs 5 _))))
    (contDiffOn_const.mul (hdHs 5 _)) hx (by positivity) (by positivity) hB h1bt h5d1
  have hU23 := ReducedSystem.flatRealizedControl_derivs_bounded_aux_add (n := J) hV
    ((((((contDiffOn_const.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).add
      (((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn).mul
        contDiffOn_const)).mul
      (contDiffOn_const.sub (hHs 5 _))).sub
        ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
          (contDiffOn_const.mul (hdHs 5 _)))).mul (hHs 5 _))
    ((contDiffOn_const.add
      ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
        (contDiffOn_const.sub (hHs 5 _)))).mul (contDiffOn_const.mul (hdHs 5 _)))
    hx hU2 hU3
  set Nf : ℝ → ℝ := fun y ↦
      ((σv * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) +
        2 * (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D))) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))) - (σv * y + -(σv * sv)) *
      (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
      (5 * deriv flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y + -(5 * sv)) +
      (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
        (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * (5 * deriv flatStep (5 * y + -(5 * sv))) -
      Cfun y * (Real.tan ψ₀ / ψ₀) * (5 * deriv flatStep (5 * y + -(5 * sv))) with hNf
  have hNfs : ContDiffOn ℝ ∞ Nf V :=
    (((((((contDiffOn_const.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).add
      (((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn).mul
        contDiffOn_const)).mul
      (contDiffOn_const.sub (hHs 5 _))).sub
        ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
          (contDiffOn_const.mul (hdHs 5 _)))).mul (hHs 5 _)).add
      ((contDiffOn_const.add
        ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
          (contDiffOn_const.sub (hHs 5 _)))).mul (contDiffOn_const.mul (hdHs 5 _)))).sub
      ((hCV.mul contDiffOn_const).mul (contDiffOn_const.mul (hdHs 5 _)))
  have hN := ReducedSystem.flatRealizedControl_derivs_bounded_aux_sub (n := J)
      (f := fun y ↦
        ((σv * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) +
          2 * (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D))) *
      (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1))) - (σv * y + -(σv * sv)) *
      (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
      (5 * deriv flatStep (5 * y + (-(5 * (sv + D)) + 1)))) * flatStep (5 * y + -(5 * sv)) +
        (1 + (σv * y + -(σv * sv)) * (-(1 / D) * y + (1 + sv / D)) * (-(1 / D) * y + (1 + sv / D)) *
          (1 - flatStep (5 * y + (-(5 * (sv + D)) + 1)))) *
        (5 * deriv flatStep (5 * y + -(5 * sv))))
      (g := fun y ↦ Cfun y * (Real.tan ψ₀ / ψ₀) * (5 * deriv flatStep (5 * y + -(5 * sv)))) hV
    (((((((contDiffOn_const.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).add
      (((contDiffOn_const.mul (haff σv _).contDiffOn).mul (haff _ _).contDiffOn).mul
        contDiffOn_const)).mul
      (contDiffOn_const.sub (hHs 5 _))).sub
        ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
          (contDiffOn_const.mul (hdHs 5 _)))).mul (hHs 5 _)).add
      ((contDiffOn_const.add
        ((((haff σv _).contDiffOn.mul (haff _ _).contDiffOn).mul (haff _ _).contDiffOn).mul
          (contDiffOn_const.sub (hHs 5 _)))).mul (contDiffOn_const.mul (hdHs 5 _))))
    ((hCV.mul contDiffOn_const).mul (contDiffOn_const.mul (hdHs 5 _))) hx hU23 hU1
  have hQ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_mul (n := J) (f := Nf)
      (g := fun y ↦ (Cfun y)⁻¹ * ((fun z : ℝ ↦ (1 + (ψ₀ * z) ^ 2)⁻¹) ∘ Af) y) hV hNfs
    (hicV.mul (hgp.comp_contDiffOn hAfs)) hx (by positivity) (by positivity) hB hN hig
  have hEq :
      EqOn (fun s ↦ deriv (fun u ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u (Cfun s)) (s - sv))
      (fun y ↦ Nf y * ((Cfun y)⁻¹ * ((fun z : ℝ ↦ (1 + (ψ₀ * z) ^ 2)⁻¹) ∘ Af) y)) V := by
    intro s hs
    have hCs0 : Cfun s ≠ 0 := (hCpos s hs).ne'
    have e1 : (s - sv) / ReducedSystem.u0 = 5 * s + -(5 * sv) := by unfold ReducedSystem.u0; ring
    have e2 : (s - sv - D + ReducedSystem.u0) / ReducedSystem.u0 =
        5 * s + (-(5 * (sv + D)) + 1) := by unfold ReducedSystem.u0; ring
    have hu0 : ReducedSystem.u0 = 1 / 5 := rfl
    have hβ : ReducedSystem.flatBeta ψ₀ σv D (s - sv) (Cfun s) / Cfun s = Af s := by
      simp only [hAf]
      unfold ReducedSystem.flatBeta ReducedSystem.flatHump bProfile
      rw [e1, e2]
      field_simp
      ring
    have hβ' : deriv (fun u' ↦ ReducedSystem.flatBeta ψ₀ σv D u' (Cfun s)) (s - sv) = Nf s := by
      rw [(fan_step_slow_ring_s_unq_4_aux_p3c_dbeta_eq ψ₀ σv D (s - sv) (Cfun s)).deriv]
      simp only [hNf]
      unfold ReducedSystem.flatHump bProfile
      rw [e1, e2, hu0]
      field_simp
      ring
    change deriv (fun u ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u (Cfun s)) (s - sv) =
        Nf s * ((Cfun s)⁻¹ * ((fun z : ℝ ↦ (1 + (ψ₀ * z) ^ 2)⁻¹) ∘ Af) s)
    rw [fan_step_slow_ring_s_unq_4_aux_p3c_du_ot_eq ψ₀ σv D (s - sv) (Cfun s) hψ hCs0, hβ',
        mul_div_assoc, hβ, Function.comp_apply,
      div_eq_mul_inv, mul_inv]
  intro i hi
  rw [fan_step_slow_ring_s_unq_4_aux_p3c_within hV hVs hx hEq i]
  have h := hQ i hi
  simp only [hKH, hKa, hKl, hKbP, hKbt, hKinv, hKT2, hKT1, hKA, hKdH] at h ⊢
  exact h.trans (le_of_eq (by ring))

/-- Rows of the `u` derivative of the realized control. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_rows_du (J : ℕ) (σlo σhi Dlo Dhi Clo Chi : ℝ)
    (hD : 0 < Dlo) (hC : 0 < Clo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ₀ σv D sv lo hi B : ℝ) (Cfun : ℝ → ℝ),
      0 < ψ₀ → ψ₀ ≤ 1 / 100 → σv ∈ Icc σlo σhi → D ∈ Icc Dlo Dhi → 0 < sv → lo < hi → 0 ≤ B →
      ContDiffOn ℝ ∞ Cfun (Icc lo hi) → (∀ s ∈ Icc lo hi, sv ≤ s → Cfun s ∈ Icc Clo Chi) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc lo hi, |iteratedDerivWithin i Cfun (Icc lo hi) s| ≤ B ^ i) →
      (∀ x ∈ Ioo sv (sv + D), lo < x → x < hi → ∀ i ≤ J,
        |iteratedDerivWithin i (fun s ↦
            deriv (fun u ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u (Cfun s))
              (s - sv)) (Icc lo hi) x|
          ≤ K * (1 + B) ^ i) ∧
      (∀ x ∈ Ioo 0 sv, lo < x → x < hi →
            ∀ i ≤ J, |iteratedDerivWithin i (deriv flatStep) (Icc lo hi) x| ≤ K * (1 + B) ^ i) := by
  set σM : ℝ := max |σlo| |σhi| + 1 with hσM
  set DM : ℝ := max Dhi 1
  set CM : ℝ := max (max |Chi| Clo) 1
  set Y : ℝ := 2 + (1 + σM * DM) / Clo + 1 / Clo with hYdef
  have hσM1 : 1 ≤ σM := by rw [hσM]; have := le_max_left |σlo| |σhi|; linarith [abs_nonneg σlo]
  have hDM1 : 1 ≤ DM := le_max_right _ _
  have hCM1 : 1 ≤ CM := le_max_right _ _
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  obtain ⟨MH, hMH0, hMH⟩ := ReducedSystem.flatRealizedControl_derivs_bounded_aux_flat J
  obtain ⟨MH', hMH0', hMH'⟩ := fan_step_slow_ring_s_unq_4_aux_p3c_du_dflat J
  obtain ⟨A', hA0, hA⟩ := fan_step_slow_ring_s_unq_4_aux_p3c_aux_garcp J Y hY0
  obtain ⟨Ci, hCi0, hCi⟩ :=
    ReducedSystem.flatRealizedControl_derivs_bounded_aux_cpt (f := fun c : ℝ ↦ c⁻¹)
      (isOpen_Ioi (a := Clo / 2))
    (isCompact_Icc (a := Clo) (b := CM)) (fun c hc ↦ by simp only [mem_Ioi]; linarith [hc.1])
    ((contDiffOn_inv ℝ).mono (fun c hc ↦ by grind)) J
  obtain ⟨Kot, hKot0, hot⟩ :=
    fan_step_slow_ring_s_unq_4_aux_p3c_du_ot (J := J) hσM1 hD hDM1 hC hCM1 (le_refl Y)
        hMH0 hMH hMH0' hMH'
    hA0 hA hCi0 hCi
  refine ⟨Kot + MH', by positivity, ?_⟩
  intro ψ₀ σv D sv slo shi B Cfun hψ hψ1 hσ hDm hsv hlohi hB hCs hCI hCd
  have hσ' : |σv| ≤ σM := by
    rw [hσM]; have := abs_le_max_abs_abs hσ.1 hσ.2; linarith
  have hCI' : ∀ s ∈ Icc slo shi, sv ≤ s → Clo ≤ Cfun s ∧ Cfun s ≤ CM := fun s hs hsvs ↦
    ⟨(hCI s hs hsvs).1, (hCI s hs hsvs).2.trans
      ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
  refine ⟨fun x hx hlox hxhi i hi ↦ ?_, fun x hx hlox hxhi i hi ↦ ?_⟩
  · have h := hot ψ₀ σv D sv slo shi B Cfun hψ hψ1 hσ' hDm.1 (hDm.2.trans (le_max_left _ _)) hsv
        hlohi hB hCs hCI' hCd x hx hlox hxhi i hi
    have h1B : (0 : ℝ) ≤ (1 + B) ^ i := by positivity
    exact h.trans (by nlinarith)
  · have hV : IsOpen (Ioo 0 sv ∩ Ioo slo shi) := isOpen_Ioo.inter isOpen_Ioo
    have hVs : Ioo 0 sv ∩ Ioo slo shi ⊆ Icc slo shi := fun s hs ↦ ⟨hs.2.1.le, hs.2.2.le⟩
    have hxV : x ∈ Ioo 0 sv ∩ Ioo slo shi := ⟨hx, ⟨hlox, hxhi⟩⟩
    rw [fan_step_slow_ring_s_unq_4_aux_p3c_within hV hVs hxV (fun _ _ ↦ rfl) i,
        iteratedFDerivWithin_of_isOpen i hV hxV]
    have h1B : (1 : ℝ) ≤ (1 + B) ^ i := one_le_pow₀ (by linarith)
    have := hMH' i hi x
    nlinarith

/-- Along the tower, a crossing has `sv > 1` and slope at most `3.31`. -/
theorem fan_step_slow_ring_s_unq_4_aux_p3c_sigmav_tower (NStar Cr Cg : ℝ → ℝ)
    {T : Tower.TowerData g κc Pr}
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (k : ℕ) (hk : 1 ≤ k)
    (hψ : 0 < T.pl.psi0 (k + 1)) (hψ1 : T.pl.psi0 (k + 1) ≤ 1 / 100)
    (sv σv : ℝ) (hsv : 0 < sv) (hsvS : sv < T.pl.slow k (T.pl.t (k + 1)))
    (hat : overTilt (T.pl.psi0 (k + 1)) (flatControl sv) (T.pl.childC k (T.pl.ofSlow k sv)) = 1)
    (hσ : HasDerivWithinAt (fun s ↦
      overTilt (T.pl.psi0 (k + 1)) (flatControl s) (T.pl.childC k (T.pl.ofSlow k s)))
      σv (Iic sv) sv) :
    1 < sv ∧ |σv| ≤ 3.31 := by
  have hκ := hT.kpos
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hD, hrun⟩ := hT.run k hk
  obtain ⟨htkms, hmst1⟩ := hrun.tD_gt
  have htk1 : T.pl.t k ≤ T.pl.t (k + 1) := (hSF.t_strictMono (Nat.lt_succ_self k)).le
  have ht1I : T.pl.t (k + 1) ∈ T.pl.I k := ⟨htk1, le_rfl⟩
  have hmsI : T.pl.manStart (k + 1) ∈ Icc (T.pl.t k) (T.pl.t (k + 1)) := ⟨htkms.le, hmst1.le⟩
  have htIn : T.pl.tIn k ≤ T.pl.t k := by
    change T.pl.t (k - 1) ≤ T.pl.t k
    exact hSF.t_strictMono.monotone (Nat.sub_le k 1)
  obtain ⟨-, -, hIL, hΩlo, hAwin, -⟩ := hT.cond k hk (T.pl.t (k + 1)) ht1I
  have hIk := (hIL k hk le_rfl).1
  have hA0 : 0 < T.pl.Aflat k := hSF.A_pos k
  have hsf : 0 < T.pl.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ hA0)
  obtain ⟨hAlo, -⟩ := hAwin (T.pl.manStart (k + 1)) hmsI
  have hexp : (0.999999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
  have hAms : 0.999999 * T.pl.Aflat k ≤ T.pl.Agrad k (T.pl.manStart (k + 1)) := by
    have h := hexp.trans hAlo
    rwa [le_div_iff₀ hA0] at h
  have hAms_pos : 0 < T.pl.Agrad k (T.pl.manStart (k + 1)) := lt_of_lt_of_le (by positivity) hAms
  have hrt : 0 < Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) :=
    Real.sqrt_pos.2 (mul_pos hκ hAms_pos)
  have hϖ : 0 < T.pl.varpiS k := by
    change 0 < T.pl.psi0 (k + 1) * Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1)));
        exact mul_pos hψ hrt
  have hslow : ∀ t, T.pl.slow k t = T.pl.varpiS k * (t - T.pl.manStart (k + 1)) := fun _ ↦ rfl
  have hofSlow : ∀ s, T.pl.ofSlow k s = T.pl.manStart (k + 1) + s / T.pl.varpiS k := fun _ ↦ rfl
  set S := T.pl.slow k (T.pl.t (k + 1)) with hSdef
  have hofmem : ∀ s, 0 ≤ s → s ≤ S →
      T.pl.ofSlow k s ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)) := by
    intro s hs0 hsS
    rw [hofSlow]
    refine ⟨le_add_of_nonneg_right (div_nonneg hs0 hϖ.le), ?_⟩
    have h1 : s / T.pl.varpiS k ≤ T.pl.t (k + 1) - T.pl.manStart (k + 1) := by
      rw [div_le_iff₀ hϖ]; rw [hSdef, hslow] at hsS; linarith
    linarith
  have hsof : ∀ s, T.pl.slow k (T.pl.ofSlow k s) = s := fun s ↦ by grind
  obtain ⟨d, _, -, hbig, hsmall, hsol⟩ := hT.dress k
  have hLE : |d.Λ sv| ≤ 0.00032 ∧ |d.ηadd sv| ≤ 1e-10 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · exact ⟨(hbig (by omega)).lam sv, (hbig (by omega)).eta sv⟩
    · exact ⟨((hsmall h2).lam sv).trans (by norm_num), (hsmall h2).eta sv⟩
  set Φf : ℝ → ℝ := fun s ↦
      (T.pl.Omega k (T.pl.ofSlow k s) - T.pl.Omega k (T.pl.manStart (k + 1))) /
      Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) with hΦf
  have hz : ∀ s ∈ Ioo 0 S, HasDerivAt (fun s ↦ T.pl.childC k (T.pl.ofSlow k s))
      (Φf s + d.Λ s * T.pl.childC k (T.pl.ofSlow k s) + d.ηadd s) s := by
    intro s hs
    have h0 := (hasDerivAt_pi.1 (hsol.2 s hs)) 0
    have e : (fun s ↦ T.pl.zOf k s 0) = fun s ↦ T.pl.childC k (T.pl.ofSlow k s) := by
      funext s; simp [Tower.TowerData.zOf]
    rw [e] at h0
    refine h0.congr_deriv ?_
    simp [ReducedSystem.dressedRsField, ReducedSystem.Dressing.η, St.Φ, St.C,
        Tower.TowerData.zOf, hΦf]
    ring
  have hdrive1 := hT.drive k (T.pl.t (k + 1)) ht1I
  have hcoast : ∀ s ∈ Icc (0 : ℝ) 1, s < S → T.pl.childC k (T.pl.ofSlow k s) ≤ 3 / 5 := by
    intro s hs hsS
    have hu := hofmem s hs.1 hsS.le
    exact hdrive1.2.2.2.2.2.2.2.1 (T.pl.ofSlow k s) ⟨htkms.le.trans hu.1, hu.2⟩ hu.1
        (by rw [hsof]; exact hs.2)
  have huv := hofmem sv hsv.le hsvS.le
  have huvI : T.pl.ofSlow k sv ∈ T.pl.I k := ⟨htkms.le.trans huv.1, huv.2⟩
  have hdriveU := hT.drive k (T.pl.ofSlow k sv) huvI
  have hC7 : |T.pl.childC k (T.pl.ofSlow k sv)| ≤ 7 := by
    have hup : T.pl.childC k (T.pl.ofSlow k sv) ≤ 7 := hdriveU.2.2.2.2.1 huv.1
    have hlo : -1 ≤ T.pl.childC k (T.pl.ofSlow k sv) :=
      (hdriveU.2.2.2.2.2.2.1 (T.pl.ofSlow k sv) ⟨htkms.le.trans huv.1, le_rfl⟩).2 huv.1
    exact abs_le.2 ⟨by linarith, hup⟩
  have hΩu := hIk.Omega_le (T.pl.ofSlow k sv) ⟨htIn.trans (htkms.le.trans huv.1), huv.2⟩
      (htkms.le.trans huv.1)
  have hΩms := hIk.Omega_le (T.pl.manStart (k + 1)) ⟨htIn.trans htkms.le, hmst1.le⟩ htkms.le
  have hΩlo_u := hΩlo (T.pl.ofSlow k sv) ⟨htkms.le.trans huv.1, huv.2⟩
  have hΩlo_ms := hΩlo (T.pl.manStart (k + 1)) hmsI
  have hnum : |T.pl.Omega k (T.pl.ofSlow k sv) - T.pl.Omega k (T.pl.manStart (k + 1))| ≤
      (3.3 + 1e-6) * T.pl.sigmaFlat k := by
    obtain ⟨_, hu2⟩ := abs_le.mp hΩu
    obtain ⟨_, hm2⟩ := abs_le.mp hΩms
    rw [abs_le]; constructor <;> linarith
  have hden : 0.999 * T.pl.sigmaFlat k ≤ Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : T.pl.sigmaFlat k ^ 2 = κc * T.pl.Aflat k := by
      change Real.sqrt (κc * T.pl.Aflat k) ^ 2 = _; rw [Real.sq_sqrt (mul_pos hκ hA0).le]
    nlinarith [mul_le_mul_of_nonneg_left hAms hκ.le]
  have hM : |Φf sv| ≤ 3.3034 := by
    change |(T.pl.Omega k (T.pl.ofSlow k sv) - T.pl.Omega k (T.pl.manStart (k + 1))) /
        Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1)))| ≤ 3.3034
    rw [abs_div, abs_of_pos hrt, div_le_iff₀ hrt]
    calc |T.pl.Omega k (T.pl.ofSlow k sv) - T.pl.Omega k (T.pl.manStart (k + 1))| ≤
          (3.3 + 1e-6) * T.pl.sigmaFlat k := hnum
      _ ≤ 3.3034 * (0.999 * T.pl.sigmaFlat k) := by nlinarith [hsf]
      _ ≤ 3.3034 * Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) :=
        mul_le_mul_of_nonneg_left hden (by norm_num)
  have habs := fan_step_slow_ring_s_unq_4_aux_p3c_sigmav_abs (T.pl.psi0 (k + 1)) sv σv S
      3.3034 0.00032 1e-10
    (fun s ↦ T.pl.childC k (T.pl.ofSlow k s)) Φf d.Λ d.ηadd hψ hψ1 hsv hsvS hz hat hσ hcoast hM
      hLE.1 hLE.2 hC7
  obtain ⟨-, -, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ hψ1
  refine ⟨habs.1, habs.2.trans ?_⟩
  linarith

end SolutionConstruction
end Ring
end EulerBlowup
