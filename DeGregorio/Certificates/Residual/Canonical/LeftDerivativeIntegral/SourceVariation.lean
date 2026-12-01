/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Analysis.SpecialFunctions.Log.Bounds
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.Kernel
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.CoefficientEnvelopes

/-!
# Small third-source variation through the left half

The near source uses its checked `1/7` bound and the common logarithmic
translation integral. The distant source uses its separation from the targets
and the checked total mass `1.63`. This bounds the source displacement
by `1/448 + 163 |x-m|/300`, without division by the target coordinate.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis CAS.Splines
open CAS.Analysis
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- The checked cubic coefficients bound the third jet on `[0,8]`. -/
theorem abs_third_jet_le (i : Fin 8000) (hi : i.val < 6400) :
    |(candidateCenteredCoefficients 3 i 0 : ℝ)| ≤ 1 / 7 := by
  have he := candidatePanelCoefficients_sound 3 i 0 (0 : ℝ)
  norm_num [differentiateCubicCoefficients, Function.iterate_succ_apply',
    Fin.sum_univ_four] at he
  rw [ThirdSource.third_jet_eval] at he
  have hc := (Rat.cast_le (K := ℝ)).mpr (coefficient_envelopes.2 ⟨i.val, hi⟩)
  have hi' : (Fin.castAdd 1600 ⟨i.val, hi⟩ : Fin 8000) = i := Fin.ext rfl
  rw [hi'] at hc
  push_cast at hc
  rw [he, abs_mul, abs_mul]
  norm_num
  linarith

private theorem abs_kernel_sub_le_logs (x m y : ℝ) :
    |evenLogOriginKernel x y - evenLogOriginKernel m y| ≤
      |Real.log (x - y) - Real.log (m - y)| +
        |Real.log (x - -y) - Real.log (m - -y)| := by
  have hlog (z : ℝ) : Real.log (y - z) = Real.log (z - y) := by
    rw [← neg_sub z y, Real.log_neg_eq_log]
  unfold evenLogOriginKernel
  rw [hlog x, hlog m]
  have he : Real.log (x - y) + Real.log (y + x) - 2 * Real.log y -
      (Real.log (m - y) + Real.log (y + m) - 2 * Real.log y) =
        (Real.log (x - y) - Real.log (m - y)) +
          (Real.log (x - -y) - Real.log (m - -y)) := by
    simp only [sub_neg_eq_add, add_comm y]
    ring
  rw [he]
  exact abs_add_le _ _

/-- The local source bound and distant-source mass give a uniform half-cell modulus. -/
theorem abs_velocityThirdSource_sub_le {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 5) (hm : m ∈ Icc (0 : ℝ) 5)
    (hxm : |x - m| ≤ 1 / 1600) :
    |velocityThirdSource GlobalReplay.candidateSlopes x -
        velocityThirdSource GlobalReplay.candidateSlopes m| ≤
      1 / 448 + (163 / 300) * |x - m| := by
  let e (y : ℝ) := |Real.log (x - y) - Real.log (m - y)|
  have he (a b : ℝ) : IntervalIntegrable e volume a b :=
    intervalIntegrable_abs_log_sub a b x m
  have hen (a b : ℝ) : IntervalIntegrable (fun y ↦ e (-y)) volume a b := by
    simpa only [zero_sub, neg_neg] using (he (-a) (-b)).comp_sub_left 0
  have hk (a b : ℝ) : IntervalIntegrable
      (fun y ↦ |evenLogOriginKernel x y - evenLogOriginKernel m y|) volume a b :=
    ((intervalIntegrable_evenLogOriginKernel x a b).sub
      (intervalIntegrable_evenLogOriginKernel m a b)).abs
  have hp (i : Fin 8000) :
      |(candidateCenteredCoefficients 3 i 0 : ℝ)| *
          ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i,
            |evenLogOriginKernel x y - evenLogOriginKernel m y| ≤
        (1 / 7 : ℝ) *
          ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
            ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) +
        |(candidateCenteredCoefficients 3 i 0 : ℝ)| *
          ((1 / 800 : ℝ) * (|x - m| / 3)) := by
    have hlogs : 0 ≤ (1 / 7 : ℝ) *
        ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
          ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) := by
      apply mul_nonneg (by norm_num)
      exact add_nonneg
        (intervalIntegral.integral_nonneg_of_forall
          (referenceMesh.panelLeft_lt_panelRight i).le (fun _ ↦ abs_nonneg _))
        (intervalIntegral.integral_nonneg_of_forall
          (referenceMesh.panelLeft_lt_panelRight i).le (fun _ ↦ abs_nonneg _))
    by_cases hi : i.val < 6400
    · have hlocal := mul_le_mul_of_nonneg_right (abs_third_jet_le i hi)
        (intervalIntegral.integral_nonneg_of_forall (μ := volume)
          (referenceMesh.panelLeft_lt_panelRight i).le
          (fun y ↦ abs_nonneg (evenLogOriginKernel x y - evenLogOriginKernel m y)))
      have hkernel := intervalIntegral.integral_mono_on
        (referenceMesh.panelLeft_lt_panelRight i).le (hk _ _) ((he _ _).add (hen _ _))
        (fun y _ ↦ abs_kernel_sub_le_logs x m y)
      rw [intervalIntegral.integral_add (he _ _) (hen _ _)] at hkernel
      have hfar : 0 ≤ |(candidateCenteredCoefficients 3 i 0 : ℝ)| *
          ((1 / 800 : ℝ) * (|x - m| / 3)) := by positivity
      linarith
    · have hkernel := intervalIntegral.integral_mono_on
        (referenceMesh.panelLeft_lt_panelRight i).le (hk _ _) intervalIntegrable_const
        (fun y hy ↦ abs_evenLogOriginKernel_sub_le_far hx hm (show 8 ≤ y by
          have hl : (i.val : ℝ) / 800 ≤ y := hy.1
          have hi' : (6400 : ℝ) ≤ i.val := by exact_mod_cast (Nat.le_of_not_lt hi)
          linarith))
      simp only [intervalIntegral.integral_const, smul_eq_mul,
        referenceMesh_panel_width] at hkernel
      have hmul := mul_le_mul_of_nonneg_left hkernel
        (abs_nonneg (candidateCenteredCoefficients 3 i 0 : ℝ))
      linarith
  have hs := (abs_velocityThirdSource_sub_le_sum x m).trans
    (Finset.sum_le_sum (fun i _ ↦ hp i))
  have heq :
      (∑ i : Fin 8000,
        ((1 / 7 : ℝ) *
          ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
            ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) +
        |(candidateCenteredCoefficients 3 i 0 : ℝ)| *
          ((1 / 800 : ℝ) * (|x - m| / 3)))) =
        (1 / 7 : ℝ) * (∫ y in (-10 : ℝ)..10, e y) +
          ((1 / 800 : ℝ) * ∑ i : Fin 8000,
            |(candidateCenteredCoefficients 3 i 0 : ℝ)|) * (|x - m| / 3) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_integral_reference_panels he, sum_integral_reference_panels hen,
      intervalIntegral.integral_comp_neg, neg_zero,
      add_comm (∫ y in (0 : ℝ)..10, e y),
      intervalIntegral.integral_add_adjacent_intervals (he _ _) (he _ _),
      ← Finset.sum_mul]
    ring
  rw [heq] at hs
  have hlog := integral_abs_log_sub_le_half_cell
    (show x ∈ Icc (0 : ℝ) 10 from ⟨hx.1, by linarith [hx.2]⟩)
    (show m ∈ Icc (0 : ℝ) 10 from ⟨hm.1, by linarith [hm.2]⟩) hxm
  have hmass := mul_le_mul_of_nonneg_right ThirdSource.third_jet_mass_le
    (div_nonneg (abs_nonneg (x - m)) (by norm_num : (0 : ℝ) ≤ 3))
  change (∫ y in (-10 : ℝ)..10, e y) ≤ 1 / 64 at hlog
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
