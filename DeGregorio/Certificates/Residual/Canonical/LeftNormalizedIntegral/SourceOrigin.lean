/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.EvenLog
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.ProfileJets
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Norms
public import DeGregorio.Certificates.Residual.Panels.ThirdDerivative

/-!
# The third-velocity source near the origin

Even reflection must be taken before estimating the logarithmic convolution.
The checked third profile jet is at most `1/7` on `[0,2]`; the remaining source
has total mass at most `1.63`. Together these give a linear origin modulus for
the candidate source, without a logarithmic loss.

This controls the source term only. The second-jet jump logarithms in the
third-velocity boundary term remain separate.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis CAS.Splines intervalIntegral
open CAS.Analysis
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

private theorem third_log_panel_eq (i : Fin 8000) (z : ℝ) :
    polynomialLogPanel
        (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) z =
      (candidateCenteredCoefficients 3 i 0 : ℝ) *
        ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, Real.log (y - z) := by
  rw [← integral_polynomial_mul_log_sub]
  simp_rw [ThirdSource.third_jet_eval,
    show ∀ y : ℝ, Real.log (z - y) = Real.log (y - z) by
      intro y
      rw [← neg_sub y z, Real.log_neg_eq_log]]
  rw [intervalIntegral.integral_const_mul]

/-- The constant-jet convolution is continuous even across its source endpoints. -/
theorem continuous_candidate_velocityThirdSource :
    Continuous (velocityThirdSource GlobalReplay.candidateSlopes) := by
  have hpanel (i : Fin 8000) (a b : ℝ) : Continuous
      (polynomialLogPanel
        (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative a b) := by
    have hp : (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative =
        Polynomial.C (candidateCenteredCoefficients 3 i 0 : ℝ) := by
      apply Polynomial.funext
      intro x
      rw [ThirdSource.third_jet_eval, Polynomial.eval_C]
    rw [hp]
    have he : polynomialLogPanel (Polynomial.C (candidateCenteredCoefficients 3 i 0 : ℝ)) a b =
        fun x ↦ (candidateCenteredCoefficients 3 i 0 : ℝ) *
          (logMonomialPrimitive 0 (b - x) - logMonomialPrimitive 0 (a - x)) := by
      funext x
      simp [polynomialLogPanel]
    rw [he]
    exact (((continuous_logMonomialPrimitive 0).comp (continuous_const.sub continuous_id)).sub
      ((continuous_logMonomialPrimitive 0).comp (continuous_const.sub continuous_id))).const_mul _
  unfold velocityThirdSource
  exact continuous_finsetSum _ fun i _ ↦
    (hpanel i _ _).add ((hpanel i _ _).comp continuous_neg)

/-- The source displacement is the third-jet sum against the reflected kernel. -/
theorem velocityThirdSource_sub_zero_eq (x : ℝ) :
    velocityThirdSource GlobalReplay.candidateSlopes x -
        velocityThirdSource GlobalReplay.candidateSlopes 0 =
      ∑ i : Fin 8000, (candidateCenteredCoefficients 3 i 0 : ℝ) *
        ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, evenLogOriginKernel x y := by
  rw [velocityThirdSource, velocityThirdSource, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [third_log_panel_eq, neg_zero]
  have hl (z : ℝ) : IntervalIntegrable (fun y ↦ Real.log (y - z))
      volume (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    simpa only [sub_add_cancel] using
      (intervalIntegrable_log'
        (a := referenceMesh.panelLeft i - z) (b := referenceMesh.panelRight i - z)).comp_sub_right z
  have he : (∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      evenLogOriginKernel x y) =
      (∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, Real.log (y - x)) +
        (∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, Real.log (y - -x)) -
        2 * ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, Real.log (y - 0) := by
    have hl0 : IntervalIntegrable Real.log volume
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
      simpa only [sub_zero] using hl 0
    simp only [sub_zero]
    rw [← intervalIntegral.integral_add (hl x) (hl (-x)),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hl x).add (hl (-x))) (hl0.const_mul 2)]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [evenLogOriginKernel, sub_neg_eq_add]
  rw [he]
  cas

private theorem sum_integral_first_source_panels {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∑ i : Fin 1600, ∫ y in referenceMesh.panelLeft (i.castAdd 6400)..
      referenceMesh.panelRight (i.castAdd 6400), f y) = ∫ y in (0 : ℝ)..2, f y := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ (i : ℝ) / 800) (n := 1600)
    (fun i _ ↦ hf ((i : ℝ) / 800) (((i + 1 : ℕ) : ℝ) / 800))
  rw [Finset.sum_range] at h
  simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Fin.val_castAdd,
    Nat.cast_zero, zero_div, Nat.cast_ofNat,
    show (1600 : ℝ) / 800 = 2 by norm_num] using h

private theorem sum_near_source_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (∑ i : Fin 1600, |(candidateCenteredCoefficients 3 (i.castAdd 6400) 0 : ℝ)| *
      ∫ y in referenceMesh.panelLeft (i.castAdd 6400)..referenceMesh.panelRight (i.castAdd 6400),
        |evenLogOriginKernel x y|) ≤ (4 / 7) * x := by
  have hb (i : Fin 1600) :
      |(candidateCenteredCoefficients 3 (i.castAdd 6400) 0 : ℝ)| ≤ 1 / 7 := by
    have h := abs_panel_third_le_one_seventh i 0
    change |(profilePanel GlobalReplay.candidateSlopes
      (i.castAdd 6400)).derivative.derivative.derivative.eval 0| ≤ 1 / 7 at h
    rwa [ThirdSource.third_jet_eval] at h
  calc
    _ ≤ ∑ i : Fin 1600, (1 / 7 : ℝ) *
        ∫ y in referenceMesh.panelLeft (i.castAdd 6400)..referenceMesh.panelRight (i.castAdd 6400),
          |evenLogOriginKernel x y| := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hb i)
        (intervalIntegral.integral_nonneg_of_forall
          (referenceMesh.panelLeft_lt_panelRight _).le (fun y ↦ abs_nonneg _))
    _ = (1 / 7 : ℝ) * ∫ y in (0 : ℝ)..2, |evenLogOriginKernel x y| := by
      rw [← Finset.mul_sum,
        sum_integral_first_source_panels (fun a b ↦
          (intervalIntegrable_evenLogOriginKernel x a b).abs)]
    _ ≤ _ := by
      have h := integral_abs_evenLogOriginKernel_le hx (show x ≤ 2 by linarith)
      linarith

private theorem sum_far_source_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin 6400, |(candidateCenteredCoefficients 3 (Fin.natAdd 1600 i) 0 : ℝ)| *
      ∫ y in referenceMesh.panelLeft (Fin.natAdd 1600 i)..
        referenceMesh.panelRight (Fin.natAdd 1600 i), |evenLogOriginKernel x y|) ≤
      (163 / 300) * x ^ 2 := by
  have hp (i : Fin 6400) :
      (∫ y in referenceMesh.panelLeft (Fin.natAdd 1600 i)..
        referenceMesh.panelRight (Fin.natAdd 1600 i), |evenLogOriginKernel x y|) ≤
          (1 / 800 : ℝ) * (x ^ 2 / 3) := by
    have h := intervalIntegral.integral_mono_on
      (referenceMesh.panelLeft_lt_panelRight _).le
      (intervalIntegrable_evenLogOriginKernel x _ _).abs intervalIntegrable_const
      (fun y hy ↦ abs_evenLogOriginKernel_le_far hx (show 2 ≤ y by
        have hl : (2 : ℝ) ≤ referenceMesh.panelLeft (Fin.natAdd 1600 i) := by
          simp only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot,
            Fin.val_castSucc, Fin.val_natAdd, Nat.cast_add, Nat.cast_ofNat]
          have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
          linarith
        exact hl.trans hy.1))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, referenceMesh_panel_width] using h
  have hm : (1 / 800 : ℝ) *
      (∑ i : Fin 6400, |(candidateCenteredCoefficients 3 (Fin.natAdd 1600 i) 0 : ℝ)|) ≤
        163 / 100 := by
    have h := ThirdSource.third_jet_mass_le
    rw [Fin.sum_univ_add (a := 1600) (b := 6400)] at h
    have hn : (0 : ℝ) ≤
        ∑ i : Fin 1600, |(candidateCenteredCoefficients 3 (i.castAdd 6400) 0 : ℝ)| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  calc
    _ ≤ ∑ i : Fin 6400, |(candidateCenteredCoefficients 3 (Fin.natAdd 1600 i) 0 : ℝ)| *
        ((1 / 800 : ℝ) * (x ^ 2 / 3)) := by
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)
    _ = ((1 / 800 : ℝ) *
        (∑ i : Fin 6400, |(candidateCenteredCoefficients 3 (Fin.natAdd 1600 i) 0 : ℝ)|)) *
          (x ^ 2 / 3) := by
      rw [← Finset.sum_mul]
      rw [← mul_assoc, mul_comm
        (∑ i : Fin 6400, |(candidateCenteredCoefficients 3 (Fin.natAdd 1600 i) 0 : ℝ)|)
        (1 / 800)]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hm
        (div_nonneg (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 3))
      linarith

/-- Local third-jet and total-mass certificates give the source's origin modulus. -/
private theorem abs_velocityThirdSource_sub_zero_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |velocityThirdSource GlobalReplay.candidateSlopes x -
      velocityThirdSource GlobalReplay.candidateSlopes 0| ≤
        (4 / 7) * x + (163 / 300) * x ^ 2 := by
  rw [velocityThirdSource_sub_zero_eq]
  calc
    _ ≤ ∑ i : Fin 8000, |(candidateCenteredCoefficients 3 i 0 : ℝ)| *
        ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          |evenLogOriginKernel x y| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs
          (referenceMesh.panelLeft_lt_panelRight i).le) (abs_nonneg _)
    _ = (∑ i : Fin 1600, |(candidateCenteredCoefficients 3 (i.castAdd 6400) 0 : ℝ)| *
        ∫ y in referenceMesh.panelLeft (i.castAdd 6400)..referenceMesh.panelRight (i.castAdd 6400),
          |evenLogOriginKernel x y|) +
        ∑ i : Fin 6400, |(candidateCenteredCoefficients 3 (Fin.natAdd 1600 i) 0 : ℝ)| *
          ∫ y in referenceMesh.panelLeft (Fin.natAdd 1600 i)..
            referenceMesh.panelRight (Fin.natAdd 1600 i), |evenLogOriginKernel x y| := by
      exact Fin.sum_univ_add (a := 1600) (b := 6400) _
    _ ≤ _ := add_le_add (sum_near_source_le hx hx1) (sum_far_source_le ⟨hx.le, hx1⟩)

/-- The source has a linear modulus with coefficient `8/7` on the origin interval. -/
theorem abs_velocityThirdSource_sub_zero_le_linear {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |velocityThirdSource GlobalReplay.candidateSlopes x -
      velocityThirdSource GlobalReplay.candidateSlopes 0| ≤ (8 / 7) * x := by
  have h := abs_velocityThirdSource_sub_zero_le hx hx1
  have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
