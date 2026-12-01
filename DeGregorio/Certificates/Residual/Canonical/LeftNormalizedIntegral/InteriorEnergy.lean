/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.PanelCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Derivative energies on the 799 interior origin cells

The cell extensions have two square-integrable derivatives. Their curvature
energy is bounded using the certified coefficient sum and the integrated
velocity jump error. Endpoint logarithms are handled almost everywhere rather
than by assuming a bounded or continuous second derivative.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The 799 paper panels strictly after the first cell and before one. -/
def interiorPanel (i : Fin 799) : Fin 8000 := i.succ.castAdd 7200

/-- The left endpoint of an interior cell in the uniform grid. -/
theorem interiorPanel_left (i : Fin 799) :
    referenceMesh.panelLeft (interiorPanel i) = (i.val + 1 : ℝ) / 800 := by
  simp [interiorPanel, referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot]

/-- The right endpoint of an interior cell in the uniform grid. -/
theorem interiorPanel_right (i : Fin 799) :
    referenceMesh.panelRight (interiorPanel i) = (i.val + 2 : ℝ) / 800 := by
  simp [interiorPanel, referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot, add_assoc]

/-- Every interior cell has the paper mesh width. -/
theorem interiorPanel_width (i : Fin 799) :
    referenceMesh.panelRight (interiorPanel i) - referenceMesh.panelLeft (interiorPanel i) =
      1 / 800 := by
  rw [interiorPanel_left, interiorPanel_right]
  cas

/-- The closed interior cells stay inside the interval with certified jump energy. -/
theorem interiorPanel_subset (i : Fin 799) :
    Icc (referenceMesh.panelLeft (interiorPanel i)) (referenceMesh.panelRight (interiorPanel i)) ⊆
      Icc (1 / 800 : ℝ) 1 := by
  intro x hx
  rw [interiorPanel_left, interiorPanel_right] at hx
  have hi : (i.val : ℝ) ≤ 798 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Restricting the jump term to any interior cell preserves L² membership. -/
private theorem memLp_candidateDividedThirdJump_panel (i : Fin 799) :
    MemLp candidateDividedThirdJump 2
      (volume.restrict
        (Ioc (referenceMesh.panelLeft (interiorPanel i))
          (referenceMesh.panelRight (interiorPanel i)))) := by
  apply memLp_candidateDividedThirdJump_interior.mono_measure
  apply Measure.restrict_mono _ le_rfl
  rw [interiorPanel_left, interiorPanel_right]
  apply Ioc_subset_Ioc
  · have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    linarith
  · have hi : (i.val : ℝ) ≤ 798 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith

/-- The normalized panel residual itself belongs to L² on its cell. -/
theorem memLp_dividedCandidatePanelResidual (i : Fin 799) :
    MemLp (dividedCandidatePanelResidual (interiorPanel i)) 2
      (volume.restrict
        (Ioc (referenceMesh.panelLeft (interiorPanel i))
          (referenceMesh.panelRight (interiorPanel i)))) := by
  have hc : ContinuousOn (dividedCandidatePanelResidual (interiorPanel i))
      (Icc (referenceMesh.panelLeft (interiorPanel i)) (referenceMesh.panelRight
        (interiorPanel i))) := by
    intro x hx
    have h := interiorPanel_subset i hx
    exact (hasDerivAt_dividedCandidatePanelResidual (interiorPanel i)
      ⟨by linarith [h.1], by linarith [h.2]⟩
      (by linarith [h.1])).continuousAt.continuousWithinAt
  exact hc.memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self

/-- The first derivative is bounded by one throughout each closed interior cell. -/
private theorem abs_deriv_dividedCandidatePanelResidual_le (i : Fin 799) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft (interiorPanel i))
      (referenceMesh.panelRight (interiorPanel i))) :
    |deriv (dividedCandidatePanelResidual (interiorPanel i)) x| ≤ 1 := by
  have h := interiorPanel_subset i hx
  have hx0 : 0 < x := by linarith [h.1]
  rw [(hasDerivAt_dividedCandidatePanelResidual (interiorPanel i)
    ⟨by linarith [h.1], by linarith [h.2]⟩ hx0.ne').deriv]
  have hp := abs_dividedCandidatePanel_le (interiorPanel i) hx hx0
  have hp₂ := abs_deriv_two_dividedCandidatePanel_le i.succ hx hx0
  have hv₂ := abs_deriv_two_dividedCandidateVelocity_interior_le h
  have ht := abs_candidate_divided_transport_origin_le hx0 (h.2.trans (by norm_num : (1 : ℝ) ≤ 5))
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hv₂ hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h₂ := mul_le_mul ht hp₂ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [interiorPanel] at *
  linarith

/-- The first derivative belongs to L² without any cross-panel derivative hypothesis. -/
theorem memLp_deriv_dividedCandidatePanelResidual (i : Fin 799) :
    MemLp (deriv (dividedCandidatePanelResidual (interiorPanel i))) 2
      (volume.restrict
        (Ioc (referenceMesh.panelLeft (interiorPanel i))
          (referenceMesh.panelRight (interiorPanel i)))) := by
  apply (memLp_const (1 : ℝ)).mono (measurable_deriv _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa only [Real.norm_eq_abs, abs_one] using
    abs_deriv_dividedCandidatePanelResidual_le i (Ioc_subset_Icc_self hx)

/-- The curvature belongs to L², including its logarithmic endpoint singularities. -/
theorem memLp_deriv_two_dividedCandidatePanelResidual (i : Fin 799) :
    MemLp (deriv (deriv (dividedCandidatePanelResidual (interiorPanel i)))) 2
      (volume.restrict
        (Ioc (referenceMesh.panelLeft (interiorPanel i))
          (referenceMesh.panelRight (interiorPanel i)))) := by
  apply (memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).2
  have hmajor := (integrable_const
    ((3 / 2 : ℝ) * (1 + 3 * (originThirdPanelBound i.succ : ℝ)) ^ 2)).add
      ((memLp_candidateDividedThirdJump_panel i).integrable_sq.const_mul 4)
  apply hmajor.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs, abs_sq, interiorPanel, Pi.add_apply] using
    deriv_two_dividedCandidatePanelResidual_sq_le i.succ (Nat.succ_pos _) hx

/-- Integration of the complete curvature envelope on one interior cell. -/
private theorem integral_deriv_two_dividedCandidatePanelResidual_sq_le (i : Fin 799) :
    (∫ x in referenceMesh.panelLeft (interiorPanel i)..referenceMesh.panelRight (interiorPanel i),
      deriv (deriv (dividedCandidatePanelResidual (interiorPanel i))) x ^ 2) ≤
        (3 / 2) * (1 / 800) * (1 + 3 * (originThirdPanelBound i.succ : ℝ)) ^ 2 +
          4 * ∫ x in referenceMesh.panelLeft (interiorPanel
            i)..referenceMesh.panelRight (interiorPanel i),
            candidateDividedThirdJump x ^ 2 := by
  have hab : referenceMesh.panelLeft (interiorPanel i) ≤ referenceMesh.panelRight
    (interiorPanel i) :=
    by linarith [interiorPanel_width i]
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (memLp_candidateDividedThirdJump_panel i).integrable_sq
  have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (memLp_deriv_two_dividedCandidatePanelResidual i).integrable_sq
  have hc : IntervalIntegrable
      (fun _ : ℝ ↦ (3 / 2 : ℝ) * (1 + 3 * (originThirdPanelBound i.succ : ℝ)) ^ 2)
      volume (referenceMesh.panelLeft (interiorPanel i)) (referenceMesh.panelRight
        (interiorPanel i)) :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab he (hc.add (hj.const_mul 4))
    (fun x hx ↦ deriv_two_dividedCandidatePanelResidual_sq_le i.succ (Nat.succ_pos _) hx)
  rw [intervalIntegral.integral_add hc (hj.const_mul 4),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    smul_eq_mul, interiorPanel_width] at h
  convert h using 1
  ring

/-- Summing cell integrals recovers exactly the remaining interior interval. -/
theorem sum_integral_interiorPanel {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (1 / 800) 1) :
    (∑ i : Fin 799,
      ∫ x in referenceMesh.panelLeft (interiorPanel i)..referenceMesh.panelRight
        (interiorPanel i), f x) =
        ∫ x in (1 / 800 : ℝ)..1, f x := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 799)
    (a := fun k ↦ ((k : ℝ) + 1) / 800) (f := f) (μ := volume) (fun k hk ↦ by
      have hk' : (k : ℝ) ≤ 798 := by exact_mod_cast Nat.le_of_lt_succ hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      apply hf.mono_set
      rw [uIcc_of_le (by push_cast; linarith : ((k : ℝ) + 1) / 800 ≤
        ((k + 1 : ℕ) + 1 : ℝ) / 800), uIcc_of_le (by norm_num : (1 / 800 : ℝ) ≤ 1)]
      apply Icc_subset_Icc <;> push_cast <;> linarith)
  rw [Finset.sum_range] at hsum
  simp only [interiorPanel_left, interiorPanel_right]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] at hsum
  norm_num at hsum
  exact hsum

/-- The sum of the 799 panel curvature energies is at most ten. -/
theorem sum_integral_deriv_two_dividedCandidatePanelResidual_sq_le :
    (∑ i : Fin 799,
      ∫ x in referenceMesh.panelLeft (interiorPanel i)..referenceMesh.panelRight (interiorPanel i),
        deriv (deriv (dividedCandidatePanelResidual (interiorPanel i))) x ^ 2) ≤ 10 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ integral_deriv_two_dividedCandidatePanelResidual_sq_le i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (1 / 800 : ℝ) ≤ 1)).2 memLp_candidateDividedThirdJump_interior.integrable_sq
  rw [sum_integral_interiorPanel hj] at h
  have hc := originRegularCurvatureEnergy_real_le
  rw [Fin.sum_univ_succ] at hc
  have hn := sq_nonneg (1 + 3 * (originThirdPanelBound (0 : Fin 800) : ℝ))
  have hb := integral_candidateDividedThirdJump_sq_interior_le
  nlinarith

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
