/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondVariation.PanelEnergy
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.SquareMass
public import DeGregorio.Certificates.Residual.Quadrature.MidpointSupportEnergy
import CAS.Calculus.Antiderivative
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# Summing the second-derivative remainder

The third-jet contribution uses its checked square mass. The knot-jump term
uses its whole-support integral. The two support terms use common grid energy
bounds whose final cell includes the logarithmic endpoint.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

/-- Restrict a whole-support integral to any closed panel. -/
private theorem intervalIntegrable_referencePanel_of_support {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 10) (i : Fin 8000) :
    IntervalIntegrable f volume (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  apply hf.mono_set
  rw [uIcc_of_le (referenceMesh.panelLeft_lt_panelRight i).le,
    uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
  exact fun _ hx ↦ mem_support_of_mem_referencePanel i hx

/-- Telescoping only requires integrability on the support. -/
theorem sum_integral_reference_panels_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 10) :
    (∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i, f x) =
      ∫ x in (0 : ℝ)..10, f x := by
  have hp (k : ℕ) (hk : k < 8000) :
      IntervalIntegrable f volume ((k : ℝ) / 800) (((k + 1 : ℕ) : ℝ) / 800) := by
    simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ] using
      intervalIntegrable_referencePanel_of_support hf ⟨k, hk⟩
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / 800) (n := 8000) hp
  rw [Finset.sum_range] at h
  simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_zero, zero_div,
    Nat.cast_ofNat, show (8000 : ℝ) / 800 = 10 by norm_num] using h

/-- The midpoint used by the checked tables is the arithmetic midpoint of the panel. -/
theorem referenceMidpointQ_eq_panel_midpoint (i : Fin 8000) :
    (referenceMidpointQ i : ℝ) = (referenceMesh.panelLeft i + referenceMesh.panelRight i) / 2 := by
  norm_num [referenceMidpointQ, referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
    StrictKnotMesh.knot]
  cas

/-- The polynomial part has its exact integrated second moment. -/
private theorem integral_secondDerivativeRemainderMajorant_eq (i : Fin 8000) :
    (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      secondDerivativeRemainderMajorant i x) =
    (101 / 100) *
      (1 / 2560000 + (9 / 256000000) * (candidateCenteredCoefficients 3 i 0 : ℝ) ^ 2 +
        (3 / 8) * (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          (Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))) ^ 2) +
        (3 / 2) * (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
          ((x - (referenceMidpointQ i : ℝ)) / (10 - (referenceMidpointQ i : ℝ))) ^ 2)) +
      404 * (∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
        candidateThirdBoundaryError x ^ 2) := by
  let a := referenceMesh.panelLeft i
  let b := referenceMesh.panelRight i
  let m : ℝ := referenceMidpointQ i
  let t : ℝ := candidateCenteredCoefficients 3 i 0
  have hab : a ≤ b := (referenceMesh.panelLeft_lt_panelRight i).le
  have hpI : IntervalIntegrable (fun x ↦ (1 / 3200 : ℝ) +
      216 * t ^ 2 * (x - m) ^ 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hlI : IntervalIntegrable (fun x ↦
      (Real.log (10 - x) - Real.log (10 - m)) ^ 2) volume a b := by
    have he (x : ℝ) : Real.log (10 - x) = Real.log (x - 10) := by
      rw [← neg_sub, Real.log_neg_eq_log]
    simp_rw [he]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((memLp_log_sub hab 10).sub (memLp_const _)).integrable_sq
  have hzI : IntervalIntegrable (fun x ↦ ((x - m) / (10 - m)) ^ 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hjI := intervalIntegrable_referencePanel_of_support
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 10)).mpr
      memLp_candidateThirdBoundaryError.integrable_sq) i
  have hp : (∫ x in a..b, (1 / 3200 : ℝ) + 216 * t ^ 2 * (x - m) ^ 2) =
      1 / 2560000 + (9 / 256000000) * t ^ 2 := by
    have hm : m = (a + b) / 2 := referenceMidpointQ_eq_panel_midpoint i
    have hc : (∫ x in a..b, (1 / 3200 : ℝ) + 216 * t ^ 2 * (x - m) ^ 2) =
        (b - a) / 3200 + 18 * (b - a) ^ 3 * t ^ 2 := by
      rw [hm]
      cas
    rw [hc, show b - a = (1 / 800 : ℝ) from referenceMesh_panel_width i]
    cas
  unfold secondDerivativeRemainderMajorant
  change (∫ x in a..b, _) = _
  rw [intervalIntegral.integral_add
    (((hpI.add (hlI.const_mul _)).add (hzI.const_mul _)).const_mul _) (hjI.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hpI.add (hlI.const_mul _)) (hzI.const_mul _),
    intervalIntegral.integral_add hpI (hlI.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hp]

/-- The two support energies close the summed remainder, with the jump error included. -/
private theorem sum_integral_second_deriv_sub_midpoint_sq_le_of_support_energy
    (hlog : (∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      (Real.log (10 - x) - Real.log (10 - (referenceMidpointQ i : ℝ))) ^ 2) ≤ 1 / 320)
    (hratio : (∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      ((x - (referenceMidpointQ i : ℝ)) / (10 - (referenceMidpointQ i : ℝ))) ^ 2) ≤ 1 / 1600) :
    (∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      (deriv (deriv (candidatePanelResidual i)) x -
        regularResidualSecond i (referenceMidpointQ i)) ^ 2) ≤ 7 / 1000 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ integral_second_deriv_sub_midpoint_sq_le_majorant i)
  simp_rw [integral_secondDerivativeRemainderMajorant_eq] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hjI := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : ℝ) ≤ 10)).mpr memLp_candidateThirdBoundaryError.integrable_sq
  rw [sum_integral_reference_panels_of_intervalIntegrable hjI] at h
  have ht := ThirdSource.third_jet_square_mass_le
  have hj := integral_candidateThirdBoundaryError_sq_le
  linarith

/-- The whole-grid second derivative remainder is below `0.007`. -/
theorem sum_integral_second_deriv_sub_midpoint_sq_le :
    (∑ i : Fin 8000, ∫ x in referenceMesh.panelLeft i..referenceMesh.panelRight i,
      (deriv (deriv (candidatePanelResidual i)) x -
        regularResidualSecond i (referenceMidpointQ i)) ^ 2) ≤ 7 / 1000 := by
  apply sum_integral_second_deriv_sub_midpoint_sq_le_of_support_energy
  · simpa only [sq_abs] using sum_integral_support_log_midpoint_sq_le
  · simpa only [div_pow] using sum_integral_support_midpoint_ratio_sq_le

end DeGregorio.Certificates.Residual.Convolution
