/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdBoundary
public import DeGregorio.Certificates.Residual.Quadrature.LogSquareBounds

/-!
# The global square integral of curvature-jump logarithms

The rounded profile has small second-jet jumps at interior knots. Their
logarithms cannot be bounded uniformly, but their total square integral is
controlled by the square of the coefficient mass, independently of mesh size.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

/-- Reflection converts the absolute logarithm to a second translated kernel. -/
theorem evenKnotLog_eq_log_sub (x y : ℝ) :
    evenKnotLog x y = Real.log (x - y) + Real.log (x - -y) := by
  unfold evenKnotLog
  rw [show -x - y = -(x - -y) by cas, Real.log_neg_eq_log]

/-- Every reflected knot logarithm is square integrable on the support. -/
private theorem memLp_evenKnotLog (y : ℝ) :
    MemLp (fun x ↦ evenKnotLog x y) 2 (volume.restrict (Ioc (0 : ℝ) 10)) := by
  simp_rw [evenKnotLog_eq_log_sub]
  exact (memLp_log_sub (by norm_num) y).add (memLp_log_sub (by norm_num) (-y))

/-- A single square-integral bound applies to all origin and interior knot kernels. -/
private theorem integral_evenKnotLog_sq_le {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 10) :
    (∫ x in (0 : ℝ)..10, evenKnotLog x y ^ 2) ≤ 800 := by
  have h := integral_sum_mul_sq_le (μ := volume.restrict (Ioc (0 : ℝ) 10))
    (fun _ : Bool ↦ (1 : ℝ))
    (fun b : Bool ↦ fun x : ℝ ↦ Real.log (x - if b then y else -y))
    (L := 200)
    (fun b ↦ memLp_log_sub (by norm_num) _)
    (fun b ↦ by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10)]
      apply integral_log_sub_sq_le
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith [hy.1, hy.2])
  simpa only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul, abs_one,
    evenKnotLog_eq_log_sub, show (200 : ℝ) * (1 + 1) ^ 2 = 800 by norm_num,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10)] using h

/-- The finite knot family includes the natural origin row as its first coefficient. -/
def candidateSecondJumpCoefficients : Fin 8000 → ℝ :=
  Fin.cases candidateOriginCurvature candidateSecondJump

/-- The coefficient family has the already certified total mass. -/
private theorem candidateSecondJumpCoefficients_mass_le :
    (∑ i, |candidateSecondJumpCoefficients i|) ≤ (11 / 10 ^ 9 : ℝ) := by
  rw [Fin.sum_univ_succ]
  exact candidate_second_jump_mass_le

/-- The boundary error is one finite sum, including its origin coefficient. -/
private theorem candidateThirdBoundaryError_eq_sum (x : ℝ) :
    candidateThirdBoundaryError x =
      ∑ i : Fin 8000, candidateSecondJumpCoefficients i *
        evenKnotLog x (referenceMesh.panelLeft i) := by
  rw [Fin.sum_univ_succ]
  simp only [candidateSecondJumpCoefficients, Fin.cases_zero, Fin.cases_succ,
    show referenceMesh.panelLeft 0 = (0 : ℝ) by
      norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot]]
  rfl

/-- All small curvature-jump logarithms together belong to L² on the whole support. -/
theorem memLp_candidateThirdBoundaryError :
    MemLp candidateThirdBoundaryError 2 (volume.restrict (Ioc (0 : ℝ) 10)) := by
  simp_rw [show candidateThirdBoundaryError = fun x ↦
    ∑ i : Fin 8000, candidateSecondJumpCoefficients i *
      evenKnotLog x (referenceMesh.panelLeft i) from
        funext candidateThirdBoundaryError_eq_sum]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_evenKnotLog _).const_mul (candidateSecondJumpCoefficients i)

/-- The global jump-logarithm square integral is below `10⁻¹³`. -/
theorem integral_candidateThirdBoundaryError_sq_le :
    (∫ x in (0 : ℝ)..10, candidateThirdBoundaryError x ^ 2) ≤ 1 / 10 ^ 13 := by
  have h := integral_sum_mul_sq_le (μ := volume.restrict (Ioc (0 : ℝ) 10))
    candidateSecondJumpCoefficients (fun i x ↦ evenKnotLog x (referenceMesh.panelLeft i))
    (L := 800) (fun i ↦ memLp_evenKnotLog _)
    (fun i ↦ by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10)]
      apply integral_evenKnotLog_sq_le
      change (i.val : ℝ) / 800 ∈ Icc 0 10
      have hi : (i.val : ℝ) < 8000 := by exact_mod_cast i.isLt
      constructor
      · positivity
      · linarith)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10)]
  simp_rw [candidateThirdBoundaryError_eq_sum]
  have hm := candidateSecondJumpCoefficients_mass_le
  have hn : 0 ≤ ∑ i, |candidateSecondJumpCoefficients i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hs := sq_le_sq₀ hn (by norm_num : (0 : ℝ) ≤ 11 / 10 ^ 9) |>.mpr hm
  norm_num at hs
  linarith

end DeGregorio.Certificates.Residual.Convolution
