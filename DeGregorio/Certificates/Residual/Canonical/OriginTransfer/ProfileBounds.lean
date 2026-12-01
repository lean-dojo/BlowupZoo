/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.CoarseBounds
public import DeGregorio.Certificates.Residual.Canonical.DerivativeTransfer

/-!
# Profile factors after cancellation at the origin

The first derivative bounds control the divided profiles. For the second
remainder, use the curvature bound on the first panel and the first derivative
bound beyond that panel. This retains the quadratic zero without requiring
the rational candidate to satisfy the exact spline's second derivative equations.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles
open Approximation

namespace DeGregorio.Certificates.Residual.OriginTransfer

local notation "Hc" =>
  HermiteData.assembledEvaluator (referenceInput GlobalReplay.candidateSlopes) referenceMesh

/-- Every assembled profile has its prescribed zero value at the origin. -/
private theorem assembled_zero (slopes : Fin 8001 → ℝ) :
    (referenceInput slopes).assembledEvaluator referenceMesh 0 = 0 := by
  have h := (referenceInput slopes).assembledEvaluator_knot referenceMesh (by decide) 0
  rw [referenceMesh_endpoints.1] at h
  exact h.trans (referenceInput_endpoints slopes).1

/-- Subtracting the common knot data leaves a zero origin value. -/
private theorem assembledError_zero : assembledError 0 = 0 := by
  simp only [assembledError, Pi.sub_apply, assembled_zero, sub_self]

/-- The candidate divided by the coordinate remains uniformly bounded. -/
theorem abs_candidate_div_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    |Hc x / x| ≤ 2 := by
  have h := (convex_Icc (0 : ℝ) 10).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator
      referenceMesh |>.differentiable_one y)
    (fun y hy ↦ show ‖deriv Hc y‖ ≤ (2 : ℝ) by
      simpa only [Real.norm_eq_abs] using
        (Convolution.abs_candidate_assembled_deriv_le hy).trans
          (by norm_num : (501 / 500 : ℝ) ≤ 2))
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num) (Ioo_subset_Icc_self hx)
  rw [assembled_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    sub_zero, abs_of_pos hx.1] at h
  rw [abs_div, abs_of_pos hx.1]
  exact (div_le_iff₀ hx.1).mpr h

/-- The profile error divided by the coordinate retains the small slope factor. -/
theorem abs_assembledError_div_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    |assembledError x / x| ≤ 2 * GlobalReplay.slopeError := by
  have h := lipschitzOnWith_assembledError.norm_sub_le
    (Ioo_subset_Icc_self hx) (show (0 : ℝ) ∈ Icc (0 : ℝ) 10 by norm_num)
  rw [assembledError_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    sub_zero, abs_of_pos hx.1] at h
  rw [abs_div, abs_of_pos hx.1]
  exact (div_le_iff₀ hx.1).mpr h

/-- The coarse source coefficients already bound the candidate curvature by three. -/
theorem abs_candidate_second_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x| ≤ 3 := by
  have h2 : |(candidateCenteredCoefficients 0 i 2 : ℝ)| ≤ 1 := by
    exact_mod_cast Stability.Nonlocal.Canonical.Convolution.sourceCoefficient_le 2 i
  have h3 : |(candidateCenteredCoefficients 0 i 3 : ℝ)| ≤ 28 := by
    exact_mod_cast Stability.Nonlocal.Canonical.Convolution.sourceCoefficient_le 3 i
  have ht := Stability.Nonlocal.Canonical.Convolution.abs_sub_referenceMidpoint_le i hx
  have he := candidateCenteredCoefficients_sound 2 i (x - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sub_add_cancel,
    Fin.sum_univ_four, Stability.Nonlocal.Canonical.Convolution.candidateCenteredCoefficients_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero, pow_zero, pow_one,
    mul_one, zero_mul, add_zero] at he
  rw [he]
  generalize (candidateCenteredCoefficients 0 i 2 : ℝ) = b at *
  generalize (candidateCenteredCoefficients 0 i 3 : ℝ) = c at *
  generalize x - (referenceMidpointQ i : ℝ) = t at *
  cega

/-- A polynomial's linear-jet remainder has two powers of the origin coordinate. -/
private theorem abs_polynomial_origin_remainder_le (P : Polynomial ℝ) {x M : ℝ}
    (hx : 0 < x) (hzero : P.eval 0 = 0)
    (hsecond : ∀ y ∈ Icc 0 x, |P.derivative.derivative.eval y| ≤ M) :
    |(P.eval x - x * P.derivative.eval x) / x ^ 2| ≤ M := by
  let g : ℝ → ℝ := fun y ↦ P.eval y - y * P.derivative.eval y
  have hd (y : ℝ) : HasDerivAt g (-y * P.derivative.derivative.eval y) y := by
    convert (P.hasDerivAt y).sub ((hasDerivAt_id y).mul (P.derivative.hasDerivAt y))
      using 1 <;> cas
  have h := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hd y).hasDerivWithinAt)
    (C := x * M) (fun y hy ↦ by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hy.1, Real.norm_eq_abs]
      exact mul_le_mul hy.2 (hsecond y hy) (abs_nonneg _) hx.le)
    ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩
  have hb : |P.eval x - x * P.derivative.eval x| ≤ M * x ^ 2 := by
    simpa only [g, hzero, zero_mul, sub_zero, Real.norm_eq_abs,
      abs_of_pos hx, mul_assoc, ← pow_two, mul_comm x M] using h
  rw [abs_div, abs_of_nonneg (sq_nonneg x)]
  exact (div_le_iff₀ (sq_pos_of_pos hx)).mpr hb

/-- The candidate remainder has a coarse bound on the entire positive half. -/
theorem abs_candidate_origin_remainder_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    |(Hc x - x * deriv Hc x) / x ^ 2| ≤ 3200 := by
  by_cases hsmall : x ≤ 1 / 800
  · have hp : x ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
      simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
        StrictKnotMesh.knot] using (show x ∈ Icc (0 : ℝ) (1 / 800) from ⟨hx.1.le, hsmall⟩)
    rw [HermiteData.assembledEvaluator_eq_piece _ _ 0 hp,
      HermiteData.deriv_assembledEvaluator_eq_jet _ _ 0 hp]
    have hzero : (profilePanel GlobalReplay.candidateSlopes 0).eval 0 = 0 := by
      have hz : (0 : ℝ) ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
        norm_num [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
          StrictKnotMesh.knot]
      simpa only [HermiteData.assembledEvaluator_eq_piece _ _ 0 hz, profilePanel] using
        assembled_zero GlobalReplay.candidateSlopes
    have hsecond (y : ℝ) (hy : y ∈ Icc 0 x) :
        |(profilePanel GlobalReplay.candidateSlopes 0).derivative.derivative.eval y| ≤ 3 :=
      abs_candidate_second_le 0 (by
        simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
          StrictKnotMesh.knot] using
            (show y ∈ Icc (0 : ℝ) (1 / 800) from ⟨hy.1, hy.2.trans hsmall⟩))
    exact (abs_polynomial_origin_remainder_le _ hx.1 hzero hsecond).trans (by norm_num)
  · have hd := (Convolution.abs_candidate_assembled_deriv_le
      (Ioo_subset_Icc_self hx)).trans (by norm_num : (501 / 500 : ℝ) ≤ 2)
    have hdiv := abs_candidate_div_le hx
    have heq : (Hc x - x * deriv Hc x) / x ^ 2 =
        (Hc x / x - deriv Hc x) / x := by cas using hx.1.ne'
    rw [heq, abs_div, abs_of_pos hx.1]
    apply (div_le_iff₀ hx.1).mpr
    have h := (abs_sub _ _).trans (add_le_add hdiv hd)
    linarith

/-- The error remainder stays small at zero, using its first-panel curvature error. -/
theorem abs_error_origin_remainder_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    |(assembledError x - x * deriv assembledError x) / x ^ 2| ≤
      4800 * GlobalReplay.slopeError := by
  by_cases hsmall : x ≤ 1 / 800
  · have hp : x ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0) := by
      simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
        StrictKnotMesh.knot] using (show x ∈ Icc (0 : ℝ) (1 / 800) from ⟨hx.1.le, hsmall⟩)
    let P := profilePanel exactSlopes 0 - profilePanel GlobalReplay.candidateSlopes 0
    have heval {y : ℝ}
        (hy : y ∈ Icc (referenceMesh.panelLeft 0) (referenceMesh.panelRight 0)) :
        P.eval y = assembledError y := by
      simp only [P, Polynomial.eval_sub, assembledError, Pi.sub_apply,
        HermiteData.assembledEvaluator_eq_piece _ _ 0 hy, profilePanel]
    have hderiv : P.derivative.eval x = deriv assembledError x := by
      rw [assembledError, deriv_sub
        ((referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
          |>.differentiable_one x)
        ((referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh
          |>.differentiable_one x)]
      simp only [P, Polynomial.derivative_sub, Polynomial.eval_sub,
        HermiteData.deriv_assembledEvaluator_eq_jet _ _ 0 hp, profilePanel,
        polynomialJet_succ, polynomialJet_zero]
    rw [← heval hp, ← hderiv]
    apply abs_polynomial_origin_remainder_le P hx.1
    · rw [heval (by norm_num [referenceMesh, StrictKnotMesh.panelLeft,
        StrictKnotMesh.panelRight, StrictKnotMesh.knot])]
      exact assembledError_zero
    · intro y hy
      simpa only [P, Polynomial.derivative_sub, Polynomial.eval_sub] using
        abs_panel_second_error_le 0 (x := y) (by
          simpa [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
            StrictKnotMesh.knot] using
              (show y ∈ Icc (0 : ℝ) (1 / 800) from ⟨hy.1, hy.2.trans hsmall⟩))
  · have hd := abs_deriv_assembledError_le (Ioo_subset_Icc_self hx)
    have hdiv := abs_assembledError_div_le hx
    have heq : (assembledError x - x * deriv assembledError x) / x ^ 2 =
        (assembledError x / x - deriv assembledError x) / x := by cas using hx.1.ne'
    rw [heq, abs_div, abs_of_pos hx.1]
    apply (div_le_iff₀ hx.1).mpr
    have h := (abs_sub _ _).trans (add_le_add hdiv hd)
    nlinarith [GlobalReplay.slopeError_pos]

end DeGregorio.Certificates.Residual.OriginTransfer
