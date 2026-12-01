/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Fourier.HilbertTransform.RealPair.Sobolev.ClassicalDerivative
public import DeGregorio.Certificates.Residual.Canonical.Transfer
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Second-derivative error from the checked slope residual

The two derivative residual budgets need both the spline curvature error and
the second velocity derivative error. The former is bounded on every closed
panel by `4800 * GlobalReplay.slopeError`. The latter need not have a uniform pointwise
bound near the support endpoints. Plancherel instead bounds its square integral
on the whole real line by `320 * GlobalReplay.slopeError ^ 2`.

These are unconditional approximation bounds for the frozen candidate and the
canonical interpolant. They do not bound the absolute stationary residual.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles
open Approximation

namespace DeGregorio.Certificates.Residual

/-- The physical curvature error is controlled on all 8000 closed panels. -/
theorem abs_panel_second_error_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(profilePanel exactSlopes i).derivative.derivative.eval x -
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x| ≤
        4800 * GlobalReplay.slopeError := by
  let z := (x - referenceMesh.panelLeft i) / (1 / 800)
  have hz : z ∈ Icc 0 1 := by
    dsimp [z]
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) (by norm_num)
    · apply (div_le_one (by norm_num : (0 : ℝ) < 1 / 800)).mpr
      linarith [referenceMesh_panel_width i, hx.2]
  have heval : x = referenceMesh.panelLeft i + (1 / 800) * z := by
    dsimp [z]
    cas
  change |polynomialJet 2 (hermitePolynomial _ _ _ _ _ _) x -
    polynomialJet 2 (hermitePolynomial _ _ _ _ _ _) x| ≤ _
  rw [referenceMesh_panel_width i, heval]
  have h := hermitePolynomial_second_sub_le (referenceMesh.panelLeft i) (1 / 800)
    ((referenceInput exactSlopes).value i.castSucc) ((referenceInput exactSlopes).value i.succ)
    _ _ _ _ _ _
    (by norm_num : (0 : ℝ) < 1 / 800) hz
    (abs_slope_error_le i.castSucc) (abs_slope_error_le i.succ)
  convert h using 1 <;> cas

/-- Difference of the second velocity derivatives, with totalized values at exceptions. -/
def velocitySecondDerivativeError : ℝ → ℝ :=
  deriv (deriv (interpolatedVelocity exactSlopes)) -
    deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes))

/-- Differentiation of the compact profile error commutes with subtraction almost everywhere. -/
private theorem deriv_profileError_ae :
    deriv profileError =ᵐ[volume]
      deriv (interpolatedProfile exactSlopes) -
        deriv (interpolatedProfile GlobalReplay.candidateSlopes) := by
  have he := (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec
  have hc := (exists_lipschitzWith_interpolatedProfile GlobalReplay.candidateSlopes).choose_spec
  filter_upwards [he.ae_differentiableAt (μ := volume),
    hc.ae_differentiableAt (μ := volume)] with x he hc
  exact deriv_sub he hc

/-- The true second velocity error is the spectral Hilbert transform of the slope error. -/
private theorem isHilbertPair_velocitySecondDerivativeError :
    IsHilbertPair (deriv profileError) velocitySecondDerivativeError := by
  have he := isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec
    (hasCompactSupport_interpolatedProfile exactSlopes)
  have hc := isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile GlobalReplay.candidateSlopes).choose_spec
    (hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes)
  exact (he.sub hc).congr_ae deriv_profileError_ae.symm EventuallyEq.rfl

/-- The error derivative is square integrable, despite the endpoint corners. -/
theorem integrable_velocitySecondDerivativeError_sq :
    Integrable (fun x ↦ velocitySecondDerivativeError x ^ 2) volume :=
  isHilbertPair_velocitySecondDerivativeError.memLp_right.integrable_sq

/-- Compact support and the verified Lipschitz error give a global derivative square bound. -/
private theorem integral_deriv_profileError_sq_le :
    (∫ x, deriv profileError x ^ 2) ≤ 320 * GlobalReplay.slopeError ^ 2 := by
  have hs : tsupport profileError ⊆ Icc (-10 : ℝ) 10 := by
    apply closure_minimal ?_ isClosed_Icc
    intro x hx
    have hlt : |x| < 10 :=
      lt_of_not_ge fun h ↦ hx (profileError_eq_zero h)
    exact abs_le.mp hlt.le
  have hderiv := Calculus.memLp_deriv_of_lipschitzWith_compactSupport
    lipschitzWith_profileError hasCompactSupport_profileError 2
  have heq : (∫ x in Icc (-10 : ℝ) 10, deriv profileError x ^ 2) =
      ∫ x, deriv profileError x ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : deriv profileError x = 0 := by
      by_contra hn
      exact hx (hs (support_deriv_subset hn))
    simp only [hz, zero_pow (by decide : 2 ≠ 0)]
  rw [← heq]
  calc
    _ ≤ ∫ _x in Icc (-10 : ℝ) 10, (4 * GlobalReplay.slopeError) ^ 2 := by
      apply integral_mono_ae hderiv.integrable_sq.integrableOn
        (integrableOn_const (by simp [Real.volume_Icc]))
      filter_upwards with x
      have h : |deriv profileError x| ≤ 4 * GlobalReplay.slopeError :=
        norm_deriv_le_of_lipschitz lipschitzWith_profileError
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _)
          (mul_nonneg (by norm_num) GlobalReplay.slopeError_pos.le)).mpr h
    _ = 320 * GlobalReplay.slopeError ^ 2 := by
      rw [setIntegral_const]
      norm_num [Real.volume_real_Icc]
      cas

/-- Plancherel transfers the explicit slope bound to the entire real-line velocity error. -/
theorem integral_velocitySecondDerivativeError_sq_le :
    (∫ x, velocitySecondDerivativeError x ^ 2) ≤ 320 * GlobalReplay.slopeError ^ 2 := by
  rw [isHilbertPair_velocitySecondDerivativeError.integral_sq_eq]
  exact integral_deriv_profileError_sq_le

end DeGregorio.Certificates.Residual
