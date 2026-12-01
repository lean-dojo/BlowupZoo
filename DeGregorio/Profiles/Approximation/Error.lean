/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.Splines.HermiteJetBounds
public import PDE.Analysis.Approximation.Splines.HermiteJetEvaluation
public import DeGregorio.Certificates.SlopeResidual.Global
public import DeGregorio.Profiles.Reconstruction.Signs
public import PDE.Analysis.Fourier.HilbertTransform.CompactBounds
public import PDE.Analysis.Fourier.HilbertTransform.LogPotential.Lipschitz
import Mathlib.Analysis.Real.Pi.Bounds
public import CAS.Certificate.Quadrature

/-!
# From slope error to profile and velocity error

The checked row residual bounds the slope error between the candidate and exact Hermite
profiles. Mean value estimates give a global Lipschitz bound and a uniform value bound for
their compact odd extensions. The same error controls the Hilbert transforms, velocities,
normalization and transport coefficients.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines PDE.Analysis.Calculus
open scoped NNReal

namespace DeGregorio.Profiles.Approximation

open GlobalReplay

/-- Difference of the two compact odd profiles. -/
def profileError : ℝ → ℝ :=
  interpolatedProfile exactSlopes - interpolatedProfile GlobalReplay.candidateSlopes

/-- Difference of the assembled positive-half functions, before compact extension. -/
def assembledError : ℝ → ℝ :=
  (referenceInput exactSlopes).assembledEvaluator referenceMesh -
    (referenceInput GlobalReplay.candidateSlopes).assembledEvaluator referenceMesh

/-- The global row-residual certificate controls every exact slope. -/
theorem abs_slope_error_le (i : Fin 8001) :
    |exactSlopes i - GlobalReplay.candidateSlopes i| ≤ slopeError := by
  have h := GlobalReplay.exact_slopes_mem i
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Both assembled Hermite functions have matching first derivatives at their knots. -/
theorem contDiff_assembledError : ContDiff ℝ 1 assembledError :=
  ((referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh).sub
    ((referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh)

/-- The slope uncertainty controls the first derivative on all closed panels. -/
theorem abs_deriv_assembledError_le {x : ℝ} (hx : x ∈ Icc 0 10) :
    |deriv assembledError x| ≤ 2 * slopeError := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (by simpa only [referenceMesh_endpoints.1, referenceMesh_endpoints.2] using hx)
  let z := (x - referenceMesh.panelLeft i) / (1 / 800)
  have hz : z ∈ Icc 0 1 := by
    dsimp [z]
    constructor
    · exact div_nonneg (sub_nonneg.mpr hi.1) (by norm_num)
    · apply (div_le_one (by norm_num : (0 : ℝ) < 1 / 800)).mpr
      linarith [referenceMesh_panel_width i, hi.2]
  have heval : x = referenceMesh.panelLeft i + (1 / 800) * z := by
    dsimp [z]
    cas
  have hd := (referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
  have hc := (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh
  rw [assembledError, deriv_sub (hd.differentiable_one x) (hc.differentiable_one x),
    HermiteData.deriv_assembledEvaluator_eq_jet _ _ i hi,
    HermiteData.deriv_assembledEvaluator_eq_jet _ _ i hi]
  change |polynomialJet 1 (hermitePolynomial _ _ _ _ _ _) x -
    polynomialJet 1 (hermitePolynomial _ _ _ _ _ _) x| ≤ _
  rw [referenceMesh_panel_width i, heval]
  exact hermitePolynomial_first_sub_le _ _ _ _ _ _ _ _ _ _
    (by norm_num) hz slopeError_pos.le
    (abs_slope_error_le i.castSucc) (abs_slope_error_le i.succ)

/-- The derivative bound gives a uniform Lipschitz constant on the positive half. -/
theorem lipschitzOnWith_assembledError :
    LipschitzOnWith ⟨2 * slopeError, by positivity [slopeError_pos]⟩
      assembledError (Icc 0 10) := by
  apply (convex_Icc (0 : ℝ) 10).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ ↦ contDiff_assembledError.differentiable_one x)
  intro x hx
  exact_mod_cast abs_deriv_assembledError_le hx

/-- The profiles share all knot values, so only their interpolation between knots differs. -/
theorem assembledError_knot (i : Fin 8001) :
    assembledError (referenceMesh.knot i) = 0 := by
  simp only [assembledError, Pi.sub_apply,
    HermiteData.assembledEvaluator_knot _ _ (by norm_num : 0 < 8000), referenceInput,
    sub_self]

/-- Compact odd extension commutes with taking the difference of these profiles. -/
private theorem profileError_eq_extension :
    profileError = compactOddExtension assembledError 10 := by
  funext x
  simp only [profileError, Pi.sub_apply, interpolatedProfile,
    HermiteData.compactOddProfile, referenceMesh_endpoints.2, compactOddExtension,
    assembledError]
  ring

/-- Clamping and odd reflection preserve a concrete Lipschitz bound on the full line. -/
theorem lipschitzWith_profileError :
    LipschitzWith ⟨4 * slopeError, by positivity [slopeError_pos]⟩ profileError := by
  rw [profileError_eq_extension]
  have heq :
      (⟨2 * slopeError, by positivity [slopeError_pos]⟩ : ℝ≥0) +
        ⟨2 * slopeError, by positivity [slopeError_pos]⟩ =
        ⟨4 * slopeError, by positivity [slopeError_pos]⟩ := by
    apply Subtype.ext
    change 2 * slopeError + 2 * slopeError = 4 * slopeError
    cas
  rw [← heq]
  exact lipschitzWith_compactOddExtension (by norm_num : (0 : ℝ) ≤ 10)
    lipschitzOnWith_assembledError

/-- Knot cancellation gains a factor of the panel width in the value error. -/
private theorem abs_assembledError_le {x : ℝ} (hx : x ∈ Icc 0 10) :
    |assembledError x| ≤ slopeError / 400 := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (by simpa only [referenceMesh_endpoints.1, referenceMesh_endpoints.2] using hx)
  have hleft : referenceMesh.panelLeft i ∈ Icc (0 : ℝ) 10 := by
    constructor
    · change (0 : ℝ) ≤ (i.val : ℝ) / 800
      positivity
    · have hi' : (i.val : ℝ) ≤ 8000 := by exact_mod_cast i.isLt.le
      change (i.val : ℝ) / 800 ≤ 10
      linarith
  have h := lipschitzOnWith_assembledError.norm_sub_le hx hleft
  rw [show referenceMesh.panelLeft i = referenceMesh.knot i.castSucc from rfl,
    assembledError_knot] at h
  simp only [sub_zero, Real.norm_eq_abs] at h
  change |assembledError x| ≤ 2 * slopeError * |x - referenceMesh.knot i.castSucc| at h
  have hdist : |x - referenceMesh.knot i.castSucc| ≤ 1 / 800 := by
    change |x - referenceMesh.panelLeft i| ≤ 1 / 800
    rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
    linarith [referenceMesh_panel_width i, hi.2]
  have hmul := mul_le_mul_of_nonneg_left hdist
    (show 0 ≤ 2 * slopeError by positivity [slopeError_pos])
  exact h.trans (by nlinarith)

/-- Both compact odd profiles vanish at the origin. -/
theorem profileError_zero : profileError 0 = 0 := by
  rw [profileError_eq_extension]
  exact compactOddExtension_zero _ _

/-- The difference retains the odd symmetry of both profiles. -/
private theorem odd_profileError : Function.Odd profileError := by
  intro x
  simp only [profileError, Pi.sub_apply, odd_interpolatedProfile _ x]
  ring

/-- The error vanishes outside the common support, including its endpoints. -/
theorem profileError_eq_zero {x : ℝ} (hx : 10 ≤ |x|) :
    profileError x = 0 := by
  simp only [profileError, Pi.sub_apply, interpolatedProfile_eq_zero _ hx, sub_self]

/-- Compact support permits the regularized principal-value representation. -/
theorem hasCompactSupport_profileError : HasCompactSupport profileError :=
  (hasCompactSupport_interpolatedProfile exactSlopes).sub
    (hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes)

/-- The value estimate holds on the whole line, including knots and both endpoints. -/
theorem abs_profileError_le (x : ℝ) : |profileError x| ≤ slopeError / 400 := by
  by_cases hx : 10 ≤ |x|
  · rw [profileError_eq_zero hx, abs_zero]
    positivity [slopeError_pos]
  have hx' : |x| ≤ 10 := (lt_of_not_ge hx).le
  have hp {y : ℝ} (hy : y ∈ Icc 0 10) :
      |profileError y| ≤ slopeError / 400 := by
    rw [profileError_eq_extension, compactOddExtension_eq_of_mem_Icc
      (by simpa only [referenceMesh_endpoints.1] using assembledError_knot 0) hy]
    exact abs_assembledError_le hy
  rcases le_or_gt 0 x with hpos | hneg
  · exact hp ⟨hpos, (le_abs_self x).trans hx'⟩
  · have h := hp (y := -x) ⟨by linarith, (neg_le_abs x).trans hx'⟩
    simpa only [odd_profileError x, abs_neg] using h

/-- On a panel of width `1/800`, the third derivative of the Hermite cubic with end values `a`,
`b` and end slopes `da`, `db` is the constant `3840000 (1600 (a - b) + da + db)`. -/
theorem hermitePolynomial_third_jet (a b da db left x : ℝ) :
    (hermitePolynomial left (1 / 800) a b da db).derivative.derivative.derivative.eval x =
      3840000 * (1600 * (a - b) + da + db) := by
  simp only [hermitePolynomial, map_mul, one_div, neg_mul, map_sub,
    Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_one, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  cas

end DeGregorio.Profiles.Approximation
end
end

/-!
## Hilbert and velocity error for the canonical Hermite profile

Local subtraction bounds the singular integral. The proved finite slope error
then gives an unconditional bound for the principal values, normalized
velocities, and the coefficient `-u(10)/10`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter PDE.Analysis
open scoped NNReal

namespace DeGregorio.Profiles.Approximation

open GlobalReplay

/-- The Hilbert transform is linear on these compact Lipschitz profiles. -/
theorem hilbertPV_profileError (x : ℝ) :
    hilbertPV profileError x =
      hilbertPV (interpolatedProfile exactSlopes) x -
        hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) x := by
  have he := integrable_hilbertRegularizedKernel_one_of_lipschitzWith
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec
    (hasCompactSupport_interpolatedProfile exactSlopes) x
  have hc := integrable_hilbertRegularizedKernel_one_of_lipschitzWith
    (exists_lipschitzWith_interpolatedProfile GlobalReplay.candidateSlopes).choose_spec
    (hasCompactSupport_interpolatedProfile GlobalReplay.candidateSlopes) x
  have hd := integrable_hilbertRegularizedKernel_one_of_lipschitzWith
    lipschitzWith_profileError hasCompactSupport_profileError x
  rw [(hasHilbertPV_of_regularized he).hilbertPV_eq,
    (hasHilbertPV_of_regularized hc).hilbertPV_eq,
    (hasHilbertPV_of_regularized hd).hilbertPV_eq]
  have heq : hilbertRegularizedKernel profileError x 1 =
      hilbertRegularizedKernel (interpolatedProfile exactSlopes) x 1 -
        hilbertRegularizedKernel (interpolatedProfile GlobalReplay.candidateSlopes) x 1 := by
    funext t
    simp only [hilbertRegularizedKernel, profileError, Pi.sub_apply, indicator]
    split_ifs <;> ring
  simp only [heq, Pi.sub_apply]
  rw [integral_sub he hc]
  ring

/-- The full exact-slope uncertainty changes the Hilbert values by at most `15/2^55`. -/
theorem abs_hilbert_error_le {x : ℝ} (hx : |x| ≤ 10) :
    |hilbertPV (interpolatedProfile exactSlopes) x -
      hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) x| ≤ 3 * slopeError := by
  rw [← hilbertPV_profileError]
  have h := abs_hilbertPV_le_of_lipschitzWith_of_support lipschitzWith_profileError
    hasCompactSupport_profileError abs_profileError_le
    (fun y hy ↦ profileError_eq_zero hy) hx
  change |hilbertPV profileError x| ≤ (2 * (4 * slopeError) +
    4 * 10 * (slopeError / 400)) / Real.pi at h
  apply h.trans
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith [Real.pi_gt_three, slopeError_pos]

/-- Difference of the normalized velocities. -/
def velocityError : ℝ → ℝ :=
  interpolatedVelocity exactSlopes - interpolatedVelocity GlobalReplay.candidateSlopes

/-- The derivative of the velocity error is the Hilbert transform of the profile error. -/
theorem hasDerivAt_velocityError (x : ℝ) :
    HasDerivAt velocityError (hilbertPV profileError x) x := by
  rw [hilbertPV_profileError]
  exact (hasDerivAt_interpolatedVelocity exactSlopes x).sub
    (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes x)

/-- The common velocity normalization cancels exactly at the origin. -/
theorem velocityError_zero : velocityError 0 = 0 := by
  simp only [velocityError, Pi.sub_apply, interpolatedVelocity_zero, sub_self]

/-- A derivative bound controls a function by its distance from a zero in the interval. -/
private theorem abs_le_mul_dist_of_deriv_le {f : ℝ → ℝ} {a b p x C : ℝ}
    (hf : ∀ y, DifferentiableAt ℝ f y)
    (hbound : ∀ y ∈ Icc a b, ‖deriv f y‖ ≤ C)
    (hp : p ∈ Icc a b) (hx : x ∈ Icc a b) (hzero : f p = 0) :
    |f x| ≤ C * |x - p| := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hf y) hbound hp hx
  simpa only [hzero, sub_zero, Real.norm_eq_abs] using h

/-- Pointwise velocity error with its origin factor retained. -/
theorem abs_velocityError_le {x : ℝ} (hx : x ∈ Icc (-10 : ℝ) 10) :
    |velocityError x| ≤ 3 * slopeError * |x| := by
  have hbound (y : ℝ) (hy : y ∈ Icc (-10 : ℝ) 10) :
      ‖deriv velocityError y‖ ≤ 3 * slopeError := by
    rw [(hasDerivAt_velocityError y).deriv, Real.norm_eq_abs, hilbertPV_profileError]
    exact abs_hilbert_error_le (abs_le.mpr hy)
  have h := abs_le_mul_dist_of_deriv_le
    (fun y ↦ (hasDerivAt_velocityError y).differentiableAt) hbound
    (by norm_num : (0 : ℝ) ∈ Icc (-10 : ℝ) 10) hx velocityError_zero
  simpa only [sub_zero] using h

/-- The quotient is totalized at zero, where both velocities agree exactly. -/
theorem abs_weighted_velocityError_le {x : ℝ} (hx : x ∈ Icc (-10 : ℝ) 10) :
    |velocityError x / x| ≤ 3 * slopeError := by
  by_cases hx0 : x = 0
  · simp only [hx0, div_zero, abs_zero]
    exact mul_nonneg (by norm_num) slopeError_pos.le
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hx0)).mpr (abs_velocityError_le hx)

/-- The concrete equal scaling rates are defined by the velocity at the support endpoint. -/
def normalization (slopes : Fin 8001 → ℝ) : ℝ :=
  -interpolatedVelocity slopes 10 / 10

/-- The endpoint normalization inherits the weighted velocity error bound. -/
theorem abs_normalization_error_le :
    |normalization exactSlopes - normalization GlobalReplay.candidateSlopes| ≤
      3 * slopeError := by
  have h := abs_weighted_velocityError_le (x := 10) (by norm_num)
  have heq : normalization exactSlopes - normalization GlobalReplay.candidateSlopes =
      -(velocityError 10 / 10) := by
    simp only [normalization, velocityError, Pi.sub_apply]
    ring
  simpa only [heq, abs_neg] using h

end DeGregorio.Profiles.Approximation

namespace DeGregorio.Profiles

/-- The canonical velocity is exactly the logarithmic convolution used in panel quadrature. -/
theorem interpolatedVelocity_eq_log_potential (slopes : Fin 8001 → ℝ) (x : ℝ) :
    interpolatedVelocity slopes x =
      Real.pi⁻¹ * ∫ y, Real.log (x - y) * interpolatedProfile slopes y :=
  velocity_eq_log_potential_of_lipschitzWith
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes) (odd_interpolatedProfile slopes)
    (hasDerivAt_interpolatedVelocity slopes) (interpolatedVelocity_zero slopes) x

end DeGregorio.Profiles
end
end

/-!
## Transport coefficient error

Both velocities are defined by the principal value of their own compact Hermite
profile. All numerical input comes from the finite row-residual certificate.
Each profile is normalized so that its transport coefficient `c x + u` vanishes
at ten; the difference of the two coefficients is at most
`6 · slopeError · min x (10 - x)` on `[0, 10]`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory PDE.Analysis CAS.Certificate CAS.Continuum

namespace DeGregorio.Profiles.Approximation

open GlobalReplay

/-- The error in the transport coefficient `c*x+u`, with each profile normalized at ten. -/
def transportError (x : ℝ) : ℝ :=
  (normalization exactSlopes - normalization GlobalReplay.candidateSlopes) * x + velocityError x

/-- The transport error vanishes at the origin. -/
private theorem transportError_zero : transportError 0 = 0 := by
  simp only [transportError, mul_zero, velocityError_zero, zero_add]

/-- Each scaling rate makes the transport coefficient vanish at ten. -/
private theorem transportError_ten : transportError 10 = 0 := by
  simp only [transportError, normalization, velocityError, Pi.sub_apply]
  cas

/-- Differentiating the transport error requires only the continuous Hilbert transform. -/
private theorem hasDerivAt_transportError (x : ℝ) :
    HasDerivAt transportError
      (normalization exactSlopes - normalization GlobalReplay.candidateSlopes +
        hilbertPV profileError x) x := by
  unfold transportError
  convert ((hasDerivAt_id x).const_mul
    (normalization exactSlopes - normalization GlobalReplay.candidateSlopes)).add
      (hasDerivAt_velocityError x) using 1
  · funext y
    simp only [Pi.add_apply, id_eq]
  · simp only [mul_one]

/-- Both the normalization and Hilbert errors contribute to the derivative bound. -/
private theorem abs_deriv_transportError_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |deriv transportError x| ≤ 6 * slopeError := by
  rw [(hasDerivAt_transportError x).deriv, hilbertPV_profileError]
  have h := (abs_add_le
    (normalization exactSlopes - normalization GlobalReplay.candidateSlopes)
    (hilbertPV (interpolatedProfile exactSlopes) x -
      hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) x)).trans
        (add_le_add abs_normalization_error_le
          (abs_hilbert_error_le (by simpa only [abs_of_nonneg hx.1] using hx.2)))
  linarith

/-- Endpoint cancellation controls the transport error by distance to either endpoint. -/
theorem abs_transportError_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    |transportError x| ≤ 6 * slopeError * min x (10 - x) := by
  have hderiv (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 10) :
      ‖deriv transportError y‖ ≤ 6 * slopeError := by
    simpa only [Real.norm_eq_abs] using abs_deriv_transportError_le hy
  have hleft := abs_le_mul_dist_of_deriv_le
    (fun y ↦ (hasDerivAt_transportError y).differentiableAt) hderiv
    (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 10) hx transportError_zero
  have hright := abs_le_mul_dist_of_deriv_le
    (fun y ↦ (hasDerivAt_transportError y).differentiableAt) hderiv
    (by norm_num : (10 : ℝ) ∈ Icc (0 : ℝ) 10) hx transportError_ten
  simp only [sub_zero, abs_of_nonneg hx.1] at hleft
  simp only [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at hright
  rcases le_total x (10 - x) with hl | hr
  · simpa only [min_eq_left hl] using hleft
  · simpa only [min_eq_right hr] using hright

end DeGregorio.Profiles.Approximation
end
end
