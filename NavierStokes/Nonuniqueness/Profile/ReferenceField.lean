/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
public import NavierStokes.Nonuniqueness.Profile.FarField
public import PDE.Fluid.NavierStokes.Nonuniqueness.Localization
import PDE.Fluid.NavierStokes.Stationary.FarFieldDecay
public import PDE.Fluid.NavierStokes.Nonuniqueness.UnstableProfile
import NavierStokes.Nonuniqueness.Profile.WholeSpaceSobolev
public import PDE.Fluid.NavierStokes.Stationary.Representative
import Mathlib.Analysis.InnerProductSpace.PiL2
import PDE.Analysis.Calculus.Divergence
import PDE.Analysis.Calculus.Divergence.Locality
import PDE.Analysis.Calculus.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The smooth reference field of the finite candidate

The candidate `Ū` is smooth and divergence free away from the origin. The reference field

`W = (1 - χ) Ū + k M`,  `∇χ(x) = k(x) x`,

with the radial cutoff `χ` of the localization (one on the ball of radius `3/4`, zero outside
the ball of radius `3/2`) is smooth on all of `ℝ³`, vanishes near the origin, equals `Ū` outside
the ball of radius `3/2`, and is divergence free. The correction `M` is the stream field of the
meridional modes: for a mode with radial factor `F`, angular polynomial `P` and eigenvalue `μ`,
`M = r² F(r) / μ · P'(cos θ) sin θ e_θ = Ψ × x`, where `Ψ = r F(r) / μ · P'(cos θ) sin θ e_φ` is a
vector potential of the mode, so `W` is the curl of `(1 - χ) Ψ` plus the cut-off swirl. The
proof uses only that `M` is orthogonal to `x` with divergence `r F(r) P(cos θ)`, which cancels
`∇χ · Ū = k r F(r) P(cos θ)`; the swirl modes are orthogonal to `x` and need no correction.

Since `W = Ū` far out, `W` has symbol decay of order `-1` and its stationary operator of order
`-3`, so `W ∈ L⁴ ∩ L⁶`, `∇W ∈ L³`, every derivative of positive order is square integrable, and
every derivative of the stationary operator is square integrable. These are the hypotheses on
the reference field in the regularity of the exact profile (Hou, Wang and Yang,
arXiv:2509.25116v3, Section 2.1).

## Implementation notes

Section 2.1 makes the cut-off profile divergence free with the Leray projection `U_far = Π(χ̃ U)` of
equation (2.1), which subtracts the gradient of the solution of (2.3). We add the local correction
`k M` instead, which needs no Poisson equation and vanishes outside the ball of radius `3/2`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 2.1: a field in the role of `U_far` of equation (2.1), with the properties used in
  the proof of Proposition 3.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory NormedSpace Polynomial
open PDE.FDeriv.Spherical
open PDE.Analysis (HasSymbolDecay)
open NavierStokes.Nonuniqueness (localizationCutoff localizationCutoffSlope)
open scoped ContDiff Topology RealInnerProductSpace BigOperators Sobolev
  SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.SpectralProfile

open PDE

/-! ### Meridional fields -/

variable {M L : ℕ}

/-- The radial component of the candidate is the sum of its meridional radial modes. -/
theorem CandidateCoefficients.inner_cartesianVelocity (B : CandidateCoefficients M L)
    {x : ℝ^3} (hx : x ≠ 0) :
    ⟪x, B.cartesianVelocity x⟫ = ∑ l : Fin L, ‖x‖ *
      physicalRadialMode B.scale (fun m ↦ B.radial m l) ‖x‖ *
        (angularPolynomial L l).eval (polarCosine x) := by
  simp only [CandidateCoefficients.cartesianVelocity, inner_sum, inner_add_right,
    CandidateCoefficients.cartesianMeridionalMode, CandidateCoefficients.cartesianAzimuthalMode,
    inner_meridionalField _ _ _ _ hx, inner_azimuthalField, add_zero]

/-! ### The stream correction -/

/-- The radial factor `r² F(r) / μ` of the stream correction of a meridional mode. -/
def CandidateCoefficients.streamRadial (B : CandidateCoefficients M L) (l : Fin L) (r : ℝ) :
    ℝ :=
  r ^ 2 * physicalRadialMode B.scale (fun m ↦ B.radial m l) r / evenAngularEigenvalue l

/-- The stream correction of one meridional mode: a polar field orthogonal to the position. -/
def CandidateCoefficients.streamMode (B : CandidateCoefficients M L) (l : Fin L) :
    ℝ^3 → ℝ^3 :=
  meridionalField (fun _ ↦ 0) (B.streamRadial l) (fun c ↦ (angularPolynomial L l).eval c)
    (fun c ↦ (angularPolynomial L l).derivative.eval c)

/-- The stream correction of the candidate: the sum over its meridional modes. -/
def CandidateCoefficients.streamCorrection (B : CandidateCoefficients M L) (x : ℝ^3) : ℝ^3 :=
  ∑ l : Fin L, B.streamMode l x

/-- The stream radial factor is smooth. -/
theorem CandidateCoefficients.contDiff_streamRadial (B : CandidateCoefficients M L) (l : Fin L) :
    ContDiff ℝ ∞ (B.streamRadial l) :=
  ((contDiff_id.pow 2).mul (contDiff_physicalRadialMode_infty B.scale _)).div_const _

/-- Each stream mode is smooth away from the origin. -/
theorem CandidateCoefficients.contDiffAt_streamMode (B : CandidateCoefficients M L) (l : Fin L)
    {x : ℝ^3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (B.streamMode l) x := by
  rw [show B.streamMode l = _ from funext (meridionalField_split _ _ (angularPolynomial L l))]
  exact (contDiffAt_radial_smul_normalize contDiff_const
    (contDiff_radialAngularKernel_infty _) hx).add
    (contDiffAt_radial_smul_normalize (B.contDiff_streamRadial l)
      (contDiff_polarAngularKernel_infty _) hx)

/-- The stream correction is smooth away from the origin. -/
theorem CandidateCoefficients.contDiffAt_streamCorrection (B : CandidateCoefficients M L)
    {x : ℝ^3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ B.streamCorrection x := by
  unfold CandidateCoefficients.streamCorrection
  exact ContDiffAt.sum fun l _ ↦ B.contDiffAt_streamMode l hx

/-- The stream correction is orthogonal to the position. -/
theorem CandidateCoefficients.inner_streamCorrection (B : CandidateCoefficients M L)
    {x : ℝ^3} (hx : x ≠ 0) : ⟪x, B.streamCorrection x⟫ = 0 := by
  simp only [CandidateCoefficients.streamCorrection, inner_sum,
    CandidateCoefficients.streamMode, inner_meridionalField _ _ _ _ hx, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- The divergence of a stream mode is the radial component of its meridional mode. -/
theorem CandidateCoefficients.divergence_streamMode (B : CandidateCoefficients M L) (l : Fin L)
    {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (B.streamMode l) x = ‖x‖ *
      physicalRadialMode B.scale (fun m ↦ B.radial m l) ‖x‖ *
        (angularPolynomial L l).eval (polarCosine x) := by
  set P := angularPolynomial L l
  have hG := ((B.contDiff_streamRadial l).differentiable (by simp) ‖x‖).hasDerivAt
  unfold CandidateCoefficients.streamMode
  rw [divergence_meridionalField hx (hasDerivAt_const _ _) hG (P.hasDerivAt _)
    (P.derivative.hasDerivAt _)]
  have hangular : 2 * polarCosine x * P.derivative.eval (polarCosine x) -
      (1 - polarCosine x ^ 2) * P.derivative.derivative.eval (polarCosine x) =
        evenAngularEigenvalue l * P.eval (polarCosine x) := by
    have h := angularPolynomial_equation L l (polarCosine x)
    linarith only [h]
  rw [hangular]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hμ : evenAngularEigenvalue l ≠ 0 := by
    unfold evenAngularEigenvalue
    positivity
  simp only [CandidateCoefficients.streamRadial]
  field_simp
  ring

/-- The divergence of the stream correction is the radial component of the candidate. -/
theorem CandidateCoefficients.divergence_streamCorrection (B : CandidateCoefficients M L)
    {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence B.streamCorrection x = ⟪x, B.cartesianVelocity x⟫ := by
  rw [B.inner_cartesianVelocity hx]
  unfold CandidateCoefficients.streamCorrection
  rw [divergence_sum _ x fun l ↦ (B.contDiffAt_streamMode l hx).differentiableAt (by simp)]
  exact Finset.sum_congr rfl fun l _ ↦ B.divergence_streamMode l hx

/-! ### The reference field -/

/-- The smooth reference field `W = (1 - χ) Ū + k M` of a candidate, with the localization cutoff
`χ` of radius `3/4` and `∇χ = k x`. -/
def CandidateCoefficients.referenceField (B : CandidateCoefficients M L) (x : ℝ^3) : ℝ^3 :=
  (1 - localizationCutoff (3 / 4) x) • B.cartesianVelocity x +
    localizationCutoffSlope (3 / 4) x • B.streamCorrection x

/-- The reference field vanishes on the ball of radius `3/4`. -/
theorem CandidateCoefficients.referenceField_of_norm_lt (B : CandidateCoefficients M L)
    {x : ℝ^3} (hx : ‖x‖ < 3 / 4) : B.referenceField x = 0 := by
  rw [CandidateCoefficients.referenceField,
    Nonuniqueness.localizationCutoff_of_norm_le (by norm_num) hx.le,
    Nonuniqueness.localizationCutoffSlope_of_norm_lt (by norm_num) hx]
  simp

/-- The reference field equals the candidate outside the ball of radius `3/2`. -/
theorem CandidateCoefficients.referenceField_of_lt_norm (B : CandidateCoefficients M L)
    {x : ℝ^3} (hx : 3 / 2 < ‖x‖) : B.referenceField x = B.cartesianVelocity x := by
  rw [CandidateCoefficients.referenceField,
    Nonuniqueness.localizationCutoff_of_two_mul_le (by norm_num) (by linarith),
    Nonuniqueness.localizationCutoffSlope_of_two_mul_lt (by norm_num) (by linarith)]
  simp

/-- The reference field is smooth on all of `ℝ³`. -/
theorem CandidateCoefficients.contDiff_referenceField (B : CandidateCoefficients M L) :
    ContDiff ℝ ∞ B.referenceField := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : ‖x‖ < 3 / 4
  · have hev : B.referenceField =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact B.referenceField_of_norm_lt hy
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    exact ((contDiffAt_const.sub (Nonuniqueness.contDiff_localizationCutoff _).contDiffAt).smul
      (B.contDiffAt_cartesianVelocity hx0)).add
      ((Nonuniqueness.contDiff_localizationCutoffSlope _).contDiffAt.smul
        (B.contDiffAt_streamCorrection hx0))

/-- The reference field is divergence free. -/
theorem CandidateCoefficients.divergence_referenceField (B : CandidateCoefficients M L)
    (x : ℝ^3) : PDE.divergence B.referenceField x = 0 := by
  by_cases hx : ‖x‖ < 3 / 4
  · apply Filter.EventuallyEq.divergence_eq_zero
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact B.referenceField_of_norm_lt hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hχ : DifferentiableAt ℝ (fun y ↦ 1 - localizationCutoff (3 / 4) y) x :=
    (differentiableAt_const _).sub
      ((Nonuniqueness.contDiff_localizationCutoff _).differentiable (by simp) x)
  have hk : DifferentiableAt ℝ (localizationCutoffSlope (3 / 4)) x :=
    (Nonuniqueness.contDiff_localizationCutoffSlope _).differentiable (by simp) x
  have hU : DifferentiableAt ℝ B.cartesianVelocity x :=
    (B.contDiffAt_cartesianVelocity hx0).differentiableAt (by simp)
  have hM : DifferentiableAt ℝ B.streamCorrection x :=
    (B.contDiffAt_streamCorrection hx0).differentiableAt (by simp)
  have h₁ : DifferentiableAt ℝ
      (fun y ↦ (1 - localizationCutoff (3 / 4) y) • B.cartesianVelocity y) x := hχ.smul hU
  have h₂ : DifferentiableAt ℝ
      (fun y ↦ localizationCutoffSlope (3 / 4) y • B.streamCorrection y) x := hk.smul hM
  unfold CandidateCoefficients.referenceField
  rw [divergence_add_of_differentiableAt h₁ h₂,
    PDE.Analysis.divergence_smul hχ hU, PDE.Analysis.divergence_smul hk hM,
    B.divergence_cartesianVelocity hx0, B.divergence_streamCorrection hx0,
    Nonuniqueness.fderiv_localizationCutoffSlope_apply_eq_zero _ (B.inner_streamCorrection hx0),
    fderiv_const_sub, neg_apply,
    Nonuniqueness.fderiv_localizationCutoff_apply]
  ring

/-- The candidate minus its reference field is supported in the closed ball of radius `3/2`. -/
theorem CandidateCoefficients.hasCompactSupport_cartesianVelocity_sub_referenceField
    (B : CandidateCoefficients M L) :
    HasCompactSupport (fun x ↦ B.cartesianVelocity x - B.referenceField x) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^3) (3 / 2)) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [B.referenceField_of_lt_norm hx, sub_self]

/-- The reference field has symbol decay of order `-1`. -/
theorem CandidateCoefficients.hasSymbolDecay_referenceField (B : CandidateCoefficients M L)
    (hscale : 0 < B.scale) : HasSymbolDecay (-1) B.referenceField :=
  (B.hasSymbolDecay_cartesianVelocity hscale).of_eqOn_far
    B.contDiff_referenceField.contDiffOn fun _ hx ↦ B.referenceField_of_lt_norm hx

/-- The stationary operator of the candidate has symbol decay of order `-3`. -/
theorem CandidateCoefficients.hasSymbolDecay_stationaryVelocityOperator
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    HasSymbolDecay (-3) (stationaryVelocityOperator B.cartesianVelocity) :=
  NavierStokes.hasSymbolDecay_stationaryVelocityOperator (fun x _ hc ↦ B.angularDatum_smul x hc)
    B.hasSymbolDecay_angularDatum (B.hasSymbolDecay_cartesianVelocity_sub_farField hscale)

/-- The stationary operator of the reference field has symbol decay of order `-3`. -/
theorem CandidateCoefficients.hasSymbolDecay_stationaryVelocityOperator_referenceField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    HasSymbolDecay (-3) (stationaryVelocityOperator B.referenceField) := by
  have hopen : IsOpen {x : ℝ^3 | 3 / 2 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have heq := stationaryVelocityOperator_eqOn hopen
    (fun x (hx : 3 / 2 < ‖x‖) ↦ B.referenceField_of_lt_norm hx)
  exact (B.hasSymbolDecay_stationaryVelocityOperator hscale).of_eqOn_far
    (contDiff_stationaryVelocityOperator B.contDiff_referenceField).contDiffOn
    fun x hx ↦ heq hx

/-- Every derivative of order `k` of the reference field is bounded by `C / (1 + ‖x‖)^(k+1)`. -/
theorem CandidateCoefficients.exists_one_add_norm_bound_iteratedFDeriv_referenceField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (k : ℕ) :
    ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k B.referenceField x‖ ≤ C / (1 + ‖x‖) ^ (k + 1) := by
  have h := (B.hasSymbolDecay_referenceField hscale).exists_bound_one_add_norm
    B.contDiff_referenceField (k := k) (by omega)
  rwa [show ((k : ℤ) - (-1 : ℤ)).toNat = k + 1 by omega] at h

/-- Every derivative of the reference field is bounded. -/
theorem CandidateCoefficients.exists_bound_iteratedFDeriv_referenceField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k B.referenceField x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := B.exists_one_add_norm_bound_iteratedFDeriv_referenceField hscale k
  exact ⟨C, fun x ↦ (hC x).trans (div_le_self hC0 (one_le_pow₀ (by
    linarith [norm_nonneg x])))⟩

/-- The reference field lies in `L⁶`, its derivative in `L³`, its derivatives of positive order
in `L²`, every derivative of its stationary operator in `L²`, and the field in `L⁴`. -/
theorem CandidateCoefficients.referenceField_integrability (B : CandidateCoefficients M L)
    (hscale : 0 < B.scale) :
    MemLp B.referenceField 6 volume ∧ MemLp (fderiv ℝ B.referenceField) 3 volume ∧
      (∀ k, 1 ≤ k → MemLp (iteratedFDeriv ℝ k B.referenceField) 2 volume) ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (stationaryVelocityOperator B.referenceField)) 2
        volume) ∧
      MemLp B.referenceField 4 volume := by
  have hW := B.hasSymbolDecay_referenceField hscale
  have hWc := B.contDiff_referenceField
  have hdim : (Module.finrank ℝ (ℝ^3) : ℝ) = 3 := by simp
  refine ⟨hW.memLp hWc (by rw [hdim]; norm_num),
    hW.fderiv.memLp (hWc.fderiv_right (by simp)) (by rw [hdim]; norm_num),
    fun k hk ↦ hW.memLp_iteratedFDeriv hWc k ?_,
    fun k ↦ (B.hasSymbolDecay_stationaryVelocityOperator_referenceField hscale
      ).memLp_iteratedFDeriv (contDiff_stationaryVelocityOperator hWc) k ?_,
    hW.memLp hWc (by rw [hdim]; norm_num)⟩
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hdim]
    simp only [ENNReal.toReal_ofNat]
    push_cast
    linarith
  · rw [hdim]
    simp only [ENNReal.toReal_ofNat]
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Every derivative of the reference field lies in `L⁴`. -/
theorem CandidateCoefficients.memLp_four_iteratedFDeriv_referenceField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k B.referenceField) 4 volume :=
  (B.hasSymbolDecay_referenceField hscale).memLp_iteratedFDeriv B.contDiff_referenceField k (by
    simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-- Every derivative of the reference field tends to zero at infinity. -/
theorem CandidateCoefficients.tendsto_iteratedFDeriv_referenceField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (k : ℕ) :
    Tendsto (iteratedFDeriv ℝ k B.referenceField) (cocompact (ℝ^3)) (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := B.exists_one_add_norm_bound_iteratedFDeriv_referenceField hscale k
  have hlim : Tendsto (fun x : ℝ^3 ↦ C / (1 + ‖x‖) ^ (k + 1)) (cocompact (ℝ^3)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℝ^3))))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun x ↦ norm_nonneg _) hC hlim)

/-- The reference field minus the far field `‖x‖⁻¹ A(x)`, cut off near the origin by
`1 - unitCutoff`, is square integrable. -/
theorem CandidateCoefficients.memLp_two_referenceField_sub_farField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (fun x ↦ B.referenceField x -
      (1 - Nonuniqueness.unitCutoff x) • (‖x‖⁻¹ • B.angularDatum x)) 2 volume := by
  set f : ℝ^3 → ℝ^3 := fun x ↦ B.referenceField x -
    (1 - Nonuniqueness.unitCutoff x) • (‖x‖⁻¹ • B.angularDatum x) with hf
  obtain ⟨Ce, hCe⟩ := (B.hasSymbolDecay_cartesianVelocity_sub_farField hscale).bound_inv_pow
    (m := 3) 0
  obtain ⟨CW, hCW⟩ := B.exists_bound_iteratedFDeriv_referenceField hscale 0
  obtain ⟨Cu, hCu⟩ := B.hasSymbolDecay_farField.bound_inv_pow (m := 1) 0
  have hu : ∀ x : ℝ^3, x ≠ 0 → ContinuousAt (fun y ↦ ‖y‖⁻¹ • B.angularDatum y) x :=
    fun x hx ↦ (B.hasSymbolDecay_farField.contDiffAt hx).continuousAt
  have hmeas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_continuousAt_of_ne (x₀ := 0) fun x hx ↦
      B.contDiff_referenceField.continuous.continuousAt.sub
        ((continuousAt_const.sub Nonuniqueness.contDiff_unitCutoff.continuous.continuousAt).smul
          (hu x hx))
  have hW : ∀ x, ‖B.referenceField x‖ ≤ |CW| := fun x ↦ by
    simpa only [norm_iteratedFDeriv_zero] using (hCW x).trans (le_abs_self _)
  have hnear : ∀ x : ℝ^3, ‖x‖ ≤ 2 → ‖f x‖ ≤ |CW| + |Cu| := by
    intro x hx
    refine (norm_sub_le _ _).trans (add_le_add (hW x) ?_)
    by_cases hx1 : ‖x‖ ≤ 1
    · rw [Nonuniqueness.unitCutoff_of_norm_le_one hx1, sub_self, zero_smul, norm_zero]
      exact abs_nonneg _
    · have hx1' : 1 ≤ ‖x‖ := (not_le.mp hx1).le
      have h := hCu x hx1'
      rw [norm_iteratedFDeriv_zero, add_zero, pow_one] at h
      have hχ : ‖1 - Nonuniqueness.unitCutoff x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Nonuniqueness.unitCutoff_nonneg x,
          Nonuniqueness.unitCutoff_le_one x]
      rw [norm_smul]
      calc ‖1 - Nonuniqueness.unitCutoff x‖ * ‖‖x‖⁻¹ • B.angularDatum x‖ ≤ 1 * (|Cu| * 1) :=
            mul_le_mul hχ (h.trans (mul_le_mul (le_abs_self _) (inv_le_one_of_one_le₀ hx1')
              (by positivity) (abs_nonneg _))) (norm_nonneg _) zero_le_one
        _ = |Cu| := by ring
  have hfar : ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖f x‖ ≤ C / ‖x‖ ^ 3 := by
    refine ⟨8 * (|CW| + |Cu|) + |Ce|, by positivity, fun x hx ↦ ?_⟩
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [le_div_iff₀ (pow_pos hpos 3)]
    by_cases hx2 : ‖x‖ ≤ 2
    · calc ‖f x‖ * ‖x‖ ^ 3 ≤ (|CW| + |Cu|) * 2 ^ 3 :=
            mul_le_mul (hnear x hx2) (pow_le_pow_left₀ hpos.le hx2 3) (by positivity)
              (by positivity)
        _ ≤ 8 * (|CW| + |Cu|) + |Ce| := by nlinarith [abs_nonneg Ce]
    · have hx2' : 2 < ‖x‖ := not_le.mp hx2
      have hfx : f x = B.cartesianVelocity x - ‖x‖⁻¹ • B.angularDatum x := by
        rw [hf]
        simp only
        rw [Nonuniqueness.unitCutoff_of_two_le_norm hx2'.le, sub_zero, one_smul,
          B.referenceField_of_lt_norm (by linarith)]
      have h := hCe x (by linarith)
      rw [norm_iteratedFDeriv_zero, add_zero, inv_pow] at h
      rw [hfx]
      calc ‖B.cartesianVelocity x - ‖x‖⁻¹ • B.angularDatum x‖ * ‖x‖ ^ 3
          ≤ Ce * (‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = Ce := by field_simp
        _ ≤ 8 * (|CW| + |Cu|) + |Ce| := by
            linarith [le_abs_self Ce, abs_nonneg CW, abs_nonneg Cu]
  obtain ⟨C, hC0, hC⟩ := PDE.Analysis.Radial.exists_one_add_norm_pow_bound_of_near_far 3
    (g := fun x ↦ ‖f x‖) (fun x ↦ norm_nonneg _)
    ⟨|CW| + |Cu|, fun x hx ↦ hnear x (by linarith)⟩ hfar
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound hmeas hC0
    (Filter.Eventually.of_forall hC) (by simp)

/-- The candidate minus its reference field is a divergence-free field in `H¹(ℝ³)³`. -/
theorem CandidateCoefficients.exists_solenoidal_H1_cartesianVelocity_sub_referenceField
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.divergenceCLM w = 0 ∧
      Stationary.representative w =ᵐ[volume]
        fun x ↦ B.cartesianVelocity x - B.referenceField x := by
  set V : ℝ^3 → ℝ^3 := fun x ↦ B.cartesianVelocity x - B.referenceField x with hVdef
  have hWc := B.contDiff_referenceField
  have hlip : LocallyLipschitz V :=
    B.locallyLipschitz_cartesianVelocity.sub (hWc.of_le (by simp)).locallyLipschitz
  have hdiff : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ V x := fun hx ↦
    ((B.contDiffAt_cartesianVelocity hx).differentiableAt (by simp)).sub
      (hWc.differentiable (by simp) _)
  have hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence V x = 0 := by
    intro x hx
    have hU := (B.contDiffAt_cartesianVelocity hx).differentiableAt (by simp)
    have hW := hWc.differentiable (by simp) x
    rw [hVdef, divergence_sub (fun i ↦ ((EuclideanSpace.proj i).differentiableAt).comp x hU)
      (fun i ↦ ((EuclideanSpace.proj i).differentiableAt).comp x hW),
      B.divergence_cartesianVelocity hx, B.divergence_referenceField, sub_zero]
  have hsupp := B.hasCompactSupport_cartesianVelocity_sub_referenceField
  have hV2 : MemLp V 2 volume :=
    (B.continuous_cartesianVelocity.sub hWc.continuous).memLp_of_hasCompactSupport hsupp
  obtain ⟨CU, -, hCU⟩ := B.exists_global_bound_fderiv_cartesianVelocity hscale
  obtain ⟨CW, hCW⟩ := B.exists_bound_iteratedFDeriv_referenceField hscale 1
  have hDbound : ∀ x, ‖fderiv ℝ V x‖ ≤ CU + |CW| := by
    intro x
    have hW1 : ‖fderiv ℝ B.referenceField x‖ ≤ |CW| := by
      rw [← norm_iteratedFDeriv_one]
      exact (hCW x).trans (le_abs_self _)
    by_cases hx : ‖x‖ < 3 / 4
    · have hev : V =ᶠ[𝓝 x] B.cartesianVelocity := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        simp only [hVdef, B.referenceField_of_norm_lt hy, sub_zero]
      rw [hev.fderiv_eq]
      exact (hCU x).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have hx0 : x ≠ 0 := by
        rintro rfl
        norm_num at hx
      have hU := (B.contDiffAt_cartesianVelocity hx0).differentiableAt (by simp)
      have hsub : HasFDerivAt (fun y ↦ B.cartesianVelocity y - B.referenceField y)
          (fderiv ℝ B.cartesianVelocity x - fderiv ℝ B.referenceField x) x :=
        hU.hasFDerivAt.sub (hWc.differentiable (by simp) x).hasFDerivAt
      rw [hVdef, hsub.fderiv]
      exact (norm_sub_le _ _).trans (add_le_add (hCU x) hW1)
  have hD2 : MemLp (fderiv ℝ V) 2 volume :=
    (hsupp.fderiv (𝕜 := ℝ)).memLp_of_bound (measurable_fderiv ℝ V).aestronglyMeasurable
      (CU + |CW|) (Filter.Eventually.of_forall hDbound)
  obtain ⟨U, hbase, -, hneg⟩ :=
    exists_solenoidal_wholeSpace_H1_of_locallyLipschitz hlip hdiff hdiv hV2 hD2
  refine ⟨WithLp.toLp 2 U, ?_, ?_⟩
  · rw [Stationary.divergenceCLM_apply]
    have h := congrArg Neg.neg hneg
    simp only [SobolevSpace.GraphSpace.negativeDivergence, neg_neg, neg_zero] at h
    exact h
  · have hall : ∀ᵐ x ∂volume, ∀ i, SobolevSpace.GraphSpace.baseRepresentative (U i) x =
        V x i := by
      rw [ae_all_iff]
      intro i
      have h := hbase i
      simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at h
      exact h
    filter_upwards [hall] with x hx
    ext i
    simp only [Stationary.representative_apply, Stationary.massCLM_apply]
    exact hx i

end NavierStokes.SpectralProfile

namespace NavierStokes.Nonuniqueness

open SpectralProfile

/-- The smooth reference field `W` of the frozen candidate: smooth, divergence free, zero near the
origin and equal to the candidate outside the ball of radius `3/2`. -/
def referenceField : ℝ^3 → ℝ^3 :=
  frozenCandidate.referenceField

/-- The reference field is smooth. -/
theorem contDiff_referenceField : ContDiff ℝ (⊤ : ℕ∞) referenceField :=
  frozenCandidate.contDiff_referenceField

/-- The reference field is divergence free. -/
theorem divergence_referenceField (x : ℝ^3) : PDE.divergence referenceField x = 0 :=
  frozenCandidate.divergence_referenceField x

/-- The frozen candidate minus the reference field has compact support. -/
theorem hasCompactSupport_cartesianVelocity_sub_referenceField :
    HasCompactSupport (fun x ↦ frozenCandidate.cartesianVelocity x - referenceField x) :=
  frozenCandidate.hasCompactSupport_cartesianVelocity_sub_referenceField

/-- Every derivative of the reference field is bounded. -/
theorem exists_bound_iteratedFDeriv_referenceField (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k referenceField x‖ ≤ C :=
  frozenCandidate.exists_bound_iteratedFDeriv_referenceField frozenCandidate_scale_pos k

/-- Integrability of the reference field: `W ∈ L⁶`, `∇W ∈ L³`, `∇ᵏW ∈ L²` for `k ≥ 1`,
`∇ᵏ` of its stationary operator in `L²` for every `k`, and `W ∈ L⁴`. -/
theorem referenceField_integrability :
    MemLp referenceField 6 volume ∧ MemLp (fderiv ℝ referenceField) 3 volume ∧
      (∀ k, 1 ≤ k → MemLp (iteratedFDeriv ℝ k referenceField) 2 volume) ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (stationaryVelocityOperator referenceField)) 2 volume) ∧
      MemLp referenceField 4 volume :=
  frozenCandidate.referenceField_integrability frozenCandidate_scale_pos

/-- Every derivative of the reference field lies in `L⁴`. -/
theorem memLp_four_iteratedFDeriv_referenceField (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k referenceField) 4 volume :=
  frozenCandidate.memLp_four_iteratedFDeriv_referenceField frozenCandidate_scale_pos k

/-- Every derivative of the reference field tends to zero at infinity. -/
theorem tendsto_iteratedFDeriv_referenceField (k : ℕ) :
    Tendsto (iteratedFDeriv ℝ k referenceField) (cocompact (ℝ^3)) (𝓝 0) :=
  frozenCandidate.tendsto_iteratedFDeriv_referenceField frozenCandidate_scale_pos k

/-- The reference field minus the far field `‖x‖⁻¹ A(x)`, cut off near the origin by
`1 - unitCutoff`, is square integrable. -/
theorem memLp_two_referenceField_sub_farField :
    MemLp (fun x ↦ referenceField x -
      (1 - Nonuniqueness.unitCutoff x) • (‖x‖⁻¹ • angularDatum x)) 2 volume :=
  frozenCandidate.memLp_two_referenceField_sub_farField frozenCandidate_scale_pos

/-- The frozen candidate minus the reference field is a divergence-free field in `H¹(ℝ³)³`. -/
theorem exists_solenoidal_H1_cartesianVelocity_sub_referenceField :
    ∃ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.divergenceCLM w = 0 ∧
      Stationary.representative w =ᵐ[volume]
        fun x ↦ frozenCandidate.cartesianVelocity x - referenceField x :=
  frozenCandidate.exists_solenoidal_H1_cartesianVelocity_sub_referenceField
    frozenCandidate_scale_pos

end NavierStokes.Nonuniqueness
