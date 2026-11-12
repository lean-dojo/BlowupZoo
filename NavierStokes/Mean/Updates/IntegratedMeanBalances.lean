/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Core.Integration.ParameterIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Mean.Pressure.Stream
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PDE.Analysis.Calculus.CompactCurry

/-!
# Integrated tangential balances from radial differential expressions

The mean momentum equations of Proposition 8.1 are in conservative radial form, Equation (8.3).
Integrating them against `r^2` (swirl) and `r` (axial) removes every radial divergence and viscosity
term of a compactly supported field, which leaves identities between parameter derivatives of a few
radial moments. These cancellations hold, torus derivatives of periodic fields average to zero, and
a pressure identity turns the axial flux moment into `axialDefect` plus a multiple of `∫ gr`.

All moments are Bochner integrals. Parameter derivatives pass under the integrals by the dominated
differentiation theorem in `TransportPrimitive`. SymLean's `cas` closes the four weighted
derivative identities.

## Main definitions

* `moment`: the radial moment `∫ r^n f r`.
* `radialMoment`: the radial moment of a parameter family.
* `torusAverage`: the average over both torus variables.
* `SmoothShell`: joint smoothness and a common compact radial shell.

## Main results

* `angular_divergence_moment`, `axial_divergence_moment`: the weighted divergences are exact.
* `angular_viscosity_moment`, `axial_viscosity_moment`: the weighted viscous terms are exact.
* `pressure_moment_reconstructed`: the moment of a reconstructed pressure.
* `radialMoment_parameterPartial`: parameter derivatives commute with radial moments.
* `torusAverage_torusPartial_zero`: torus derivatives of periodic fields average to zero.
* `constructed_pressure_moment`: the moment of the constructed compact pressure.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 8.4: the weighted divergences, the viscous integrals and the pressure
  moment.
-/

public section

noncomputable section

namespace NavierStokes.IntegratedMeanBalances

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval

/-- The radial moment `∫ r^n f r` over the whole line. -/
@[expose] noncomputable def moment (n : ℕ) (f : ℝ → ℝ) : ℝ := ∫ r, r ^ n * f r

/-- For a continuous `f` with compact support, `r ↦ r ^ n * f r` is integrable. -/
theorem weighted_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (n : ℕ) : Integrable (fun r ↦ r ^ n * f r) :=
  ((continuous_id.pow n).mul hf).integrable_of_hasCompactSupport hs.mul_left

/-- Moments are additive on integrable weighted profiles. -/
private theorem moment_add {f g : ℝ → ℝ} (n : ℕ)
    (hf : Integrable (fun r ↦ r ^ n * f r))
    (hg : Integrable (fun r ↦ r ^ n * g r)) :
    moment n (fun r ↦ f r + g r) = moment n f + moment n g := by
  simp only [moment, mul_add]
  exact integral_add hf hg

/-- Moments respect subtraction of integrable weighted profiles. -/
private theorem moment_sub {f g : ℝ → ℝ} (n : ℕ)
    (hf : Integrable (fun r ↦ r ^ n * f r))
    (hg : Integrable (fun r ↦ r ^ n * g r)) :
    moment n (fun r ↦ f r - g r) = moment n f - moment n g := by
  simp only [moment, mul_sub]
  exact integral_sub hf hg

/-- Moments commute with constant factors: the moment of `c * f` is `c` times that of `f`. -/
theorem moment_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    moment n (fun r ↦ c * f r) = c * moment n f := by
  simp only [moment, ← mul_assoc, mul_comm _ c]
  simp only [mul_assoc, integral_const_mul]

private theorem moment_mul_const (n : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    moment n (fun r ↦ f r * c) = moment n f * c := by
  simp only [moment, ← mul_assoc, integral_mul_const]

private theorem deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Weighted integration by parts; compact support supplies both endpoint terms. -/
private theorem moment_deriv_succ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (n : ℕ) :
    moment (n + 1) (deriv f) = -((n + 1 : ℕ) : ℝ) * moment n f := by
  have hd : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * r ^ n) r := by
    intro r
    simpa using (hasDerivAt_id r).fun_pow (n + 1)
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable (fun r _ ↦ hd r)
    (fun r _ ↦ (hf.differentiable (by simp) r).hasDerivAt)
    (weighted_integrable (deriv_smooth hf).continuous hs.deriv (n + 1))
    (by
      change Integrable (fun r ↦ (((n + 1 : ℕ) : ℝ) * r ^ n) * f r)
      simpa only [mul_assoc] using
        (weighted_integrable hf.continuous hs n).const_mul ((n + 1 : ℕ) : ℝ))
    (weighted_integrable hf.continuous hs (n + 1))
  simpa only [moment, Pi.mul_apply, mul_assoc, integral_const_mul, neg_mul] using hi

/-- The weighted radial divergence `f' + (c / r) f`. -/
@[expose] noncomputable def radialDivergence (c : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv f r + c / r * f r

/-- The radial part `f'' + f'/r - f/r^2` of the vector Laplacian on the swirl component. -/
noncomputable def angularRadialViscosity (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r - f r / r ^ 2

/-- The radial part `f'' + f'/r` of the Laplacian on the axial component. -/
noncomputable def axialRadialViscosity (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r

/-- A weighted profile that agrees almost everywhere with the derivative of a smooth compactly
supported `G` is integrable and has zero moment. -/
private theorem moment_eq_zero_of_ae_deriv {n : ℕ} {f : ℝ → ℝ} (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
    (hs : HasCompactSupport G) (h : (fun r ↦ r ^ n * f r) =ᵐ[volume] deriv G) :
    Integrable (fun r ↦ r ^ n * f r) ∧ moment n f = 0 := by
  have hi : Integrable (deriv G) :=
    (deriv_smooth hG).continuous.integrable_of_hasCompactSupport hs.deriv
  refine ⟨hi.congr h.symm, ?_⟩
  rw [moment, integral_congr_ae h]
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun r ↦ (hG.differentiable (by simp) r).hasDerivAt) hi
    (hG.continuous.integrable_of_hasCompactSupport hs)

/-- The swirl divergence is exact after weighting: `r^2 (f' + 2 f / r) = (r^2 f)'`, so its second
moment vanishes. -/
theorem angular_divergence_moment {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r ↦ r ^ 2 * radialDivergence 2 f r) ∧
      moment 2 (radialDivergence 2 f) = 0 := by
  refine moment_eq_zero_of_ae_deriv (fun r ↦ r ^ 2 * f r) ((contDiff_id.pow 2).mul hf)
    hs.mul_left ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr
  rw [((hasDerivAt_pow 2 r).fun_mul (hf.differentiable (by simp) r).hasDerivAt).deriv]
  cas [radialDivergence]

/-- The axial divergence is exact after weighting: `r (f' + f / r) = (r f)'`. -/
theorem axial_divergence_moment {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r ↦ r ^ 1 * radialDivergence 1 f r) ∧
      moment 1 (radialDivergence 1 f) = 0 := by
  refine moment_eq_zero_of_ae_deriv (fun r ↦ r * f r) (contDiff_id.mul hf) hs.mul_left ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr
  rw [((hasDerivAt_id' r).fun_mul (hf.differentiable (by simp) r).hasDerivAt).deriv]
  cas [radialDivergence]

/-- The swirl viscosity is exact after weighting:
`r^2 (f'' + f' / r - f / r^2) = (r^2 f' - r f)'`. -/
theorem angular_viscosity_moment {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r ↦ r ^ 2 * angularRadialViscosity f r) ∧
      moment 2 (angularRadialViscosity f) = 0 := by
  refine moment_eq_zero_of_ae_deriv (fun r ↦ r ^ 2 * deriv f r - r * f r)
    (((contDiff_id.pow 2).mul (deriv_smooth hf)).sub (contDiff_id.mul hf))
    (hs.deriv.mul_left.sub hs.mul_left) ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr
  have hd := ((deriv_smooth hf).differentiable (by simp) r).hasDerivAt
  rw [(((hasDerivAt_pow 2 r).fun_mul hd).fun_sub
    ((hasDerivAt_id' r).fun_mul (hf.differentiable (by simp) r).hasDerivAt)).deriv]
  cas [angularRadialViscosity]

/-- The axial viscosity is exact after weighting: `r (f'' + f' / r) = (r f')'`. -/
theorem axial_viscosity_moment {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r ↦ r ^ 1 * axialRadialViscosity f r) ∧
      moment 1 (axialRadialViscosity f) = 0 := by
  refine moment_eq_zero_of_ae_deriv (fun r ↦ r * deriv f r) (contDiff_id.mul (deriv_smooth hf))
    hs.deriv.mul_left ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr
  rw [((hasDerivAt_id' r).fun_mul ((deriv_smooth hf).differentiable (by simp) r).hasDerivAt).deriv]
  cas [axialRadialViscosity]

/-- The radial pressure moment follows from the derivative equation. -/
private theorem pressure_moment {p g : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : HasCompactSupport p) (hd : ∀ r, deriv p r = g r) :
    moment 1 p = -(1 / 2 : ℝ) * moment 2 g := by
  have hb := moment_deriv_succ hp hs 1
  rw [show deriv p = g from funext hd] at hb
  norm_num at hb
  linarith

/-- If `p' = g - ρ P` with compact supports, integration by parts gives
`∫ r p = -(1/2) ∫ r^2 g + (∫ r^2 ρ / 2) P`. -/
private theorem pressure_moment_reconstructed {p g ρ : ℝ → ℝ} (P : ℝ)
    (hp : ContDiff ℝ ∞ p) (hsp : HasCompactSupport p)
    (hg : Continuous g) (hsg : HasCompactSupport g)
    (hd : ∀ r, deriv p r = g r - ρ r * P) :
    moment 1 p = -(1 / 2 : ℝ) * moment 2 g + (moment 2 ρ / 2) * P := by
  -- `r² ρ P = r² g - r² p'` is integrable because `g` and `p'` are.
  have hgi := weighted_integrable hg hsg 2
  have hpi := weighted_integrable (deriv_smooth hp).continuous hsp.deriv 2
  have hρi : MeasureTheory.Integrable fun r ↦ r ^ 2 * (ρ r * P) :=
    (hgi.sub hpi).congr (Filter.Eventually.of_forall fun r ↦ by
      simp only [Pi.sub_apply, hd r]; ring)
  rw [pressure_moment hp hsp hd, moment_sub 2 hgi hρi, moment_mul_const]
  ring

/-! ## Smooth compact radial families and their moments -/

section Families

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The radial moment of a field of the radius and a parameter, as a function of the parameter. -/
@[expose] noncomputable def radialMoment (n : ℕ) (F : ℝ × P → ℝ) (p : P) : ℝ :=
  moment n (fun r ↦ F (r, p))

/-- The derivative of a field in the parameter direction `v`, with the radius held fixed. -/
noncomputable def parameterPartial (v : P) (F : ℝ × P → ℝ) (x : ℝ × P) : ℝ :=
  fderiv ℝ F x (0, v)

/-- The parameter partial of a smooth field is smooth. -/
theorem parameterPartial_smooth (v : P) {F : ℝ × P → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (parameterPartial v F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem parameterPartial_supported (v : P) {a b : ℝ} {F : ℝ × P → ℝ}
    (hs : RadialAlias.RadiallySupported a b F) :
    RadialAlias.RadiallySupported a b (parameterPartial v F) :=
  RadialAlias.radialSupport_fderiv_apply hs (0, v)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Each radial slice of a radially supported field has compact support. -/
private theorem radial_slice_compact {a b : ℝ} {F : ℝ × P → ℝ}
    (hs : RadialAlias.RadiallySupported a b F) (p : P) :
    HasCompactSupport (fun r ↦ F (r, p)) :=
  HasCompactSupport.intro isCompact_Icc (fun r hr ↦ by
    by_contra h
    exact hr (hs h))

omit [NormedSpace ℝ P] in
/-- For a radially supported field, the radial moment is the interval integral over `[a, b]`. -/
theorem radialMoment_eq_interval {a b : ℝ} {F : ℝ × P → ℝ}
    (hF : Continuous F) (hs : RadialAlias.RadiallySupported a b F) (n : ℕ) (p : P) :
    radialMoment n F p = ∫ r in a..b, r ^ n * F (r, p) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hc : Continuous (fun r ↦ r ^ n * F (r, p)) :=
    (continuous_id.pow n).mul (hF.comp (continuous_id.prodMk continuous_const))
  have hsp : support (fun r ↦ r ^ n * F (r, p)) ⊆ Icc a b := by
    intro r hr
    exact hs (right_ne_zero_of_mul hr)
  have hi : support (fun r ↦ r ^ n * F (r, p)) ⊆ Ioo a b := by
    simpa only [interior_Icc] using hc.isOpen_support.subset_interior_iff.mpr hsp
  exact hi.trans Ioo_subset_Ioc_self

/-- Differentiation in the parameter passes under an interval integral of a smooth field. -/
private theorem parameterIntegral_fderiv_apply {F : P × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (p v : P) :
    fderiv ℝ (fun q ↦ ∫ r in a..b, F (q, r)) p v =
      ∫ r in a..b, fderiv ℝ F (p, r) (v, 0) := by
  rw [(Core.ParameterIntegral.hasFDerivAt (g := F) hF a b p).fderiv,
    ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · exact ((Core.ParameterIntegral.parameterDerivative_contDiff hF).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable a b

private theorem weighted_swap_smooth {F : ℝ × P → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun x : P × ℝ ↦ x.2 ^ n * F (x.2, x.1)) :=
  (contDiff_snd.pow n).mul (hF.comp (contDiff_snd.prodMk contDiff_fst))

/-- Radial moments of smooth radially supported fields are smooth in the parameter. -/
theorem radialMoment_smooth {a b : ℝ} {F : ℝ × P → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) (n : ℕ) :
    ContDiff ℝ ∞ (radialMoment n F) := by
  have he : radialMoment n F = (fun p ↦ ∫ r in a..b, r ^ n * F (r, p)) :=
    funext (radialMoment_eq_interval hF.continuous hs n)
  rw [he]
  exact PDE.Analysis.contDiff_intervalIntegral
    (H := fun x : P × ℝ ↦ x.2 ^ n * F (x.2, x.1)) (weighted_swap_smooth hF n) a b

/-- The parameter derivative of a radial moment is the moment of the parameter derivative. -/
theorem radialMoment_parameterPartial {a b : ℝ} {F : ℝ × P → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) (n : ℕ) (p v : P) :
    fderiv ℝ (radialMoment n F) p v = radialMoment n (parameterPartial v F) p := by
  have he : radialMoment n F = (fun q ↦ ∫ r in a..b, r ^ n * F (r, q)) :=
    funext (radialMoment_eq_interval hF.continuous hs n)
  rw [he, parameterIntegral_fderiv_apply (weighted_swap_smooth hF n),
    radialMoment_eq_interval (parameterPartial_smooth v hF).continuous
      (parameterPartial_supported v hs)]
  apply intervalIntegral.integral_congr
  intro r _
  have hslice : HasFDerivAt (fun q : P ↦ r ^ n * F (r, q))
      ((r ^ n) • (fderiv ℝ F (r, p)).comp (ContinuousLinearMap.inr ℝ ℝ P)) p := by
    exact (((hF.differentiable (by simp)) (r, p)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right r p)).const_mul (r ^ n)
  have heq := (Core.ParameterIntegral.parameter_hasFDerivAt
    (g := fun x : P × ℝ ↦ x.2 ^ n * F (x.2, x.1))
    (weighted_swap_smooth hF n) p r).unique hslice
  exact congrArg (fun L : P →L[ℝ] ℝ ↦ L v) heq

/-- If a radial moment vanishes identically, so does the moment of each parameter derivative. -/
theorem zero_mass_parameterPartial {a b : ℝ} {F : ℝ × P → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) (n : ℕ)
    (hm : radialMoment n F = 0) (p v : P) :
    radialMoment n (parameterPartial v F) p = 0 := by
  rw [← radialMoment_parameterPartial hF hs n p v, hm]
  simp

/-- If a radial moment vanishes identically, so does the moment of each second parameter
derivative. -/
theorem zero_mass_parameterPartial_twice {a b : ℝ} {F : ℝ × P → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) (n : ℕ)
    (hm : radialMoment n F = 0) (p v w : P) :
    radialMoment n (parameterPartial w (parameterPartial v F)) p = 0 := by
  apply zero_mass_parameterPartial (parameterPartial_smooth v hF)
    (parameterPartial_supported v hs) n _ p w
  funext q
  exact zero_mass_parameterPartial hF hs n hm q v

end Families

/-! ## Torus averages annihilate the lift derivatives -/

section Torus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The average over the first torus variable. -/
noncomputable def torusInner (F : (P × ℝ) × ℝ → ℝ) (q : P × ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, F (q, x)

/-- The average over both torus variables. -/
noncomputable def torusAverage (F : (P × ℝ) × ℝ → ℝ) (p : P) : ℝ :=
  ∫ y in (0 : ℝ)..1, torusInner F (p, y)

/-- The directional derivative of a field in a fixed direction `v`. -/
noncomputable def fixedPartial (v : (P × ℝ) × ℝ) (F : (P × ℝ) × ℝ → ℝ)
    (q : (P × ℝ) × ℝ) : ℝ := fderiv ℝ F q v

/-- The derivative in a slow-parameter direction `v`. -/
noncomputable def slowPartial (v : P) (F : (P × ℝ) × ℝ → ℝ) : (P × ℝ) × ℝ → ℝ :=
  fixedPartial ((v, 0), 0) F

/-- The derivative in a torus direction `v`. -/
noncomputable def torusPartial (v : ℝ × ℝ) (F : (P × ℝ) × ℝ → ℝ) : (P × ℝ) × ℝ → ℝ :=
  fixedPartial ((0, v.2), v.1) F

/-- Periodicity with period one in both torus variables. -/
structure TorusPeriodic (F : (P × ℝ) × ℝ → ℝ) : Prop where
  /-- The field has unit period in the final torus coordinate. -/
  first : ∀ q, F (q + ((0, 0), 1)) = F q
  /-- The field has unit period in the other torus coordinate. -/
  second : ∀ q, F (q + ((0, 1), 0)) = F q

private theorem fixedPartial_smooth (v : (P × ℝ) × ℝ) {F : (P × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fixedPartial v F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem torusInner_smooth {F : (P × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (torusInner F) :=
  PDE.Analysis.contDiff_intervalIntegral (H := F) hF 0 1

/-- Both parameter-integral interchanges are proved from joint smoothness on
the compact torus coordinate square. -/
theorem torusAverage_fderiv {F : (P × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p v : P) :
    fderiv ℝ (torusAverage F) p v = torusAverage (slowPartial v F) p := by
  rw [show torusAverage F = (fun p ↦ ∫ y in (0 : ℝ)..1, torusInner F (p, y)) from rfl,
    parameterIntegral_fderiv_apply (torusInner_smooth hF) 0 1 p v]
  apply intervalIntegral.integral_congr
  intro y _
  exact parameterIntegral_fderiv_apply hF 0 1 (p, y) (v, 0)

/-- The torus average is additive on smooth fields. -/
theorem torusAverage_add {F G : (P × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (p : P) :
    torusAverage (fun q ↦ F q + G q) p = torusAverage F p + torusAverage G p := by
  have he : torusInner (fun q ↦ F q + G q) = (fun q ↦ torusInner F q + torusInner G q) := by
    funext q
    exact intervalIntegral.integral_add
      ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  unfold torusAverage
  rw [he]
  exact intervalIntegral.integral_add
    (((torusInner_smooth hF).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    (((torusInner_smooth hG).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem torusAverage_coeff_mul (a : P → ℝ) (F : (P × ℝ) × ℝ → ℝ) (p : P) :
    torusAverage (fun q ↦ a q.1.1 * F q) p = a p * torusAverage F p := by cas

/-- The torus average of a first-variable derivative of a smooth periodic field vanishes. -/
private theorem torusAverage_first_zero {F : (P × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hp : TorusPeriodic F) (p : P) :
    torusAverage (fixedPartial ((0, 0), 1) F) p = 0 := by
  have hi : ∀ y, torusInner (fixedPartial ((0, 0), 1) F) (p, y) = 0 := by
    intro y
    have hd : ∀ x, HasDerivAt (fun s ↦ F ((p, y), s))
        (fixedPartial ((0, 0), 1) F ((p, y), x)) x := by
      intro x
      exact ((hF.differentiable (by simp)) ((p, y), x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x (p, y)).prodMk (hasDerivAt_id x))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (((fixedPartial_smooth ((0, 0), 1) hF).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    have he : F ((p, y), 1) = F ((p, y), 0) := by
      simpa only [Prod.add_def, add_zero, zero_add] using hp.first ((p, y), 0)
    rw [he, sub_self] at hftc
    exact hftc
  simp only [torusAverage, hi, intervalIntegral.integral_zero]

/-- The torus average of a second-variable derivative of a smooth periodic field vanishes. -/
private theorem torusAverage_second_zero {F : (P × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hp : TorusPeriodic F) (p : P) :
    torusAverage (fixedPartial ((0, 1), 0) F) p = 0 := by
  have hd : ∀ y, HasDerivAt (fun s ↦ torusInner F (p, s))
      (torusInner (fixedPartial ((0, 1), 0) F) (p, y)) y := by
    intro y
    have hh := (((torusInner_smooth hF).differentiable (by simp))
        (p, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y p).prodMk (hasDerivAt_id y))
    have he := parameterIntegral_fderiv_apply hF 0 1 (p, y) (0, 1)
    change fderiv ℝ (torusInner F) (p, y) (0, 1) =
      torusInner (fixedPartial ((0, 1), 0) F) (p, y) at he
    rw [he] at hh
    exact hh
  have hc : IntervalIntegrable
      (fun y ↦ torusInner (fixedPartial ((0, 1), 0) F) (p, y)) volume 0 1 :=
    ((torusInner_smooth (fixedPartial_smooth ((0, 1), 0) hF)).continuous.comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y) hc
  have he : torusInner F (p, 1) = torusInner F (p, 0) := by
    apply intervalIntegral.integral_congr
    intro x _
    simpa only [Prod.add_def, add_zero, zero_add] using hp.second ((p, 0), x)
  simpa only [torusAverage, he, sub_self] using hftc

/-- A torus derivative is the combination of the two coordinate torus derivatives. -/
private theorem torusPartial_decompose (v : ℝ × ℝ) (F : (P × ℝ) × ℝ → ℝ) :
    torusPartial v F = (fun q ↦ v.1 * fixedPartial ((0, 0), 1) F q +
      v.2 * fixedPartial ((0, 1), 0) F q) := by
  funext q
  have hv : (((0 : P), v.2), v.1) =
      v.1 • (((0 : P), 0), (1 : ℝ)) + v.2 • (((0 : P), 1), (0 : ℝ)) := by norm_num
  simp only [torusPartial, fixedPartial, hv, map_add, map_smul, smul_eq_mul]

/-- The torus average of any torus derivative of a smooth periodic field vanishes. -/
theorem torusAverage_torusPartial_zero (v : ℝ × ℝ) {F : (P × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hp : TorusPeriodic F) (p : P) :
    torusAverage (torusPartial v F) p = 0 := by
  rw [torusPartial_decompose,
    torusAverage_add (contDiff_const.mul (fixedPartial_smooth _ hF))
      (contDiff_const.mul (fixedPartial_smooth _ hF))]
  rw [torusAverage_coeff_mul (fun _ ↦ v.1), torusAverage_coeff_mul (fun _ ↦ v.2),
    torusAverage_first_zero hF hp, torusAverage_second_zero hF hp]
  simp

end Torus

/-! ## The averaged chart balances and their exact weighted integrals -/

/-- The moment of the five-term combination used in the balances splits term by term. -/
theorem moment_balance_algebra (n : ℕ) (α β δ : ℝ) (f g h j k l : ℝ → ℝ)
    (hf : Integrable (fun r ↦ r ^ n * f r))
    (hg : Integrable (fun r ↦ r ^ n * g r))
    (hh : Integrable (fun r ↦ r ^ n * h r))
    (hj : Integrable (fun r ↦ r ^ n * j r))
    (hk : Integrable (fun r ↦ r ^ n * k r))
    (hl : Integrable (fun r ↦ r ^ n * l r)) :
    moment n (fun r ↦ α * f r + g r + β * h r - β * (j r + δ * k r) - l r) =
      α * moment n f + moment n g + β * moment n h -
        β * (moment n j + δ * moment n k) - moment n l := by
  have smul {u : ℝ → ℝ} (hu : Integrable (fun r ↦ r ^ n * u r)) (c : ℝ) :
      Integrable (fun r ↦ r ^ n * (c * u r)) := by
    simpa only [mul_left_comm] using hu.const_mul c
  have add {u v : ℝ → ℝ} (hu : Integrable (fun r ↦ r ^ n * u r))
      (hv : Integrable (fun r ↦ r ^ n * v r)) : Integrable (fun r ↦ r ^ n * (u r + v r)) := by
    simpa only [mul_add] using (hu.add hv : Integrable (fun r ↦ r ^ n * u r + r ^ n * v r))
  have hα := smul hf α
  have hδ := smul hk δ
  have hleft := add (add hα hg) (smul hh β)
  have hright := smul (add hj hδ) β
  have hsub : Integrable (fun r ↦ r ^ n * (α * f r + g r + β * h r - β * (j r + δ * k r))) := by
    simpa only [mul_sub] using (hleft.sub hright : Integrable (fun r ↦
      r ^ n * (α * f r + g r + β * h r) - r ^ n * (β * (j r + δ * k r))))
  rw [moment_sub n hsub hl, moment_sub n hleft hright, moment_add n (add hα hg) (smul hh β),
    moment_add n hα hg, moment_const_mul, moment_const_mul, moment_const_mul,
    moment_add n hj hδ, moment_const_mul]

section Shell

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint smoothness and a common compact radial shell are input
conditions on the fields. The parameter space is arbitrary, so the same shell
controls both the two slow coordinates and the full state parameter family. -/
structure SmoothShell (a b : ℝ) (F : ℝ × P → ℝ) : Prop where
  /-- The field is smooth jointly in the radial and parameter variables. -/
  smooth : ContDiff ℝ ∞ F
  /-- The field vanishes outside the common radial shell. -/
  supported : RadialAlias.RadiallySupported a b F

/-- The parameter partial of a field in a smooth shell is in the same shell. -/
theorem SmoothShell.partial {a b : ℝ} {F : ℝ × P → ℝ} (hF : SmoothShell a b F)
    (v : P) : SmoothShell a b (parameterPartial v F) :=
  ⟨parameterPartial_smooth v hF.smooth, parameterPartial_supported v hF.supported⟩

/-- Each slice `r ↦ F (r, p)` of a field in a smooth shell is smooth. -/
theorem SmoothShell.slice_smooth {a b : ℝ} {F : ℝ × P → ℝ} (hF : SmoothShell a b F)
    (p : P) : ContDiff ℝ ∞ (fun r ↦ F (r, p)) :=
  hF.smooth.prod_left_slice p

/-- Each slice `r ↦ F (r, p)` of a field in a smooth shell has compact support. -/
theorem SmoothShell.slice_compact {a b : ℝ} {F : ℝ × P → ℝ} (hF : SmoothShell a b F)
    (p : P) : HasCompactSupport (fun r ↦ F (r, p)) :=
  radial_slice_compact hF.supported p

/-- For a field in a smooth shell, `r ↦ r ^ n * F (r, p)` is integrable at every parameter `p`. -/
theorem SmoothShell.weighted_integrable {a b : ℝ} {F : ℝ × P → ℝ}
    (hF : SmoothShell a b F) (n : ℕ) (p : P) : Integrable (fun r ↦ r ^ n * F (r, p)) :=
  IntegratedMeanBalances.weighted_integrable (hF.slice_smooth p).continuous (hF.slice_compact p) n

end Shell

/-! ## The pressure primitive (8.12), without a supplied derivative identity -/

section PressurePrimitive

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Exact moment of the constructed compact pressure, including its normalized
mean correction. The derivative used in the proof is a theorem of the
physical transport integral, not an assumption here. -/
theorem constructed_pressure_moment {d a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : ℝ × ℝ)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (hper : PressureStream.TorusPeriodicLift f)
    (s : S) :
    moment 1 (fun r ↦ PressureStream.torusAverage
      (PressureStream.meanPressure d a b M hab v f) (r, s)) =
      -(1 / 2 : ℝ) * moment 2 (fun r ↦ PressureStream.torusAverage f (r, s)) +
        (moment 2 (PressureStream.rho a b hab) / 2) * PressureStream.pressureMass f s := by
  exact pressure_moment_reconstructed (PressureStream.pressureMass f s)
    (PressureStream.torusAverage_slice_contDiff
      (PressureStream.meanPressure_contDiff ha hab hd v hf hs) s)
    (PressureStream.torusAverage_slice_hasCompactSupport
      (PressureStream.meanPressure_supported ha hab hd v hf hs) s)
    (PressureStream.torusAverage_slice_contDiff hf s).continuous
    (PressureStream.torusAverage_slice_hasCompactSupport hs s)
    (fun r ↦ (PressureStream.meanPressure_bar_hasDerivAt ha hab hd v hf hs hper s r).deriv)

end PressurePrimitive

end NavierStokes.IntegratedMeanBalances
