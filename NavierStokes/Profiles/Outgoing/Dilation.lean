/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Profiles.Moments.ReleaseMoments

public import NavierStokes.Profiles.Outgoing.Profile
public import NavierStokes.Profiles.Terminal.Compensation
import CAS.CEGA
public import NavierStokes.Profiles.Heat.Tail.Edit

/-!
# Radial dilation of the constructed outgoing profile

The entrance radius `X_R` rescales the radial variable of the reference profile of Proposition A.4:
every field at `X` is the reference field at `X / X_R`. The moment laws of (A.8) survive by a
change of variables: `M` and `S(∞)` scale by `X_R`, `J` and the renormalized angular moment by
`X_R^{3/2}`, and the axis pressure datum is unchanged. The stage boundaries divided by `X_R` are
therefore independent of `X_R`. The final sections locate the terminal switch radius `X_K` of
Proposition A.7 and the second reserved patch `(1, e^5)` in `x = X / X_patch` on which the
compensating bumps act.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition A.4: the identities (A.8) and the stage boundaries, which scale with `X_R`.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open NavierStokes.OutgoingProfile NavierStokes.OutgoingTail

namespace NavierStokes.OutgoingDilation

/-- Multiplication by `R > 0` maps `(0, X/R]` onto `(0, X]`. -/
private theorem image_mul_Ioc (R X : ℝ) (hR : 0 < R) :
    (fun x : ℝ ↦ R * x) '' Ioc 0 (X / R) = Ioc 0 X := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mul_pos hR hu.1, by simpa only [mul_comm] using (le_div_iff₀ hR).mp hu.2⟩
  · intro hx
    refine ⟨x / R, ⟨div_pos hx.1 hR, (div_le_div_iff_of_pos_right hR).mpr hx.2⟩, ?_⟩
    exact mul_div_cancel₀ x hR.ne'

/-- Change of variables `∫_{(0,X]} f(x/R) dx = R ∫_{(0,X/R]} f`. -/
theorem integral_dilate_Ioc (f : ℝ → ℝ) (R X : ℝ) (hR : 0 < R) :
    (∫ x in Ioc 0 X, f (x / R)) = R * ∫ x in Ioc 0 (X / R), f x := by
  rw [← image_mul_Ioc R X hR]
  have hd : ∀ x ∈ Ioc 0 (X / R), HasDerivWithinAt (fun x : ℝ ↦ R * x) R (Ioc 0 (X / R)) x :=
    fun _ _ ↦ by cas
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hR.ne' h)]
  simp only [abs_of_pos hR, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne', integral_const_mul]

/-- Integrability transfers under the dilation on `(0, X]`. -/
theorem integrable_dilate_Ioc (f : ℝ → ℝ) (R X : ℝ) (hR : 0 < R)
    (hf : IntegrableOn f (Ioc 0 (X / R))) :
    IntegrableOn (fun x ↦ f (x / R)) (Ioc 0 X) := by
  rw [← image_mul_Ioc R X hR]
  have hd : ∀ x ∈ Ioc 0 (X / R), HasDerivWithinAt (fun x : ℝ ↦ R * x) R (Ioc 0 (X / R)) x :=
    fun _ _ ↦ by cas
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hR.ne' h) _).mpr
  simpa only [IntegrableOn, abs_of_pos hR, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne'] using
      hf.const_mul R

/-- Change of variables `∫_{x > X} f(x/R) dx = R ∫_{x > X/R} f`. -/
theorem integral_dilate_Ioi (f : ℝ → ℝ) (R X : ℝ) (hR : 0 < R) :
    (∫ x in Ioi X, f (x / R)) = R * ∫ x in Ioi (X / R), f x := by
  simpa only [div_eq_mul_inv, inv_inv, smul_eq_mul] using
    integral_comp_mul_right_Ioi f X (inv_pos.mpr hR)

/-- Integrability on `(X, ∞)` is invariant under the dilation. -/
private theorem integrable_dilate_Ioi_iff (f : ℝ → ℝ) (R X : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x ↦ f (x / R)) (Ioi X) ↔ IntegrableOn f (Ioi (X / R)) := by
  simpa only [div_eq_mul_inv] using integrableOn_Ioi_comp_mul_right_iff f X (inv_pos.mpr hR)

/-- Integrability on `(0, ∞)` survives the dilation. -/
private theorem integrable_dilate_Ioi_zero (f : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (hf : IntegrableOn f (Ioi 0)) : IntegrableOn (fun x ↦ f (x / R)) (Ioi 0) :=
  (integrable_dilate_Ioi_iff f R 0 hR).mpr (by simpa only [zero_div] using hf)

/-- A vanishing integral over `(0, ∞)` still vanishes after the dilation. -/
private theorem integral_dilate_Ioi_zero (f : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (hf : (∫ x in Ioi 0, f x) = 0) : (∫ x in Ioi 0, f (x / R)) = 0 := by
  rw [integral_dilate_Ioi f R 0 hR, zero_div, hf, mul_zero]

/-- The dilated swirl profile `E(X/X_R, η)`. -/
@[expose] def E (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := F.E (p.1 / XR, p.2)
/-- The dilated axial profile `U(X/X_R, η)`. -/
@[expose] def U (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := F.U (p.1 / XR, p.2)
/-- The dilated angular momentum `√(2X) E`. -/
@[expose] def H (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (2 * p.1) * E F XR p
/-- The dilated pressure `Π(X/X_R, η)`. -/
@[expose] def Pi (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := F.Pi (p.1 / XR, p.2)

/-- The dilated exterior power law. -/
def powerE (F : Profile) (XR X : ℝ) : ℝ := F.powerE (X / XR)
/-- The dilated angular power law `√(2X) E_pow`. -/
@[expose] def powerH (F : Profile) (XR X : ℝ) : ℝ := Real.sqrt (2 * X) * powerE F XR X

/-- The dilated energy density `U^2 - E^2/2`. -/
@[expose]
def energyDensity (F : Profile) (XR eta X : ℝ) : ℝ := U F XR (X, eta) ^ 2 - E F XR (X, eta) ^ 2 / 2
/-- The dilated pressure kernel `E^2 / X`. -/
@[expose] def canonicalKernel (F : Profile) (XR eta X : ℝ) : ℝ := E F XR (X, eta) ^ 2 / X

/-- The dilated history `M`. -/
@[expose] def M (F : Profile) (XR eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, U F XR (u, eta)
/-- The dilated history `J`. -/
@[expose]
def J (F : Profile) (XR eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, H F XR (u, eta) * U F XR (u, eta)
/-- The dilated total energy `S(∞)`. -/
@[expose] def totalS (F : Profile) (XR eta : ℝ) : ℝ := ∫ u in Ioi 0, energyDensity F XR eta u
/-- The dilated renormalized angular moment `∫ (H - H_pow) dX`. -/
@[expose]
def renormalizedI (F : Profile) (XR eta : ℝ) : ℝ := ∫ u in Ioi 0, H F XR (u, eta) - powerH F XR u
/-- The dilated axis pressure datum `-(1/2) ∫ E^2/X dX`. -/
@[expose] def axisDatum (F : Profile) (XR eta : ℝ) : ℝ :=
    -(1 / 2 : ℝ) * ∫ u in Ioi 0, canonicalKernel F XR eta u

/-- `H` scales by `√X_R`. -/
private theorem H_scaling (F : Profile) (XR : ℝ) (hXR : 0 < XR) (p : ℝ × ℝ) :
    H F XR p = Real.sqrt XR * F.H (p.1 / XR, p.2) := by
  unfold H E Profile.H
  rw [← mul_assoc, ← Real.sqrt_mul hXR.le]
  congr 2
  field_simp

/-- `H_pow` scales by `√X_R`. -/
private theorem powerH_scaling (F : Profile) (XR X : ℝ) (hXR : 0 < XR) :
    powerH F XR X = Real.sqrt XR * F.powerH (X / XR) := by
  unfold powerH powerE Profile.powerH
  rw [← mul_assoc, ← Real.sqrt_mul hXR.le]
  congr 2
  field_simp

/-- The pressure kernel scales by `1 / X_R`. -/
private theorem canonicalKernel_scaling (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR) :
    canonicalKernel F XR eta X = XR⁻¹ * F.canonicalKernel eta (X / XR) := by
  unfold canonicalKernel E Profile.canonicalKernel
  by_cases hX : X = 0
  · simp [hX]
  · field_simp

/-- The dilated swirl profile is positive. -/
theorem E_pos (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : 0 < E F XR p := F.E_pos _

/-- The dilation `(X, η) ↦ (X/X_R, η)` is smooth. -/
private theorem dilation_contDiffOn (XR : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 / XR, p.2)) domain :=
  (contDiff_fst.div_const XR).contDiffOn.prodMk contDiffOn_snd

/-- The dilation maps `X > 0` to itself for `X_R > 0`. -/
private theorem dilation_mapsTo (XR : ℝ) (hXR : 0 < XR) :
    MapsTo (fun p : ℝ × ℝ ↦ (p.1 / XR, p.2)) domain domain :=
  fun _ hp ↦ ⟨div_pos hp.1 hXR, mem_univ _⟩

/-- The dilated `E` is smooth on `X > 0`. -/
theorem E_contDiffOn (F : Profile) (XR : ℝ) (hXR : 0 < XR) : ContDiffOn ℝ ∞ (E F XR) domain :=
  F.E_contDiffOn.comp (dilation_contDiffOn XR) (dilation_mapsTo XR hXR)

/-- The dilated `U` is smooth on `X > 0`. -/
theorem U_contDiffOn (F : Profile) (XR : ℝ) (hXR : 0 < XR) : ContDiffOn ℝ ∞ (U F XR) domain :=
  F.U_contDiffOn.comp (dilation_contDiffOn XR) (dilation_mapsTo XR hXR)

/-- The dilated `Π` is smooth on `X > 0`. -/
theorem Pi_contDiffOn (F : Profile) (XR : ℝ) (hXR : 0 < XR) : ContDiffOn ℝ ∞ (Pi F XR) domain :=
  F.Pi_contDiffOn.comp (dilation_contDiffOn XR) (dilation_mapsTo XR hXR)

/-- The dilated `U` is integrable on `X > 0`. -/
theorem mass_integrable (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) :
    IntegrableOn (fun X ↦ U F XR (X, eta)) (Ioi 0) :=
  integrable_dilate_Ioi_zero (fun X ↦ F.U (X, eta)) XR hXR (F.mass_integrable eta)

/-- The dilated `H U` is integrable on `X > 0`. -/
theorem angular_integrable (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) :
    IntegrableOn (fun X ↦ H F XR (X, eta) * U F XR (X, eta)) (Ioi 0) := by
  have hi := integrable_dilate_Ioi_zero (fun X ↦ F.H (X, eta) * F.U (X, eta)) XR hXR
    (F.angular_integrable eta)
  simpa only [IntegrableOn, H_scaling F XR hXR, U, mul_assoc] using hi.const_mul (Real.sqrt XR)

/-- The dilated energy density is integrable on `X > 0`. -/
theorem energy_integrable (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) :
    IntegrableOn (energyDensity F XR eta) (Ioi 0) :=
  integrable_dilate_Ioi_zero (F.energyDensity eta) XR hXR (F.energy_integrable eta)

/-- The dilated `H - H_pow` is integrable on `X > 0`. -/
theorem renormalized_integrable (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) :
    IntegrableOn (fun X ↦ H F XR (X, eta) - powerH F XR X) (Ioi 0) := by
  have hi := integrable_dilate_Ioi_zero (fun X ↦ F.H (X, eta) - F.powerH X) XR hXR
    (F.renormalized_integrable eta)
  simpa only [IntegrableOn, H_scaling F XR hXR, powerH_scaling F XR _ hXR, mul_sub] using
      hi.const_mul (Real.sqrt XR)

/-- The dilated `H` is integrable on `(0, X]`. -/
theorem I_integrable (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR) (hX : 0 < X) :
    IntegrableOn (fun u ↦ H F XR (u, eta)) (Ioc 0 X) := by
  have hr := ReleaseMoments.ResetWitness.radial_history_integrable F.reset eta
    (le_max_left (0 : ℝ) (Real.log (X / XR)))
  have hi := integrable_dilate_Ioc (fun u ↦ F.H (u, eta)) XR X hXR <| hr.mono_set fun u hu ↦
    ⟨hu.1, hu.2.trans <| by
      conv_lhs => rw [← Real.exp_log (div_pos hX hXR)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)⟩
  simpa only [IntegrableOn, H_scaling F XR hXR] using hi.const_mul (Real.sqrt XR)

/-- `M(∞) = 0` after dilation. -/
theorem mass_total_zero (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) :
    (∫ X in Ioi 0, U F XR (X, eta)) = 0 :=
  integral_dilate_Ioi_zero (fun X ↦ F.U (X, eta)) XR hXR (F.mass_integral_zero eta)

/-- `J(∞) = 0` after dilation. -/
theorem angular_total_zero (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) :
    (∫ X in Ioi 0, H F XR (X, eta) * U F XR (X, eta)) = 0 := by
  simp_rw [H_scaling F XR hXR, U, mul_assoc]
  rw [integral_const_mul, integral_dilate_Ioi_zero (fun X ↦ F.H (X, eta) * F.U (X, eta)) XR hXR
    (F.angular_integral_zero eta), mul_zero]

/-- The renormalized angular moment vanishes after dilation. -/
theorem renormalized_zero (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) : renormalizedI F XR eta =
    0 := by
  unfold renormalizedI
  simp_rw [H_scaling F XR hXR, powerH_scaling F XR _ hXR, ← mul_sub]
  rw [integral_const_mul, integral_dilate_Ioi_zero (fun u ↦ F.H (u, eta) - F.powerH u) XR hXR
    (F.renormalized_angular_moment eta), mul_zero]

/-- `S(∞) = 0` after dilation, for `η^2 ≤ 1`. -/
theorem energy_zero {F : Profile} (hF : EnergyBalanced F)
    (XR eta : ℝ) (hXR : 0 < XR) (heta : eta ^ 2 ≤ 1) : totalS F XR eta = 0 :=
  integral_dilate_Ioi_zero (F.energyDensity eta) XR hXR (hF eta heta)

/-- The future pressure integral of the dilated kernel is that of the reference kernel from
`X / X_R`. -/
private theorem canonicalKernel_integral (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR) :
    (∫ u in Ioi X, canonicalKernel F XR eta u) = ∫ u in Ioi (X / XR), F.canonicalKernel eta u := by
  simp_rw [canonicalKernel_scaling F XR eta _ hXR]
  rw [integral_const_mul, integral_dilate_Ioi (F.canonicalKernel eta) XR X hXR]
  field_simp

/-- The dilated pressure kernel is integrable on `X > 0`. -/
theorem canonicalKernel_integrable (F : Profile) (XR eta : ℝ) (hXR : 0 < XR) :
    IntegrableOn (canonicalKernel F XR eta) (Ioi 0) := by
  have hi := integrable_dilate_Ioi_zero (F.canonicalKernel eta) XR hXR
    (F.canonicalKernel_integrable eta)
  have he : canonicalKernel F XR eta = fun X ↦ XR⁻¹ * F.canonicalKernel eta (X / XR) :=
    funext (fun X ↦ canonicalKernel_scaling F XR eta X hXR)
  rw [he]
  exact hi.const_mul XR⁻¹

/-- `Π(X, η) = -(1/2) ∫_X^∞ E^2/u du` after dilation. -/
theorem Pi_canonical (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR) (hX : 0 < X) :
    Pi F XR (X, eta) = -(1 / 2 : ℝ) * ∫ u in Ioi X, E F XR (u, eta) ^ 2 / u := by
  change F.Pi (X / XR, eta) = -(1 / 2 : ℝ) * ∫ u in Ioi X, canonicalKernel F XR eta u
  rw [canonicalKernel_integral F XR eta X hXR, F.Pi_canonical eta (div_pos hX hXR)]
  rfl

/-- The axis pressure datum does not change under dilation. -/
theorem axisDatum_unchanged (F : Profile) (XR : ℝ) (hXR : 0 < XR) : axisDatum F XR =
    F.axisDatum := by
  funext eta
  rw [axisDatum, canonicalKernel_integral F XR eta 0 hXR, zero_div, ← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn]
  simp_rw [F.canonicalKernel_comp_exp]
  rw [setIntegral_univ]
  rfl

/-- The logarithmic clock `log (X / X_R)`. -/
@[expose] def clock (XR X : ℝ) : ℝ := Real.log (X / XR)
/-- The radius `X_R e^y` at clock `y`. -/
@[expose] def radius (XR y : ℝ) : ℝ := XR * Real.exp y

/-- The radius at every clock is positive. -/
theorem radius_pos (XR y : ℝ) (hXR : 0 < XR) : 0 < radius XR y := mul_pos hXR (Real.exp_pos y)

/-- The clock of the radius at `y` is `y`. -/
theorem clock_radius (XR y : ℝ) (hXR : 0 < XR) : clock XR (radius XR y) = y := by cas

/-- The clock at `X` is `y` plus the logarithm of `X` over the radius at `y`. -/
theorem clock_center (XR X y : ℝ) (hXR : 0 < XR) (hX : 0 < X) :
    y + Real.log (X / radius XR y) = clock XR X := by cas

/-- The clock of `x` times the radius at `y` is `y + log x`. -/
private theorem clock_radius_mul (XR y x : ℝ) (hXR : 0 < XR) (hx : 0 < x) :
    clock XR (radius XR y * x) = y + Real.log x := by cas

/-- The radius at `y` is at most `X` exactly when `y` is at most the clock of `X`. -/
theorem radius_le_iff (XR X y : ℝ) (hXR : 0 < XR) (hX : 0 < X) :
    radius XR y ≤ X ↔ y ≤ clock XR X := by
  rw [clock, Real.le_log_iff_exp_le (div_pos hX hXR), le_div_iff₀ hXR]
  simp only [radius, mul_comm]

/-- The strict form of `radius_le_iff`. -/
theorem radius_lt_iff (XR X y : ℝ) (hXR : 0 < XR) (hX : 0 < X) :
    radius XR y < X ↔ y < clock XR X := by
  rw [clock, Real.lt_log_iff_exp_lt (div_pos hX hXR), lt_div_iff₀ hXR]
  simp only [radius, mul_comm]

/-- The radius at the pulse endpoint. -/
@[expose] def pulseEndRadius (F : Profile) (XR : ℝ) : ℝ := radius XR F.data.core.endpoint
/-- The switch radius `X_K`, at the switch start of the heat edit. -/
@[expose] def switchRadius (F : Profile) (XR : ℝ) : ℝ := radius XR (HeatTailEdit.switchStart F.data)
/-- The carrier amplitude `e_K` of the heat edit. -/
@[expose] def carrierAmplitude (F : Profile) : ℝ := HeatTailEdit.outgoingAmplitude F.data

/-- `X_K = X_R exp (tailStart + 1/5)`. -/
theorem switchRadius_eq (F : Profile) (XR : ℝ) :
    switchRadius F XR = XR * Real.exp (tailStart F.data + 1 / 5) := by rfl

/-- The switch radius is positive. -/
theorem switchRadius_pos (F : Profile) (XR : ℝ) (hXR : 0 < XR) : 0 < switchRadius F XR :=
  radius_pos XR _ hXR

/-- After the pulse endpoint radius `U = M = J = 0`. -/
theorem after_pulse (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR) (hX : 0 < X)
    (hfar : pulseEndRadius F XR ≤ X) :
    U F XR (X, eta) = 0 ∧ M F XR eta X = 0 ∧ J F XR eta X = 0 := by
  have hy := (radius_le_iff XR X F.data.core.endpoint hXR hX).mp hfar
  obtain ⟨hm, hj⟩ := F.moments_after eta (div_pos hX hXR) hy
  refine ⟨F.U_after eta hy, ?_, ?_⟩
  · have h : M F XR eta X = XR * F.M eta (X / XR) :=
      integral_dilate_Ioc (fun u ↦ F.U (u, eta)) XR X hXR
    rw [h, hm, mul_zero]
  · unfold J
    simp_rw [H_scaling F XR hXR, U, mul_assoc]
    rw [integral_const_mul, integral_dilate_Ioc (fun u ↦ F.H (u, eta) * F.U (u, eta)) XR X hXR]
    change Real.sqrt XR * (XR * F.J eta (X / XR)) = 0
    rw [hj, mul_zero, mul_zero]

/-- The dilated power law is `c X_R^{1/2+h} X^{-1/2-h}` with `c` the power constant. -/
theorem powerE_coefficient (F : Profile) (XR X : ℝ) (hXR : 0 < XR) (hX : 0 < X) :
    powerE F XR X =
        (powerConstant F.data * XR ^ (1 / 2 + F.data.h)) * X ^ (-(1 / 2 + F.data.h)) := by
  rw [powerE, Profile.powerE, Real.div_rpow hX.le hXR.le, Real.rpow_neg hXR.le, div_inv_eq_mul]
  ring

/-- Past `X_K` the dilated profile is the outgoing profile of the heat edit centered at `X_K`. -/
theorem E_eq_clean_switch_profile (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR)
    (hX : switchRadius F XR ≤ X) :
    E F XR (X, eta) = HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta X := by
  have hp : 0 < X := (switchRadius_pos F XR hXR).trans_le hX
  have hy := (radius_le_iff XR X (HeatTailEdit.switchStart F.data) hXR hp).mp hX
  have hrel : F.data.releaseStart ≤ clock XR X := by
    have ht := tailStart_gt_release F.data
    dsimp only [HeatTailEdit.switchStart] at hy
    linarith
  have hout : clock XR X ∉ Ioo (F.data.releaseStart - 4) F.data.releaseStart := by grind
  change UniformAngularReset.correctedAngular F.data F.reset.coefficients (clock XR X, eta) =
    finalAngular F.data (HeatTailEdit.switchStart F.data + Real.log (X / switchRadius F XR), eta)
  rw [UniformAngularReset.correctedAngular_unchanged F.data F.reset.coefficients eta hout]
  rw [switchRadius, clock_center XR X (HeatTailEdit.switchStart F.data) hXR hp]

/-! ## The second reserved shaped-wait patch -/

/-- The clock `pulseStart - 20` where the second reserved patch starts. -/
@[expose] def patchClock (F : Profile) : ℝ := F.data.core.pulseStart - 20
/-- The radius `X_*` where the second reserved patch starts. -/
@[expose] def patchRadius (F : Profile) (XR : ℝ) : ℝ := radius XR (patchClock F)
/-- The ratio `X_* / X_K` of the patch radius to the switch radius, independent of `X_R`. -/
def patchRatio (F : Profile) : ℝ := Real.exp (patchClock F - HeatTailEdit.switchStart F.data)
/-- The amplitude `e_*` of the unmodified profile at the patch start. -/
def patchAmplitude (F : Profile) : ℝ :=
  OutgoingSchedule.radialAmplitude F.data.core.P F.data.core.dropLength F.data.core.lam
      (patchClock F)
/-- The shaped patch amplitude `e_* f(η)`. -/
@[expose] def shapedPatchAmplitude (F : Profile) (eta : ℝ) : ℝ :=
    patchAmplitude F * OutgoingSchedule.shape eta

/-- In the coordinate `x = X / X_*`, the second reserved patch is the fixed interval `(1, e^5)`. -/
@[expose] def compensationPatch : Core.PositiveInterval where
  left := 1
  right := Real.exp 5
  left_pos := by norm_num
  ordered := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0 : ℝ) < 5 by norm_num)

/-- The patch starts after the hold start. -/
theorem patchClock_after_hold (F : Profile) : F.data.core.holdStart < patchClock F := by
  dsimp only [patchClock, OutgoingSchedule.Parameters.pulseStart]
  linarith [F.data.core.wait_gt]

/-- The patch ends before the pulse starts. -/
private theorem patchClock_end_before_pulse (F : Profile) :
    patchClock F + 5 < F.data.core.pulseStart := by
  cas

/-- The patch radius is positive. -/
theorem patchRadius_pos (F : Profile) (XR : ℝ) (hXR : 0 < XR) : 0 < patchRadius F XR :=
  radius_pos XR _ hXR

/-- The shaped patch amplitude is positive. -/
theorem shapedPatchAmplitude_pos (F : Profile) (eta : ℝ) : 0 < shapedPatchAmplitude F eta :=
  mul_pos (mul_pos F.data.core.P_pos (Real.exp_pos _)) (OutgoingSchedule.shape_pos eta)

/-- The shaped patch amplitude is smooth. -/
theorem shapedPatchAmplitude_contDiff (F : Profile) : ContDiff ℝ ∞ (shapedPatchAmplitude F) :=
  contDiff_const.mul OutgoingSchedule.shape_contDiff

/-- The patch ratio is positive. -/
theorem patchRatio_pos (F : Profile) : 0 < patchRatio F := Real.exp_pos _

/-- `X_* = (X_* / X_K) X_K`. -/
theorem patchRadius_eq_ratio (F : Profile) (XR : ℝ) :
    patchRadius F XR = patchRatio F * switchRadius F XR := by cas

/-- The patch ends before the switch radius. -/
theorem patch_before_switch (F : Profile) (XR : ℝ) (hXR : 0 < XR) :
    patchRadius F XR * compensationPatch.right < switchRadius F XR := by
  have hs : patchRatio F * compensationPatch.right < 1 := by
    change Real.exp (patchClock F - HeatTailEdit.switchStart F.data) * Real.exp 5 < 1
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    have hp : F.data.core.pulseStart < F.data.core.endpoint := by
      dsimp only [OutgoingSchedule.Parameters.endpoint]
      linarith [F.data.core.pulseLength_pos]
    have hf := flattenEnd_gt_core F.data
    have hr := releaseStart_gt_flattenEnd F.data
    have ht := tailStart_gt_release F.data
    have hh := patchClock_end_before_pulse F
    dsimp only [HeatTailEdit.switchStart]
    linarith
  calc
    _ = (patchRatio F * compensationPatch.right) * switchRadius F XR := by cas
    _ < _ := by simpa only [one_mul] using
      mul_lt_mul_of_pos_right hs (switchRadius_pos F XR hXR)

/-- On the patch `0 < x`, `0 ≤ log x ≤ 5`. -/
private theorem patch_log_bounds {x : ℝ}
    (hx : x ∈ Icc compensationPatch.left compensationPatch.right) :
    0 < x ∧ 0 ≤ Real.log x ∧ Real.log x ≤ 5 := by
  have hp : 0 < x := compensationPatch.left_pos.trans_le hx.1
  exact ⟨hp, Real.log_nonneg hx.1, (Real.log_le_iff_le_exp hp).mpr hx.2⟩

/-- On the patch the dilated profile is the clean power profile of the compensation step. -/
theorem patch_model (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR)
    (hX : X / patchRadius F XR ∈ Icc compensationPatch.left compensationPatch.right) :
    E F XR (X, eta) = TerminalCompensation.cleanProfile F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) X := by
  have he : ∀ x ∈ Icc compensationPatch.left compensationPatch.right,
      E F XR (patchRadius F XR * x, eta) =
        shapedPatchAmplitude F eta * x ^ (-(1 / 2 + F.data.core.lam)) := by
    intro x hx
    obtain ⟨hp, hlo, hhi⟩ := patch_log_bounds hx
    have hcore : patchClock F + Real.log x ≤ F.data.core.endpoint := by
      have hb := patchClock_end_before_pulse F
      dsimp only [OutgoingSchedule.Parameters.endpoint]
      linarith [F.data.core.pulseLength_pos]
    change F.logE (clock XR (patchRadius F XR * x), eta) = _
    rw [patchRadius, clock_radius_mul XR (patchClock F) x hXR hp, F.logE_before eta hcore,
      OutgoingSchedule.angular]
    rw [OutgoingSchedule.radialAmplitude_hold (P := F.data.core.P) F.data.core.dropLength_pos.le
      (show F.data.core.dropLength + 2 ≤ patchClock F from (patchClock_after_hold F).le)
      (show patchClock F ≤ patchClock F + Real.log x by linarith)]
    have he : patchClock F + Real.log x - patchClock F = Real.log x := by ring
    rw [he, Real.rpow_def_of_pos hp]
    have hex : Real.exp (-(1 / 2 + F.data.core.lam) * Real.log x) =
        Real.exp (Real.log x * -(1 / 2 + F.data.core.lam)) := by congr 1; ring
    rw [hex]
    unfold shapedPatchAmplitude patchAmplitude
    ring
  have he := he _ hX
  rw [mul_div_cancel₀ X (patchRadius_pos F XR hXR).ne'] at he
  rw [he]
  unfold TerminalCompensation.cleanProfile TerminalCompensation.baseProfile
      TerminalCompensation.slope
  congr 2
  ring

/-- The compensating bumps vanish past `X_K`. -/
theorem correction_zero_after_switch (F : Profile) (XR X : ℝ) (hXR : 0 < XR)
    (c : TerminalCompensation.Coeff) (hX : switchRadius F XR ≤ X) :
    SeparatedBumps.correction compensationPatch c (X / patchRadius F XR) = 0 := by
  by_contra hn
  have hs := SeparatedBumps.correction_support compensationPatch c hn
  have he : X ≤ patchRadius F XR * compensationPatch.right := by
    simpa only [mul_comm] using (div_le_iff₀ (patchRadius_pos F XR hXR)).mp hs.2
  exact (not_lt_of_ge hX) (he.trans_lt (patch_before_switch F XR hXR))

/-- Any additive correction on the patch leaves `E U` unchanged, since `U = 0` there. -/
theorem correction_times_U_zero (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR)
    (c : TerminalCompensation.Coeff) :
    SeparatedBumps.correction compensationPatch c (X / patchRadius F XR) * U F XR (X, eta) = 0 := by
  by_cases hn : SeparatedBumps.correction compensationPatch c (X / patchRadius F XR) = 0
  · rw [hn, zero_mul]
  · have hs := SeparatedBumps.correction_support compensationPatch c hn
    have hu : ∀ x ∈ Icc compensationPatch.left compensationPatch.right,
        U F XR (patchRadius F XR * x, eta) = 0 := by
      intro x hx
      obtain ⟨hp, hlo, hhi⟩ := patch_log_bounds hx
      change OutgoingSchedule.axial F.data.core F.amp (clock XR (patchRadius F XR * x), eta) = 0
      rw [patchRadius, clock_radius_mul XR (patchClock F) x hXR hp]
      apply OutgoingSchedule.axial_shaped_wait
      · linarith [patchClock_after_hold F]
      · linarith [patchClock_end_before_pulse F]
    have hu := hu _ hs
    rw [mul_div_cancel₀ X (patchRadius_pos F XR hXR).ne'] at hu
    rw [hu, mul_zero]

end NavierStokes.OutgoingDilation
