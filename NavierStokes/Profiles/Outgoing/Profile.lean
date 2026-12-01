/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import NavierStokes.Profiles.Pulse.CorrectedPulseAmplitude
import NavierStokes.Profiles.Moments.ReleaseMoments
public import NavierStokes.Profiles.Outgoing.Schedule.Pressure
import PDE.Analysis.Integration.Primitive.Parametric
import CAS.CEGA

/-!
# A single outgoing profile before the heat-tail edit

The reference profile of Proposition A.4 is one `Profile`: a tail schedule together with one
scheduled angular-reset witness. The axial amplitude `Amp` is the corrected energy root of (A.19)
for that same witness, so every field refers to one reset. The fields `E, U, H = √(2X) E` are
defined in logarithmic radius and pulled back to `X > 0`, and the histories `M, J, S(∞)` and the
pressure `Π` of (4.15) are integrals of these fields. The moment identities (A.8) hold:
`M(∞) = J(∞) = S(∞) = 0` and the renormalized angular moment `∫ (H - H_pow) dX = 0`.
`EnergyBalanced` is the property `S(∞) = 0` on the physical band, the one used downstream.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition A.4: the profile of Section A.2 with the moment identities (A.8), the amplitude from
  (A.19).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.UniformAngularReset

namespace NavierStokes.OutgoingProfile

/-- The reference outgoing profile: a tail schedule and one angular-reset witness, which fixes both
the angular profile and the corrected energy root. -/
structure Profile where
  /-- The tail schedule. -/
  data : TailData
  /-- The constant `K` of the reset bounds `‖c‖, ‖∂_η c‖ ≤ K λ²⁸`. -/
  coefficientBound : ℝ
  /-- The angular-reset witness. -/
  reset : ResetWitness data coefficientBound

namespace Profile

/-- The axial amplitude `Amp(η)`, the corrected energy root of (A.19). -/
@[expose] def amp (F : Profile) : ℝ → ℝ :=
  CorrectedPulseAmplitude.amplitude F.data F.reset.coefficients

/-- The swirl profile `E` in logarithmic radius `y = log X`. -/
@[expose] def logE (F : Profile) : ℝ × ℝ → ℝ :=
  correctedAngular F.data F.reset.coefficients

/-- The axial profile `U` in logarithmic radius, with the axial pulse of amplitude `Amp`. -/
@[expose] def logU (F : Profile) : ℝ × ℝ → ℝ := axial F.data.core F.amp

/-- The swirl profile `E` at `(X, η)`. -/
@[expose] def E (F : Profile) (p : ℝ × ℝ) : ℝ := F.logE (Real.log p.1, p.2)

/-- The axial profile `U` at `(X, η)`. -/
@[expose] def U (F : Profile) (p : ℝ × ℝ) : ℝ := F.logU (Real.log p.1, p.2)

/-- The angular-momentum profile `H = √(2X) E`. -/
@[expose] def H (F : Profile) (p : ℝ × ℝ) : ℝ := Real.sqrt (2 * p.1) * F.E p

/-- The exterior power law `E_pow = e X^{-1/2-h}`. -/
@[expose] def powerE (F : Profile) (X : ℝ) : ℝ :=
  powerConstant F.data * X ^ (-(1 / 2 + F.data.h))

/-- The angular power law `H_pow = √(2X) E_pow`. -/
@[expose] def powerH (F : Profile) (X : ℝ) : ℝ := Real.sqrt (2 * X) * F.powerE X

/-- The integrand of `M` in logarithmic radius, `e^y U`. -/
def massWeight (F : Profile) (eta y : ℝ) : ℝ := Real.exp y * F.logU (y, eta)

/-- The integrand of `J` in logarithmic radius, `√2 e^{3y/2} E U`. -/
def angularWeight (F : Profile) (eta y : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (3 * y / 2) * F.logE (y, eta) * F.logU (y, eta)

/-- The history `M = ∫_0^X U du` of (4.15). -/
@[expose] def M (F : Profile) (eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, F.U (u, eta)

/-- The history `J = ∫_0^X H U du` of (4.15). -/
@[expose] def J (F : Profile) (eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, F.H (u, eta) * F.U (u, eta)

/-- The energy density `U^2 - E^2/2`, whose history is `S` of (4.15). -/
@[expose] def energyDensity (F : Profile) (eta X : ℝ) : ℝ :=
  F.U (X, eta) ^ 2 - F.E (X, eta) ^ 2 / 2

/-- The total energy `S(∞)`. -/
@[expose] def totalS (F : Profile) (eta : ℝ) : ℝ := ∫ X in Ioi 0, F.energyDensity eta X

/-- The integrand of the pressure in logarithmic radius, `E^2`. -/
@[expose] def pressureWeight (F : Profile) (eta y : ℝ) : ℝ := F.logE (y, eta) ^ 2

/-- The pressure in logarithmic radius, normalized at infinity: `-(1/2) ∫_y^∞ E^2`. -/
@[expose] def logPi (F : Profile) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y in Ioi p.1, F.pressureWeight p.2 y

/-- The pressure `Π` at `(X, η)`. -/
@[expose] def Pi (F : Profile) (p : ℝ × ℝ) : ℝ := F.logPi (Real.log p.1, p.2)

/-- The axis pressure datum `Π(0, η) = -(1/2) ∫ E^2 dy` of (A.21). -/
@[expose] def axisDatum (F : Profile) (eta : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y, F.pressureWeight eta y

/-- The change in the pressure integrand made by the angular reset. -/
def pressureChange (F : Profile) (eta y : ℝ) : ℝ :=
  F.pressureWeight eta y - finalAngular F.data (y, eta) ^ 2

/-- The axial amplitude is smooth. -/
theorem amp_contDiff (F : Profile) : ContDiff ℝ ∞ F.amp :=
  CorrectedPulseAmplitude.amplitude_contDiff F.data F.reset.smooth

/-- The swirl profile in logarithmic radius is smooth. -/
theorem logE_contDiff (F : Profile) : ContDiff ℝ ∞ F.logE :=
  correctedAngular_contDiff F.data F.reset.coefficients F.reset.smooth

/-- The axial profile in logarithmic radius is smooth. -/
theorem logU_contDiff (F : Profile) : ContDiff ℝ ∞ F.logU :=
  axial_contDiff F.data.core F.amp_contDiff

/-- The swirl profile is positive. -/
theorem E_pos (F : Profile) (p : ℝ × ℝ) : 0 < F.E p :=
  F.reset.positive _

/-- Before the pulse endpoint the swirl profile is the scheduled angular profile. -/
theorem logE_before (F : Profile) (eta : ℝ) {y : ℝ} (hy : y ≤ F.data.core.endpoint) :
    F.logE (y, eta) = angular F.data.core.P F.data.core.dropLength F.data.core.lam (y, eta) := by
  have hout : y ∉ Ioo (F.data.releaseStart - 4) F.data.releaseStart := by
    intro h
    linarith [last_four_after_flatten F.data, flattenEnd_gt_core F.data, h.1]
  rw [logE, correctedAngular_unchanged F.data F.reset.coefficients eta hout,
    finalAngular_before F.data eta hy]

/-- Near the axis (`y ≤ 0`) the swirl profile is the inner profile `P f(η) e^{y/10}` of (A.7). -/
private theorem logE_ideal (F : Profile) (eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    F.logE (y, eta) = F.data.core.P * shape eta * Real.exp (y / 10) := by
  rw [F.logE_before eta (hy.trans (SchedulePressure.endpoint_pos F.data).le)]
  exact angular_ideal F.data.core.dropLength_pos.le hy

/-- Near the axis (`y ≤ 0`) the axial profile is `4η`. -/
private theorem logU_ideal (F : Profile) (eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    F.logU (y, eta) = 4 * eta := axial_ideal F.data.core F.amp eta hy

/-- After the pulse endpoint the axial profile vanishes. -/
theorem logU_after (F : Profile) (eta : ℝ) {y : ℝ} (hy : F.data.core.endpoint ≤ y) :
    F.logU (y, eta) = 0 := axial_after_pulse F.data.core F.amp eta hy

/-- For `0 < X ≤ 1` the swirl profile is `P f(η) X^{1/10}`. -/
theorem E_ideal (F : Profile) (eta : ℝ) {X : ℝ} (hX : 0 < X) (hX' : X ≤ 1) :
    F.E (X, eta) = F.data.core.P * shape eta * X ^ (1 / 10 : ℝ) := by
  rw [E, F.logE_ideal eta (Real.log_nonpos hX.le hX'), Real.rpow_def_of_pos hX]
  congr 2
  ring

/-- For `0 < X ≤ 1` the axial profile is `4η`. -/
theorem U_ideal (F : Profile) (eta : ℝ) {X : ℝ} (hX : 0 < X) (hX' : X ≤ 1) :
    F.U (X, eta) = 4 * eta := F.logU_ideal eta (Real.log_nonpos hX.le hX')

/-- After the pulse endpoint `U = 0`. -/
theorem U_after (F : Profile) (eta : ℝ) {X : ℝ}
    (hfar : F.data.core.endpoint ≤ Real.log X) : F.U (X, eta) = 0 := F.logU_after eta hfar

end Profile

/-- The profile domain `X > 0`. -/
@[expose] def domain : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

/-- The logarithmic chart `(X, η) ↦ (log X, η)` is smooth on `X > 0`. -/
private theorem logarithmic_coordinates_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (Real.log p.1, p.2)) domain := by
  exact (contDiffOn_fst.log (fun p hp ↦ ne_of_gt (And.left hp))).prodMk contDiffOn_snd

namespace Profile

/-- `E` is smooth on `X > 0`. -/
theorem E_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ F.E domain :=
  F.logE_contDiff.comp_contDiffOn logarithmic_coordinates_contDiffOn

/-- `U` is smooth on `X > 0`. -/
theorem U_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ F.U domain :=
  F.logU_contDiff.comp_contDiffOn logarithmic_coordinates_contDiffOn

/-- `H` is smooth on `X > 0`. -/
theorem H_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ F.H domain := by
  exact ((contDiffOn_const.mul contDiffOn_fst).sqrt
    (fun p hp ↦ ne_of_gt (mul_pos (by norm_num) (And.left hp)))).mul F.E_contDiffOn

/-- The pressure integrand is integrable. -/
private theorem pressureWeight_integrable (F : Profile) (eta : ℝ) :
    Integrable (F.pressureWeight eta) := by
  have hc : Continuous (F.pressureChange eta) :=
    (((F.logE_contDiff.comp (contDiff_id.prodMk contDiff_const)).pow 2).sub
      (((finalAngular_contDiff F.data).comp (contDiff_id.prodMk contDiff_const)).pow 2)).continuous
  have hs : support (F.pressureChange eta) ⊆ Icc (F.data.releaseStart - 4) F.data.releaseStart := by
    intro y hy
    by_contra hn
    have hm : y ∉ Ioo (F.data.releaseStart - 4) F.data.releaseStart :=
      fun hm ↦ hn ⟨hm.1.le, hm.2.le⟩
    simp [pressureChange, pressureWeight, logE,
      correctedAngular_unchanged F.data F.reset.coefficients eta hm] at hy
  have h := (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)).add
      (SchedulePressure.angular_square_integrable F.data eta)
  convert! h using 1
  funext y
  simp [pressureChange]

/-- The axis datum equals the schedule's axis pressure. -/
theorem axisDatum_eq (F : Profile) : F.axisDatum = SchedulePressure.axisPressure F.data := by
  funext eta
  have h := F.reset.pressure_neutral eta
  change (∫ y, F.pressureWeight eta y - finalAngular F.data (y, eta) ^ 2) = 0 at h
  rw [integral_sub (F.pressureWeight_integrable eta)
    (SchedulePressure.angular_square_integrable F.data eta)] at h
  exact congrArg (fun a : ℝ ↦ -(1 / 2 : ℝ) * a) (by linarith)

/-- The axis datum is smooth. -/
theorem axisDatum_contDiff (F : Profile) : ContDiff ℝ ∞ F.axisDatum := by
  rw [F.axisDatum_eq]
  exact SchedulePressure.axisPressure_contDiff F.data

end Profile

/-- An integrand equal to `a e^{by}` for `y ≤ 0` is integrable on `(-∞, y]`, with integral
`a/b + ∫_0^y f`. -/
private theorem exponential_prefix_integral (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) (hb : 0 < b) (he : ∀ y ≤ 0, f y = a * Real.exp (b * y))
    {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn f (Iic y) ∧ (∫ t in Iic y, f t) = a / b + ∫ t in (0 : ℝ)..y, f t := by
  have h0 : IntegrableOn f (Iic (0 : ℝ)) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hb 0).const_mul a)
      (fun t ht ↦ (he t ht).symm) measurableSet_Iic
  have hi : IntegrableOn f (Iic y) := by
    rw [← Iic_union_Ioc_eq_Iic hy]
    exact h0.union hf.integrableOn_Ioc
  have hv : (∫ t in Iic (0 : ℝ), f t) = a / b := by
    calc
      _ = ∫ t in Iic (0 : ℝ), a * Real.exp (b * t) :=
        setIntegral_congr_fun measurableSet_Iic (fun t ht ↦ he t ht)
      _ = _ := by rw [integral_const_mul, integral_exp_mul_Iic hb]; simp [div_eq_mul_inv]
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_Iic_sub_Iic h0 hi
  rw [hv] at h
  linarith

/-- The variable-endpoint primitive `∫_0^s f(t, η) dt` of a smooth function is jointly smooth. -/
private theorem primitive_joint_contDiff (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) := by
  convert (PDE.Analysis.contDiff_backwardPrimitive hf 0).neg using 2 with p
  rw [PDE.Analysis.backwardPrimitive, intervalIntegral.integral_symm 0 p.1, neg_neg]

/-- The change of variables `X = e^y`: if the pullback `|e^y| • f (e^y)` is `g`, and `g` vanishes
after `T` and is integrable on `y ≤ T` with integral `c`, then `f` is integrable on `X > 0` with
integral `c`. -/
private theorem exp_pullback {f g : ℝ → ℝ} {T c : ℝ}
    (hfg : ∀ y, |Real.exp y| • f (Real.exp y) = g y)
    (hg : IntegrableOn g (Iic T) ∧ (∫ y in Iic T, g y) = c) (hT : ∀ y, T < y → g y = 0) :
    IntegrableOn f (Ioi 0) ∧ (∫ X in Ioi 0, f X) = c := by
  have h0 : ∀ y, y ∉ Iic T → g y = 0 := fun y hy ↦ hT y (not_le.mp hy)
  rw [← Real.range_exp, ← image_univ]
  constructor
  · apply (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn _).mpr
    simp_rw [hfg]
    exact (hg.1.integrable_of_forall_notMem_eq_zero h0).integrableOn
  · rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn]
    simp_rw [hfg]
    rw [setIntegral_univ, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    exact hg.2

namespace Profile

/-- The mass integral up to `y ≥ 0` is the scheduled mass moment. -/
private theorem massWeight_integral_Iic (F : Profile) (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (F.massWeight eta) (Iic y) ∧
      (∫ t in Iic y, F.massWeight eta t) = massMoment F.data.core F.amp eta y := by
  have h := exponential_prefix_integral (F.massWeight eta)
    (Real.continuous_exp.mul ((F.logU_contDiff.comp (contDiff_id.prodMk
        contDiff_const)).continuous))
    (4 * eta) 1 (by norm_num) (fun t ht ↦ by simp [massWeight, F.logU_ideal eta ht]; ring) hy
  simpa only [div_one, massMoment, massWeight, logU] using h

/-- The angular integral up to `y ≥ 0` is the scheduled angular moment. -/
private theorem angularWeight_integral_Iic (F : Profile) (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (F.angularWeight eta) (Iic y) ∧
      (∫ t in Iic y, F.angularWeight eta t) = angularMoment F.data.core F.amp eta y := by
  have hc : Continuous (F.angularWeight eta) :=
    (((contDiff_const.mul ((contDiff_const.mul contDiff_id).div_const 2).exp).mul
      (F.logE_contDiff.comp (contDiff_id.prodMk contDiff_const))).mul
        (F.logU_contDiff.comp (contDiff_id.prodMk contDiff_const))).continuous
  have hi (t : ℝ) (ht : t ≤ 0) : F.angularWeight eta t =
      (4 * Real.sqrt 2 * F.data.core.P * eta * shape eta) * Real.exp ((8 / 5 : ℝ) * t) := by
    have hw := ReleaseMoments.correctedWeight_ideal F.data F.reset.coefficients eta ht
    change Real.exp (3 * t / 2) * F.logE (t, eta) = _ at hw
    rw [angularWeight, F.logU_ideal eta ht, mul_assoc (Real.sqrt 2), hw]
    ring
  have h := exponential_prefix_integral (F.angularWeight eta) hc
    (4 * Real.sqrt 2 * F.data.core.P * eta * shape eta) (8 / 5) (by norm_num) hi hy
  refine ⟨h.1, h.2.trans ?_⟩
  have hEU (t : ℝ) : F.logE (t, eta) * F.logU (t, eta) =
      angular F.data.core.P F.data.core.dropLength F.data.core.lam (t, eta) * F.logU (t, eta) := by
    by_cases ht : t ≤ F.data.core.endpoint
    · rw [F.logE_before eta ht]
    · rw [F.logU_after eta (le_of_not_ge ht)]
      simp
  have he : (∫ t in (0 : ℝ)..y, F.angularWeight eta t) =
      ∫ t in (0 : ℝ)..y, Real.sqrt 2 * Real.exp (3 * t / 2) *
        angular F.data.core.P F.data.core.dropLength F.data.core.lam (t, eta) *
            F.logU (t, eta) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [angularWeight]
    simpa only [mul_assoc] using congrArg (fun z ↦ Real.sqrt 2 * Real.exp (3 * t / 2) * z)
      (hEU t)
  rw [he]
  unfold angularMoment logU
  ring

/-- The pressure in logarithmic radius is smooth: it is the axis datum plus
`5 P^2 f^2 / 2 + (1/2) ∫_0^y E^2`. -/
private theorem logPi_contDiff (F : Profile) : ContDiff ℝ ∞ F.logPi := by
  have he : F.logPi = fun p : ℝ × ℝ ↦
      F.axisDatum p.2 + (5 / 2) * F.data.core.P ^ 2 * shape p.2 ^ 2 +
        (1 / 2) * ∫ t in (0 : ℝ)..p.1, F.pressureWeight p.2 t := by
    funext ⟨y, eta⟩
    have hi := F.pressureWeight_integrable eta
    have hsplit := intervalIntegral.integral_Iic_add_Ioi
      (hi.integrableOn (s := Iic y)) (hi.integrableOn (s := Ioi y))
    have hd := intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s := Iic (0 : ℝ))) (hi.integrableOn (s := Iic y))
    have h0 : (∫ t in Iic (0 : ℝ), F.pressureWeight eta t) =
        5 * F.data.core.P ^ 2 * shape eta ^ 2 := by
      calc
        _ = ∫ t in Iic (0 : ℝ), (F.data.core.P ^ 2 * shape eta ^ 2) *
            Real.exp ((1 / 5 : ℝ) * t) := by
          refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
          simp only [pressureWeight, F.logE_ideal eta ht, mul_pow]
          rw [pow_two (Real.exp _), ← Real.exp_add]
          congr 2
          ring
        _ = _ := by
          rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 5)]
          simp only [mul_zero, Real.exp_zero]
          ring
    rw [h0] at hd
    dsimp only [logPi, axisDatum]
    linarith
  rw [he]
  exact ((F.axisDatum_contDiff.comp contDiff_snd).add
    (contDiff_const.mul ((shape_contDiff.comp contDiff_snd).pow 2))).add
      (contDiff_const.mul
          (primitive_joint_contDiff (fun p ↦ F.logE p ^ 2) (F.logE_contDiff.pow 2)))

/-- `Π` is smooth on `X > 0`. -/
theorem Pi_contDiffOn (F : Profile) : ContDiffOn ℝ ∞ F.Pi domain :=
  F.logPi_contDiff.comp_contDiffOn logarithmic_coordinates_contDiffOn

/-- The change of variables `X = e^y` for the mass integrand. -/
private theorem mass_comp_exp (F : Profile) (eta y : ℝ) :
    |Real.exp y| • F.U (Real.exp y, eta) = F.massWeight eta y := by cas

/-- The change of variables `X = e^y` for the angular integrand. -/
private theorem angular_comp_exp (F : Profile) (eta y : ℝ) :
    |Real.exp y| • (F.H (Real.exp y, eta) * F.U (Real.exp y, eta)) = F.angularWeight eta y := by
  simp only [abs_of_pos (Real.exp_pos y), smul_eq_mul, H, E, U, Real.log_exp, angularWeight]
  rw [← mul_assoc (Real.exp y), ← mul_assoc (Real.exp y), ReleaseMoments.exponential_radial_weight]

/-- `U` is integrable on `X > 0` and `∫_0^∞ U dX = 0`. -/
private theorem mass_integrable_and_integral_zero (F : Profile) (eta : ℝ) :
    IntegrableOn (fun X ↦ F.U (X, eta)) (Ioi 0) ∧ (∫ X in Ioi 0, F.U (X, eta)) = 0 := by
  have h := F.massWeight_integral_Iic eta (SchedulePressure.endpoint_pos F.data).le
  refine exp_pullback (F.mass_comp_exp eta) ⟨h.1, h.2.trans ?_⟩ fun y hy ↦ ?_
  · exact massMoment_endpoint F.data.core F.amp eta
  · simp [massWeight, F.logU_after eta hy.le]

/-- `H U` is integrable on `X > 0` and `∫_0^∞ H U dX = 0`. -/
private theorem angular_integrable_and_integral_zero (F : Profile) (eta : ℝ) :
    IntegrableOn (fun X ↦ F.H (X, eta) * F.U (X, eta)) (Ioi 0) ∧
      (∫ X in Ioi 0, F.H (X, eta) * F.U (X, eta)) = 0 := by
  have h := F.angularWeight_integral_Iic eta (SchedulePressure.endpoint_pos F.data).le
  refine exp_pullback (F.angular_comp_exp eta) ⟨h.1, h.2.trans ?_⟩ fun y hy ↦ ?_
  · exact angularMoment_endpoint F.data.core F.amp eta
  · simp [angularWeight, F.logU_after eta hy.le]

/-- `U` is integrable on `X > 0`. -/
theorem mass_integrable (F : Profile) (eta : ℝ) :
    IntegrableOn (fun X ↦ F.U (X, eta)) (Ioi 0) :=
  (F.mass_integrable_and_integral_zero eta).1

/-- `H U` is integrable on `X > 0`. -/
theorem angular_integrable (F : Profile) (eta : ℝ) :
    IntegrableOn (fun X ↦ F.H (X, eta) * F.U (X, eta)) (Ioi 0) :=
  (F.angular_integrable_and_integral_zero eta).1

/-- `∫_0^∞ U dX = 0`. -/
theorem mass_integral_zero (F : Profile) (eta : ℝ) :
    (∫ X in Ioi 0, F.U (X, eta)) = 0 :=
  (F.mass_integrable_and_integral_zero eta).2

/-- `∫_0^∞ H U dX = 0`. -/
theorem angular_integral_zero (F : Profile) (eta : ℝ) :
    (∫ X in Ioi 0, F.H (X, eta) * F.U (X, eta)) = 0 :=
  (F.angular_integrable_and_integral_zero eta).2

/-- After the pulse endpoint `M = J = 0`. -/
theorem moments_after (F : Profile) (eta : ℝ) {X : ℝ} (hX : 0 < X)
    (hfar : F.data.core.endpoint ≤ Real.log X) : F.M eta X = 0 ∧ F.J eta X = 0 := by
  have hy : 0 ≤ Real.log X := (SchedulePressure.endpoint_pos F.data).le.trans hfar
  have hI := fun t (_ : t ∈ Iic (Real.log X)) ↦
    (Real.hasDerivAt_exp t).hasDerivWithinAt (s := Iic (Real.log X))
  rw [M, J, ← Real.exp_log hX, ← Real.image_exp_Iic,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic hI Real.exp_injective.injOn,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic hI Real.exp_injective.injOn]
  simp_rw [F.mass_comp_exp, F.angular_comp_exp]
  rw [(F.massWeight_integral_Iic eta hy).2, (F.angularWeight_integral_Iic eta hy).2]
  exact ⟨massMoment_after_pulse F.data.core F.amp eta hfar,
    angularMoment_after_pulse F.data.core F.amp eta hfar⟩

/-- The energy density is the radial energy integrand of the corrected amplitude. -/
private theorem energyDensity_eq (F : Profile) (eta : ℝ) :
    F.energyDensity eta =
        CorrectedPulseAmplitude.radialEnergyIntegrand F.data F.reset.coefficients F.amp eta 1 := by
  funext X
  simp only [energyDensity, E, U, logE, logU, CorrectedPulseAmplitude.radialEnergyIntegrand,
      div_one]

/-- The energy density is integrable on `X > 0`. -/
theorem energy_integrable (F : Profile) (eta : ℝ) : IntegrableOn (F.energyDensity eta) (Ioi 0) := by
  rw [F.energyDensity_eq]
  exact CorrectedPulseAmplitude.radialEnergy_integrable F.data F.reset.coefficients F.amp eta 1
      (by norm_num)

/-- The total energy is the total energy of the corrected amplitude, which the energy root makes
zero. -/
theorem totalS_eq (F : Profile) (eta : ℝ) :
    F.totalS eta =
        CorrectedPulseAmplitude.totalEnergy F.data F.reset.coefficients (F.amp eta) eta := by
  unfold totalS
  rw [F.energyDensity_eq, CorrectedPulseAmplitude.radialEnergy_integral F.data F.reset.coefficients
    F.amp eta 1 (by norm_num), one_mul]

/-- `H - H_pow` is integrable on `X > 0`. -/
theorem renormalized_integrable (F : Profile) (eta : ℝ) :
    IntegrableOn (fun X ↦ F.H (X, eta) - F.powerH X) (Ioi 0) :=
  ReleaseMoments.ResetWitness.renormalized_radial_integrable F.reset eta

/-- The renormalized angular moment `∫_0^∞ (H - H_pow) dX` vanishes. -/
theorem renormalized_angular_moment (F : Profile) (eta : ℝ) :
    (∫ X in Ioi 0, F.H (X, eta) - F.powerH X) = 0 :=
  ReleaseMoments.ResetWitness.renormalized_angular_moment F.reset eta

/-- The pressure kernel `E^2 / X`. -/
@[expose] def canonicalKernel (F : Profile) (eta X : ℝ) : ℝ := F.E (X, eta) ^ 2 / X

/-- The change of variables `X = e^y` for the pressure kernel. -/
theorem canonicalKernel_comp_exp (F : Profile) (eta y : ℝ) :
    |Real.exp y| • F.canonicalKernel eta (Real.exp y) = F.pressureWeight eta y := by cas

/-- The pressure kernel is integrable on `X > 0`. -/
theorem canonicalKernel_integrable (F : Profile) (eta : ℝ) :
    IntegrableOn (F.canonicalKernel eta) (Ioi 0) := by
  rw [← Real.range_exp, ← image_univ]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn _).mpr
  simp_rw [F.canonicalKernel_comp_exp]
  exact (F.pressureWeight_integrable eta).integrableOn

/-- `Π(X, η) = -(1/2) ∫_X^∞ E^2/u du`. -/
theorem Pi_canonical (F : Profile) (eta : ℝ) {X : ℝ} (hX : 0 < X) :
    F.Pi (X, eta) = -(1 / 2 : ℝ) * ∫ u in Ioi X, F.E (u, eta) ^ 2 / u := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y (_ : y ∈ Ioi (Real.log X)) ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt)
    Real.exp_injective.injOn (F.canonicalKernel eta)
  rw [Real.image_exp_Ioi, Real.exp_log hX] at h
  simp_rw [F.canonicalKernel_comp_exp] at h
  change -(1 / 2 : ℝ) * (∫ y in Ioi (Real.log X), F.pressureWeight eta y) = _
  rw [← h]
  rfl

/-- The terminal interval ends after the pulse endpoint. -/
theorem tailEnd_after_endpoint (F : Profile) : F.data.core.endpoint ≤ tailEnd F.data := by
  have hf := flattenEnd_gt_core F.data
  have hr := releaseStart_gt_flattenEnd F.data
  have ht := tailStart_gt_release F.data
  dsimp only [tailEnd]
  linarith

end Profile

/-- The total energy moment of (A.8) vanishes on the physical band: `S(∞) = 0` for `η² ≤ 1`. -/
@[expose] def EnergyBalanced (F : Profile) : Prop :=
  ∀ eta : ℝ, eta ^ 2 ≤ 1 → F.totalS eta = 0

end NavierStokes.OutgoingProfile
