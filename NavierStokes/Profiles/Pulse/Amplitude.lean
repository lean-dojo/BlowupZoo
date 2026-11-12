/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Core.Numerics.CertifiedBounds

public import NavierStokes.Profiles.Outgoing.Tail.EnergyBounds
public import NavierStokes.Profiles.Outgoing.PulseBounds
public import NavierStokes.Profiles.Radial.Schedule
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Jacobian
import CAS.CEGA
import CAS.IntegrationTactic -- shake: keep (cas primitive-integration frontend)

/-!
# Energy of the axial pulse and the amplitude equation

Appendix A.3 fixes the pulse amplitude `Amp(η)` by the energy identity, the first equality in (A.8).
On the pulse the scaled energy has the form (A.19), `λ S(∞) / (Xp e_b² f²) = Amp² K_b - (1 - e⁻²⁶)/4
+ E(Amp, η)`, with `K_b = ∫₀¹³ e^{-2ξ} R₀(ξ)² dξ`. Here `pulseConstant` is `K_b` for the smooth
pulse `mainPulse` of `OutgoingSchedule`, and `pulseConstant_lower` and `pulseConstant_upper` bracket
it in `(0.2450492, 0.245052)`.

`totalEnergy_normalized` writes the normalized total energy of the constructed profile as the
quadratic `energyPolynomial d A η = q A² + b(η) A + κ(η)`. The prefix, the moment-correction bumps
and the tail enter only through `b` and `κ`. `energy_error_bounds` shows that these
perturbations are `O(λ (1 + log (1/λ)))` in the sense of `EnergyErrorBounds`, and
`numerical_coefficient_bounds` turns them into explicit numerical brackets once the error scale is
at most `1/1000`. `coefficient_derivative_bounds` controls the `η`-derivatives that give (A.20). The
corrected root is built in `CorrectedPulseAmplitude`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.3: the energy equation (A.19) for `Amp`, with the bounds behind (A.20).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
open NavierStokes.OutgoingSchedule
open PDE.Analysis (primitive)

namespace NavierStokes.PulseAmplitude

open OutgoingPulseBounds (parameterPolynomial parameterPolynomial_bound
  parameterPolynomial_hasDerivAt)

/-- The ramp `φ_b(z) = ∫₀ᶻ σ(50 t) dt` is nonnegative for `z ≥ 0`. -/
theorem pulseRamp_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pulseRamp z :=
  intervalIntegral.integral_nonneg_of_forall hz (fun _ ↦ sigma_nonneg _)

/-- The main pulse `R₀(z) = φ_b(z) (1 - σ(z - 10))` is nonnegative for `z ≥ 0`. -/
theorem mainPulse_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ mainPulse z :=
  mul_nonneg (pulseRamp_nonneg hz) (sub_nonneg.mpr (sigma_le_one _))

/-- The pulse constant `K_b = ∫₀¹³ e^{-2z} R₀(z)² dz` of (A.19). -/
def pulseConstant : ℝ := ∫ z in (0 : ℝ)..13, Real.exp (-2 * z) * mainPulse z ^ 2

/-- Continuity of the energy weight `z ↦ e^{-2z}`. -/
private theorem energyWeight_continuous : Continuous (fun z : ℝ ↦ Real.exp (-2 * z)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

/-- An explicit primitive of `e^{-2z} (z - a)²`. -/
def weightedSquarePrimitive (a z : ℝ) : ℝ :=
  -Real.exp (-2 * z) * ((z - a) ^ 2 / 2 + (z - a) / 2 + 1 / 4)

/-- The integral of `e^{-2z} (z - a)²` over `[l, u]`, in closed form. -/
theorem weightedSquare_integral (a l u : ℝ) :
    (∫ z in l..u, Real.exp (-2 * z) * (z - a) ^ 2) =
      weightedSquarePrimitive a u - weightedSquarePrimitive a l := by
  unfold weightedSquarePrimitive
  cas [integrate primitive := weightedSquarePrimitive a]

/-- The exact affine ramp on `[1/50, 10]` gives a certified lower integral. -/
theorem pulseConstant_lower : 2450492 / 10000000 < pulseConstant := by
  have hw : Continuous (fun z : ℝ ↦ Real.exp (-2 * z) * mainPulse z ^ 2) :=
    energyWeight_continuous.fun_mul (mainPulse_contDiff.continuous.fun_pow 2)
  have hsub := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun z : ℝ ↦ Real.exp (-2 * z) * mainPulse z ^ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num : (1 / 50 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) ≤ 13)
    (Eventually.of_forall (fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    (hw.intervalIntegrable 0 13)
  have heq : (∫ z in (1 / 50 : ℝ)..10, Real.exp (-2 * z) * mainPulse z ^ 2) =
      ∫ z in (1 / 50 : ℝ)..10, Real.exp (-2 * z) * (z - 1 / 100) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 10)] at hz
    dsimp only
    rw [mainPulse_eq_sub hz.1 hz.2]
  rw [heq, weightedSquare_integral] at hsub
  change _ ≤ pulseConstant at hsub
  norm_num [weightedSquarePrimitive] at hsub
  linarith only [hsub, Core.CertifiedBounds.pulse_integral_lower]

/-- Only the first `1/50` of the ramp needs the rough bound `mainPulse z ≤ z`. -/
theorem pulseConstant_upper : pulseConstant < 245052 / 1000000 := by
  have mainPulse_le_sub {z : ℝ} (hz : 1 / 50 ≤ z) :
      mainPulse z ≤ z - 1 / 100 := by
    rw [mainPulse, pulseRamp_eq_sub hz]
    have hs := sigma_nonneg (z - 10)
    have hz0 : 0 ≤ z - 1 / 100 := by linarith
    nlinarith only [mul_nonneg hz0 hs]
  have mainPulse_le {z : ℝ} (hz : 0 ≤ z) : mainPulse z ≤ z := by
    have pulseRamp_le {z : ℝ} (hz : 0 ≤ z) : pulseRamp z ≤ z := by
      have hi := intervalIntegral.integral_mono_on (μ := volume) hz
        ((sigma_contDiff.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable
            0 z)
        (continuous_const.intervalIntegrable 0 z)
        (fun t _ ↦ sigma_le_one (50 * t))
      simpa only [pulseRamp, primitive, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_one, Function.comp_def, Pi.mul_apply, id_eq] using hi
    have hp := pulseRamp_nonneg hz
    have hs := sigma_nonneg (z - 10)
    have hl := pulseRamp_le hz
    unfold mainPulse
    nlinarith
  have hw : Continuous (fun z : ℝ ↦ Real.exp (-2 * z) * mainPulse z ^ 2) :=
    energyWeight_continuous.fun_mul (mainPulse_contDiff.continuous.fun_pow 2)
  have hearly := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1 / 50) (hw.intervalIntegrable 0 (1 / 50))
    ((energyWeight_continuous.fun_mul (continuous_id.fun_pow 2)).intervalIntegrable 0 (1 / 50))
    (fun z hz ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mainPulse_nonneg hz.1) (mainPulse_le hz.1) 2) (Real.exp_pos _).le)
  have hlate := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (1 / 50 : ℝ) ≤ 13) (hw.intervalIntegrable (1 / 50) 13)
    ((energyWeight_continuous.fun_mul
      ((continuous_id.fun_sub continuous_const).fun_pow 2)).intervalIntegrable (1 / 50) 13)
    (fun z hz ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mainPulse_nonneg (by linarith [hz.1])) (mainPulse_le_sub hz.1) 2)
        (Real.exp_pos _).le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hw.intervalIntegrable 0 (1 / 50)) (hw.intervalIntegrable (1 / 50) 13)
  have hi0 := weightedSquare_integral 0 0 (1 / 50)
  have hi1 := weightedSquare_integral (1 / 100) (1 / 50) 13
  have hcert := Core.CertifiedBounds.pulse_integral_upper
  norm_num [weightedSquarePrimitive] at hi0 hi1
  change _ + _ = pulseConstant at hsplit
  simp only [id_eq, neg_mul] at *
  linarith [Real.exp_pos (-26 : ℝ)]

/-! ## The affine correction and the pulse quadratic -/

/-- The moment-correction bump that cancels the prefix moments `M`, `J` accumulated before the
pulse. -/
def prefixRepair (c : Parameters) (y : ℝ) : ℝ :=
  LocalizedMomentRepair.repair c.exponents c.lower c.upper
    (fun i ↦ -prefixCoefficient c i) (Real.exp y)

/-- The moment-correction bump that cancels the moments of the main pulse per unit amplitude. -/
def amplitudeRepair (c : Parameters) (y : ℝ) : ℝ :=
  LocalizedMomentRepair.repair c.exponents c.lower c.upper
    (fun i ↦ -mainMoment c i) (Real.exp y)

/-- The pulse shape per unit amplitude: the main pulse plus its moment repair. -/
def amplitudeShape (c : Parameters) (y : ℝ) : ℝ :=
  mainPulse (c.lam * y) + amplitudeRepair c y

/-- The prefix repair is smooth. -/
private theorem prefixRepair_contDiff (c : Parameters) : ContDiff ℝ ∞ (prefixRepair c) :=
  (LocalizedMomentRepair.repair_contDiff _ _ _ _).comp Real.contDiff_exp

/-- The amplitude repair is smooth. -/
private theorem amplitudeRepair_contDiff (c : Parameters) : ContDiff ℝ ∞ (amplitudeRepair c) :=
  (LocalizedMomentRepair.repair_contDiff _ _ _ _).comp Real.contDiff_exp

/-- The pulse shape per unit amplitude is smooth. -/
private theorem amplitudeShape_contDiff (c : Parameters) : ContDiff ℝ ∞ (amplitudeShape c) :=
  (mainPulse_contDiff.comp (contDiff_const.mul contDiff_id)).add (amplitudeRepair_contDiff c)

/-- The end correction `c₁ β₁ + c₂ β₂` is affine in `Amp`, as stated after (A.15). -/
private theorem correction_eq_affine (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
    correction c amp eta (Real.exp y) =
      parameterPolynomial eta * prefixRepair c y + amp eta * amplitudeRepair c y := by
  have he : debt c amp eta =
      parameterPolynomial eta • (fun i ↦ -prefixCoefficient c i) +
        amp eta • (fun i ↦ -mainMoment c i) := by
    funext i
    simp only [debt, parameterPolynomial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [correction, he, LocalizedMomentRepair.repair_add,
    LocalizedMomentRepair.repair_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    prefixRepair, amplitudeRepair]

/-- The main pulse and the end correction have disjoint supports. -/
private theorem mainPulse_mul_correction (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
    mainPulse (c.lam * y) * correction c amp eta (Real.exp y) = 0 := by
  by_cases hy : y ≤ 11 / c.lam
  · rw [correction_zero_on_main_pulse c amp eta hy, mul_zero]
  · have h : 11 ≤ c.lam * y := by
      have hp := (div_lt_iff₀ c.lam_pos).mp (lt_of_not_ge hy)
      linarith
    rw [mainPulse_zero_right h, zero_mul]

/-- The main pulse and the amplitude repair have disjoint supports. -/
private theorem mainPulse_mul_amplitudeRepair (c : Parameters) (y : ℝ) :
    mainPulse (c.lam * y) * amplitudeRepair c y = 0 := by
  simpa [correction_eq_affine, parameterPolynomial] using mainPulse_mul_correction c (fun _ ↦ 1) 0 y

/-- The main pulse and the prefix repair have disjoint supports. -/
private theorem mainPulse_mul_prefixRepair (c : Parameters) (y : ℝ) :
    mainPulse (c.lam * y) * prefixRepair c y = 0 := by
  have he := mainPulse_mul_correction c (fun _ ↦ 0) 1 y
  rw [correction_eq_affine] at he
  norm_num [parameterPolynomial] at he
  rcases he with h | h <;> simp [h]

/-- The weight `e^{-2λy}` of `X E²` along the pulse. -/
@[expose] def pulseWeight (c : Parameters) (y : ℝ) : ℝ := Real.exp (-2 * c.lam * y)

/-- Continuity of the pulse weight. -/
private theorem pulseWeight_continuous (c : Parameters) : Continuous (pulseWeight c) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

/-- Changing variables `ξ = λ y` maps the pulse interval onto `[0, 13]`. -/
private theorem pulse_rescale_integral (c : Parameters) (f : ℝ → ℝ) :
    c.lam * (∫ y in (0 : ℝ)..c.pulseLength, f (c.lam * y)) = ∫ z in (0 : ℝ)..13, f z := by
  simpa only [smul_eq_mul, mul_zero, Parameters.pulseLength, mul_div_cancel₀ _ c.lam_pos.ne'] using
    intervalIntegral.smul_integral_comp_mul_left f c.lam (a := 0) (b := c.pulseLength)

/-- The coefficient `q` of `A²` in the scaled pulse energy. -/
@[expose] def quadraticCoefficient (c : Parameters) : ℝ :=
  c.lam * ∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * amplitudeShape c y ^ 2

/-- The cross coefficient between the amplitude shape and the prefix repair. -/
def linearCoefficient (c : Parameters) : ℝ :=
  2 * c.lam * ∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * amplitudeShape c y * prefixRepair c y

/-- The energy of the prefix repair on the pulse. -/
def constantCorrection (c : Parameters) : ℝ :=
  c.lam * ∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * prefixRepair c y ^ 2

/-- The scaled pulse contribution `λ ∫ e^{-2λy} (R_b² - 1/2) dy` for constant amplitude `A`. -/
def scaledPulseEnergy (c : Parameters) (A eta : ℝ) : ℝ :=
  c.lam * ∫ y in (0 : ℝ)..c.pulseLength,
    pulseWeight c y * (pulseRatio c (fun _ ↦ A) (y, eta) ^ 2 - 1 / 2)

/-- `q` is `K_b` plus the energy of the amplitude repair. -/
private theorem quadraticCoefficient_eq (c : Parameters) :
    quadraticCoefficient c = pulseConstant +
      c.lam * ∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * amplitudeRepair c y ^ 2 := by
  have normalized_main_energy (c : Parameters) :
      c.lam * (∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * mainPulse (c.lam * y) ^ 2) =
        pulseConstant := by
    simpa only [pulseWeight, mul_assoc, pulseConstant] using
      pulse_rescale_integral c (fun z ↦ Real.exp (-2 * z) * mainPulse z ^ 2)
  have hp : Continuous (fun y ↦ pulseWeight c y * mainPulse (c.lam * y) ^ 2) :=
    (pulseWeight_continuous c).mul
      ((mainPulse_contDiff.continuous.comp (continuous_const.mul continuous_id)).pow 2)
  have hr : Continuous (fun y ↦ pulseWeight c y * amplitudeRepair c y ^ 2) :=
    (pulseWeight_continuous c).mul ((amplitudeRepair_contDiff c).continuous.pow 2)
  have he : (fun y ↦ pulseWeight c y * amplitudeShape c y ^ 2) =
      (fun y ↦ pulseWeight c y * mainPulse (c.lam * y) ^ 2 +
        pulseWeight c y * amplitudeRepair c y ^ 2) := by
    funext y
    unfold amplitudeShape
    have hz := mainPulse_mul_amplitudeRepair c y
    nlinarith [congrArg (fun x : ℝ ↦ pulseWeight c y * x) hz]
  unfold quadraticCoefficient
  rw [he, intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    mul_add, normalized_main_energy]

/-- `q ≥ K_b`. -/
private theorem quadraticCoefficient_ge (c : Parameters) :
    pulseConstant ≤ quadraticCoefficient c := by
  rw [quadraticCoefficient_eq]
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) c.pulseLength_pos.le
    (fun y ↦ mul_nonneg (Real.exp_pos (-2 * c.lam * y)).le (sq_nonneg (amplitudeRepair c y)))
  exact le_add_of_nonneg_right (mul_nonneg c.lam_pos.le hn)

/-- The scaled pulse energy is the quadratic `q A² + b η(1+η²) A + c η²(1+η²)² - (1 - e⁻²⁶)/4`. -/
private theorem scaledPulseEnergy_eq (c : Parameters) (A eta : ℝ) :
    scaledPulseEnergy c A eta = quadraticCoefficient c * A ^ 2 +
      linearCoefficient c * parameterPolynomial eta * A +
      constantCorrection c * parameterPolynomial eta ^ 2 - RadialSchedule.pulseEnergyDebt := by
  have normalized_negative_energy (c : Parameters) :
      c.lam * (∫ y in (0 : ℝ)..c.pulseLength, (1 / 2 : ℝ) * pulseWeight c y) =
        RadialSchedule.pulseEnergyDebt := by
    rw [RadialSchedule.pulseEnergyDebt, ← RadialSchedule.pulse_negative_energy_integral]
    simpa only [pulseWeight, mul_assoc] using
      pulse_rescale_integral c (fun z ↦ (1 / 2 : ℝ) * Real.exp (-2 * z))
  have pulseRatio_eq_affine (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
      pulseRatio c amp (y, eta) =
        amp eta * amplitudeShape c y + parameterPolynomial eta * prefixRepair c y := by
    simp only [pulseRatio, correction_eq_affine, amplitudeShape]
    ring
  have hq : Continuous (fun y ↦ pulseWeight c y * amplitudeShape c y ^ 2) :=
    (pulseWeight_continuous c).mul ((amplitudeShape_contDiff c).continuous.pow 2)
  have hl : Continuous (fun y ↦ pulseWeight c y * amplitudeShape c y * prefixRepair c y) :=
    ((pulseWeight_continuous c).mul (amplitudeShape_contDiff c).continuous).mul
      (prefixRepair_contDiff c).continuous
  have hc : Continuous (fun y ↦ pulseWeight c y * prefixRepair c y ^ 2) :=
    (pulseWeight_continuous c).mul ((prefixRepair_contDiff c).continuous.pow 2)
  have hn : Continuous (fun y ↦ (1 / 2 : ℝ) * pulseWeight c y) :=
    continuous_const.mul (pulseWeight_continuous c)
  have he : (fun y ↦ pulseWeight c y * (pulseRatio c (fun _ ↦ A) (y, eta) ^ 2 - 1 / 2)) =
      (fun y ↦ A ^ 2 * (pulseWeight c y * amplitudeShape c y ^ 2) +
        (2 * parameterPolynomial eta * A) *
          (pulseWeight c y * amplitudeShape c y * prefixRepair c y) +
        parameterPolynomial eta ^ 2 * (pulseWeight c y * prefixRepair c y ^ 2) -
        (1 / 2 : ℝ) * pulseWeight c y) := by grind
  unfold scaledPulseEnergy
  rw [he, intervalIntegral.integral_sub
    ((((continuous_const.fun_mul hq).fun_add (continuous_const.fun_mul hl)).fun_add
      (continuous_const.fun_mul hc)).intervalIntegrable _ _)
      (hn.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add
    (((continuous_const.fun_mul hq).fun_add (continuous_const.fun_mul hl)).intervalIntegrable _ _)
    ((continuous_const.fun_mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_add ((continuous_const.fun_mul hq).intervalIntegrable _ _)
      ((continuous_const.fun_mul hl).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  have hn' := normalized_negative_energy c
  simp only [intervalIntegral.integral_const_mul] at hn'
  unfold quadraticCoefficient linearCoefficient constantCorrection
  nlinarith

/-! ## Exact prefix coefficients and uniform bounds -/

/-- The weight `e^y (E/f)²` of the azimuthal energy before the pulse. -/
def coreEnergyWeight (c : Parameters) (y : ℝ) : ℝ :=
  Real.exp y * radialAmplitude c.P c.dropLength c.lam y ^ 2

/-- The normalizing factor `Xp e_b²` of (A.19). -/
@[expose] def normalization (c : Parameters) : ℝ := Real.exp c.pulseStart * pulseAmplitude c ^ 2

/-- The normalizing factor is positive. -/
theorem normalization_pos (c : Parameters) : 0 < normalization c :=
  mul_pos (Real.exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos c))

/-- The prefix azimuthal weight is nonnegative. -/
private theorem coreEnergyWeight_nonneg (c : Parameters) (y : ℝ) : 0 ≤ coreEnergyWeight c y :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- The prefix azimuthal weight is smooth. -/
private theorem coreEnergyWeight_contDiff (c : Parameters) : ContDiff ℝ ∞ (coreEnergyWeight c) :=
  Real.contDiff_exp.mul ((radialAmplitude_contDiff _ _ _).pow 2)

/-- Before the pulse, `X E²` is bounded by its pulse-start value times `e^{2λ y_p}`. -/
private theorem prefix_weight_bound (c : Parameters) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ c.pulseStart) :
    coreEnergyWeight c y ≤ normalization c * Real.exp (2 * c.lam * c.pulseStart) := by
  have weightedCore_monotone (c : Parameters) :
      Monotone (fun y ↦ coreEnergyWeight c y * Real.exp (2 * c.lam * y)) := by
    have slope_ge_neg_lambda (c : Parameters) (y : ℝ) : -c.lam ≤ slope c.dropLength c.lam y := by
      have h1 := sigma_le_one y
      have h2 := sigma_le_one (y - (c.dropLength + 1))
      unfold OutgoingSchedule.slope
      nlinarith [c.lam_pos]
    have coreEnergyWeight_hasDerivAt (c : Parameters) (y : ℝ) :
        HasDerivAt (coreEnergyWeight c)
          (2 * slope c.dropLength c.lam y * coreEnergyWeight c y) y := by
      convert! (Real.hasDerivAt_exp y).fun_mul
          ((radialAmplitude_hasDerivAt c.P c.dropLength c.lam y).fun_pow 2)
        using 1
      simp only [coreEnergyWeight]
      ring
    have hd : ∀ y, HasDerivAt (fun y ↦ coreEnergyWeight c y * Real.exp (2 * c.lam * y))
        (2 * (slope c.dropLength c.lam y + c.lam) *
          (coreEnergyWeight c y * Real.exp (2 * c.lam * y))) y := by
      intro y
      convert! (coreEnergyWeight_hasDerivAt c y).mul
        (((hasDerivAt_id y).const_mul (2 * c.lam)).exp) using 1
      simp only [id_eq]
      ring
    apply monotone_of_deriv_nonneg (fun y ↦ (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [slope_ge_neg_lambda c y]))
      (mul_nonneg (coreEnergyWeight_nonneg c y) (Real.exp_pos _).le)
  have hm := weightedCore_monotone c hy'
  have he : 1 ≤ Real.exp (2 * c.lam * y) := Real.one_le_exp
    (mul_nonneg (mul_nonneg (by norm_num) c.lam_pos.le) hy)
  exact (le_mul_of_one_le_right (coreEnergyWeight_nonneg c y) he).trans hm

/-- The inner value `P²` is bounded by the pulse-start value times `e^{2λ y_p}`. -/
private theorem initial_weight_bound (c : Parameters) :
    c.P ^ 2 ≤ normalization c * Real.exp (2 * c.lam * c.pulseStart) := by
  have h := prefix_weight_bound c (y := 0) le_rfl c.pulseStart_pos.le
  simpa [coreEnergyWeight, radialAmplitude, logAmplitude, primitive] using h

/-- The axial energy `∫ X U²` accumulated before the pulse, per unit `η²`. -/
@[expose] def prefixAxialEnergy (c : Parameters) : ℝ :=
  16 + ∫ y in (0 : ℝ)..c.pulseStart, Real.exp y * dropCoefficient c.m y ^ 2

/-- The azimuthal energy `∫ X E²/2` accumulated before the pulse, per unit `f²`. -/
@[expose] def prefixAngularEnergy (c : Parameters) : ℝ :=
  (5 / 12) * c.P ^ 2 + ∫ y in (0 : ℝ)..c.pulseStart, coreEnergyWeight c y / 2

/-- The energy `∫ (U² - E²/2) dX` accumulated before the pulse. -/
@[expose] def prefixEnergy (c : Parameters) (eta : ℝ) : ℝ :=
  prefixAxialEnergy c * eta ^ 2 - prefixAngularEnergy c * shape eta ^ 2

/-- The prefix axial energy is at most `16 e^{e^m}`. -/
private theorem prefixAxialEnergy_bound (c : Parameters) :
    prefixAxialEnergy c ≤ 16 * Real.exp (Real.exp c.m) := by
  let L := Real.exp c.m
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hLB : L ≤ c.pulseStart := by
    have h := c.pulseStart_ge_hold
    dsimp [Parameters.holdStart, Parameters.dropLength, L] at *
    linarith
  have hc : Continuous (fun y ↦ Real.exp y * dropCoefficient c.m y ^ 2) :=
    Real.continuous_exp.mul ((dropCoefficient_contDiff c.m_pos).continuous.pow 2)
  have hz : (∫ y in L..c.pulseStart, Real.exp y * dropCoefficient c.m y ^ 2) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_).trans
      (by simp)
    change Real.exp y * dropCoefficient c.m y ^ 2 = 0
    rw [dropCoefficient_late c.m_pos ((uIcc_of_le hLB ▸ hy).1)]
    ring
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 L) (hc.intervalIntegrable L c.pulseStart)
  have hm := intervalIntegral.integral_mono_on (μ := volume) (g := fun y ↦ 16 * Real.exp y)
    hL (hc.intervalIntegrable 0 L)
    ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 L)
    (fun y _ ↦ by
      have hb := dropCoefficient_bounds c.m y
      nlinarith [mul_nonneg (Real.exp_pos y).le
        (show 0 ≤ 16 - dropCoefficient c.m y ^ 2 by nlinarith)])
  rw [intervalIntegral.integral_const_mul, integral_exp] at hm
  simp only [Real.exp_zero] at hm
  rw [hz, add_zero] at hs
  unfold prefixAxialEnergy
  rw [← hs]
  linarith

/-! ## The complete outgoing energy is an improper integral -/

/-- The integrand `X (U² - E²/2)` of the first moment identity (A.8), in logarithmic radius. -/
@[expose] def energyIntegrand (d : OutgoingTail.TailData) (A eta y : ℝ) : ℝ :=
  Real.exp y * (axial d.core (fun _ ↦ A) (y, eta) ^ 2 -
    OutgoingTail.finalAngular d (y, eta) ^ 2 / 2)

/-- The total energy `∫ (U² - E²/2) dX` for constant amplitude `A`. -/
@[expose] def totalEnergy (d : OutgoingTail.TailData) (A eta : ℝ) : ℝ :=
  ∫ y, energyIntegrand d A eta y

/-- The azimuthal energy after the pulse. -/
def tailEnergy (d : OutgoingTail.TailData) (eta : ℝ) : ℝ :=
  ∫ y in Ioi d.core.endpoint, Real.exp y * OutgoingTail.finalAngular d (y, eta) ^ 2

/-- The pulse end lies at positive logarithmic radius. -/
private theorem coreEndpoint_pos (c : Parameters) : 0 < c.endpoint := by
  unfold Parameters.endpoint
  linarith [c.pulseStart_pos, c.pulseLength_pos]

/-- The pulse starts before it ends. -/
theorem pulseStart_le_endpoint (c : Parameters) : c.pulseStart ≤ c.endpoint := by
  unfold Parameters.endpoint
  linarith [c.pulseLength_pos]

/-- On the reference inner interval (A.7) the energy integrand is explicit. -/
private theorem energyIntegrand_ideal (d : OutgoingTail.TailData) (A eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    energyIntegrand d A eta y = 16 * eta ^ 2 * Real.exp y -
      (d.core.P ^ 2 * shape eta ^ 2 / 2) * Real.exp ((6 / 5) * y) := by
  unfold energyIntegrand
  rw [axial_ideal d.core (fun _ ↦ A) eta hy,
    OutgoingTail.finalAngular_before d eta (hy.trans (coreEndpoint_pos d.core).le),
    angular_ideal d.core.dropLength_pos.le hy]
  cas

/-- The energy integrand is integrable over the reference inner interval. -/
private theorem energyIntegrand_integrable_ideal (d : OutgoingTail.TailData) (A eta : ℝ) :
    IntegrableOn (energyIntegrand d A eta) (Iic 0) := by
  exact IntegrableOn.congr_fun (s := Iic (0 : ℝ))
    (((integrableOn_exp_Iic 0).const_mul (16 * eta ^ 2)).sub
    ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 6 / 5) 0).const_mul
      (d.core.P ^ 2 * shape eta ^ 2 / 2)))
    (fun y hy ↦ (energyIntegrand_ideal d A eta hy).symm) measurableSet_Iic

/-- The energy integrand is integrable on every left half-line `(-∞, b]`. -/
private theorem energyIntegrand_integrable_Iic (d : OutgoingTail.TailData) (A eta : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : IntegrableOn (energyIntegrand d A eta) (Iic b) := by
  have energyIntegrand_continuous (d : OutgoingTail.TailData) (A eta : ℝ) :
      Continuous (energyIntegrand d A eta) :=
    Real.continuous_exp.mul (((axial_radial_contDiff d.core (fun _ ↦ A) eta).continuous.pow 2).sub
      ((((OutgoingTail.finalAngular_contDiff d).comp
        (contDiff_id.prodMk contDiff_const)).continuous.pow 2).div_const 2))
  rw [← Iic_union_Ioc_eq_Iic hb]
  exact (energyIntegrand_integrable_ideal d A eta).union
    (energyIntegrand_continuous d A eta).integrableOn_Ioc

/-- The whole prefix contributes `prefixEnergy`. -/
theorem energyIntegrand_integral_prefix (d : OutgoingTail.TailData) (A eta : ℝ) :
    (∫ y in Iic d.core.pulseStart, energyIntegrand d A eta y) = prefixEnergy d.core eta := by
  have energyIntegrand_prefix (d : OutgoingTail.TailData) (A eta : ℝ) {y : ℝ}
      (hy : y ≤ d.core.pulseStart) :
      energyIntegrand d A eta y =
        eta ^ 2 * (Real.exp y * dropCoefficient d.core.m y ^ 2) -
          shape eta ^ 2 * (coreEnergyWeight d.core y / 2) := by
    unfold energyIntegrand
    rw [axial_before_pulse d.core (fun _ ↦ A) eta hy,
      OutgoingTail.finalAngular_before d eta (hy.trans (pulseStart_le_endpoint d.core))]
    unfold angular coreEnergyWeight
    ring
  have energyIntegrand_integral_ideal (d : OutgoingTail.TailData) (A eta : ℝ) :
      (∫ y in Iic 0, energyIntegrand d A eta y) =
        16 * eta ^ 2 - (5 / 12) * d.core.P ^ 2 * shape eta ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ energyIntegrand_ideal d A eta hy),
      integral_sub ((integrableOn_exp_Iic 0).const_mul _)
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 6 / 5) 0).const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_Iic_zero,
      integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 6 / 5) 0]
    norm_num
    ring
  have hfin : (∫ y in (0 : ℝ)..d.core.pulseStart, energyIntegrand d A eta y) =
      eta ^ 2 * (∫ y in (0 : ℝ)..d.core.pulseStart, Real.exp y * dropCoefficient d.core.m y ^ 2) -
        shape eta ^ 2 * (∫ y in (0 : ℝ)..d.core.pulseStart, coreEnergyWeight d.core y / 2) := by
    rw [intervalIntegral.integral_congr (fun y hy ↦
        energyIntegrand_prefix d A eta ((uIcc_of_le d.core.pulseStart_pos.le ▸ hy).2)),
      intervalIntegral.integral_sub
        ((continuous_const.fun_mul (Real.continuous_exp.fun_mul
          ((dropCoefficient_contDiff d.core.m_pos).continuous.fun_pow 2))).intervalIntegrable _ _)
        ((continuous_const.fun_mul
          ((coreEnergyWeight_contDiff d.core).continuous.div_const 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hs := intervalIntegral.integral_Iic_sub_Iic
    (energyIntegrand_integrable_ideal d A eta)
    (energyIntegrand_integrable_Iic d A eta d.core.pulseStart_pos.le)
  rw [energyIntegrand_integral_ideal, hfin] at hs
  unfold prefixEnergy prefixAxialEnergy prefixAngularEnergy
  linarith

/-- On the pulse the energy integrand is the normalized pulse weight times `R_b² - 1/2`. -/
private theorem energyIntegrand_pulse (d : OutgoingTail.TailData) (A eta : ℝ) {y : ℝ}
    (hy : d.core.pulseStart ≤ y) (hy' : y ≤ d.core.endpoint) :
    energyIntegrand d A eta y = normalization d.core * shape eta ^ 2 *
      (pulseWeight d.core (y - d.core.pulseStart) *
        (pulseRatio d.core (fun _ ↦ A) (y - d.core.pulseStart, eta) ^ 2 - 1 / 2)) := by
  unfold energyIntegrand
  rw [axial_pulse d.core (fun _ ↦ A) eta hy, radialPulse_exp,
    OutgoingTail.finalAngular_before d eta hy', angular_pulse d.core eta hy]
  unfold normalization pulseWeight
  cas

/-- The pulse contributes `normalization f² / λ` times the scaled pulse energy. -/
private theorem energyIntegrand_integral_pulse (d : OutgoingTail.TailData) (A eta : ℝ) :
    (∫ y in d.core.pulseStart..d.core.endpoint, energyIntegrand d A eta y) =
      normalization d.core * shape eta ^ 2 / d.core.lam * scaledPulseEnergy d.core A eta := by
  calc
    _ = ∫ y in d.core.pulseStart..d.core.endpoint,
        normalization d.core * shape eta ^ 2 *
          (pulseWeight d.core (y - d.core.pulseStart) *
            (pulseRatio d.core (fun _ ↦ A) (y - d.core.pulseStart, eta) ^ 2 - 1 / 2)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hm := uIcc_of_le (pulseStart_le_endpoint d.core) ▸ hy
      exact energyIntegrand_pulse d A eta hm.1 hm.2
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right
          (fun t ↦ pulseWeight d.core t * (pulseRatio d.core (fun _ ↦ A) (t, eta) ^ 2 - 1 / 2))]
      simp only [Parameters.endpoint, sub_self, add_sub_cancel_left]
      unfold scaledPulseEnergy
      field_simp [d.core.lam_pos.ne']; ring_nf

/-- After the pulse `U = 0` and only the azimuthal energy remains. -/
private theorem energyIntegrand_late (d : OutgoingTail.TailData) (A eta : ℝ) {y : ℝ}
    (hy : d.core.endpoint ≤ y) :
    energyIntegrand d A eta y = -(Real.exp y * OutgoingTail.finalAngular d (y, eta) ^ 2) / 2 := by
  unfold energyIntegrand
  rw [axial_after_pulse d.core (fun _ ↦ A) eta hy]
  ring

/-- After the pulse the energy integrand is integrable: it is `-e^y (finalAngular)² / 2`. -/
private theorem energyIntegrand_integrableOn_late (d : OutgoingTail.TailData) (A eta : ℝ) :
    IntegrableOn (energyIntegrand d A eta) (Ioi d.core.endpoint) :=
  IntegrableOn.congr_fun (s := Ioi d.core.endpoint)
    ((TailEnergyBounds.energyDensity_integrable_postPulse d eta).neg.div_const 2)
    (fun _ hy ↦ (energyIntegrand_late d A eta (le_of_lt hy)).symm) measurableSet_Ioi

/-- The total energy splits into prefix, pulse and tail. -/
private theorem totalEnergy_eq (d : OutgoingTail.TailData) (A eta : ℝ) :
    totalEnergy d A eta = prefixEnergy d.core eta +
      normalization d.core * shape eta ^ 2 / d.core.lam * scaledPulseEnergy d.core A eta -
        tailEnergy d eta / 2 := by
  have hI : (∫ y in Ioi d.core.endpoint, energyIntegrand d A eta y) = -tailEnergy d eta / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ energyIntegrand_late d A eta hy.le),
      integral_div, integral_neg]
    rfl
  have hs := intervalIntegral.integral_Iic_sub_Iic
    (energyIntegrand_integrable_Iic d A eta d.core.pulseStart_pos.le)
    (energyIntegrand_integrable_Iic d A eta (coreEndpoint_pos d.core).le)
  rw [energyIntegrand_integral_prefix, energyIntegrand_integral_pulse] at hs
  unfold totalEnergy
  rw [← intervalIntegral.integral_Iic_add_Ioi
    (energyIntegrand_integrable_Iic d A eta (coreEndpoint_pos d.core).le)
    (energyIntegrand_integrableOn_late d A eta), hI]
  linarith

/-- The prefix axial energy in the normalization of (A.19). -/
@[expose]
def normalizedPrefixAxial (c : Parameters) : ℝ := c.lam * prefixAxialEnergy c / normalization c
/-- The prefix azimuthal energy in the normalization of (A.19). -/
@[expose]
def normalizedPrefixAngular (c : Parameters) : ℝ := c.lam * prefixAngularEnergy c / normalization c
/-- The tail energy in the normalization of (A.19). -/
def normalizedTail (d : OutgoingTail.TailData) (eta : ℝ) : ℝ :=
  d.core.lam * tailEnergy d eta / (2 * normalization d.core * shape eta ^ 2)

/-- The coefficient `b(η)` of `A` in the energy polynomial. -/
@[expose]
def linearTerm (c : Parameters) (eta : ℝ) : ℝ := linearCoefficient c * parameterPolynomial eta
/-- The constant term `κ(η)` of the energy polynomial. -/
def constantTerm (d : OutgoingTail.TailData) (eta : ℝ) : ℝ :=
  (constantCorrection d.core + normalizedPrefixAxial d.core) * parameterPolynomial eta ^ 2 -
    RadialSchedule.pulseEnergyDebt - normalizedPrefixAngular d.core - normalizedTail d eta

/-- The normalized energy `q A² + b(η) A + κ(η)`, whose root is the pulse amplitude. -/
@[expose] def energyPolynomial (d : OutgoingTail.TailData) (A eta : ℝ) : ℝ :=
  quadraticCoefficient d.core * A ^ 2 + linearTerm d.core eta * A + constantTerm d eta

/-- The normalized total energy is the energy polynomial. -/
theorem totalEnergy_normalized (d : OutgoingTail.TailData) (A eta : ℝ) :
    d.core.lam * totalEnergy d A eta / (normalization d.core * shape eta ^ 2) =
      energyPolynomial d A eta := by
  have hN := (normalization_pos d.core).ne'
  have hf := (shape_pos eta).ne'
  have hq : eta ^ 2 = shape eta ^ 2 * parameterPolynomial eta ^ 2 := by
    unfold shape parameterPolynomial
    field_simp [show (1 + eta ^ 2 : ℝ) ≠ 0 by positivity]
  have hpre : d.core.lam * prefixEnergy d.core eta / (normalization d.core * shape eta ^ 2) =
      normalizedPrefixAxial d.core * parameterPolynomial eta ^ 2 -
        normalizedPrefixAngular d.core := by
    unfold prefixEnergy normalizedPrefixAxial normalizedPrefixAngular
    rw [hq]
    field_simp [hN, hf]
  rw [totalEnergy_eq d A eta]
  calc
    _ = scaledPulseEnergy d.core A eta +
        d.core.lam * prefixEnergy d.core eta / (normalization d.core * shape eta ^ 2) -
        d.core.lam * tailEnergy d eta / (2 * normalization d.core * shape eta ^ 2) := by
      field_simp [hN, hf, d.core.lam_pos.ne']; ring
    _ = _ := by
      rw [hpre, scaledPulseEnergy_eq]
      unfold energyPolynomial linearTerm constantTerm normalizedTail
      ring

/-- The parameter polynomial is smooth. -/
private theorem parameterPolynomial_contDiff : ContDiff ℝ ∞ parameterPolynomial :=
  contDiff_id.mul (contDiff_const.add (contDiff_id.pow 2))

/-- The normalized tail energy is smooth in `η`. -/
private theorem normalizedTail_contDiff (d : OutgoingTail.TailData) :
    ContDiff ℝ ∞ (normalizedTail d) :=
  (contDiff_const.mul (TailEnergyBounds.postPulseEnergy_contDiff d)).div
    (contDiff_const.mul (shape_contDiff.pow 2)) (fun eta ↦ by
      exact ne_of_gt (mul_pos (mul_pos (by norm_num) (normalization_pos d.core))
        (sq_pos_of_pos (shape_pos eta))))

/-- The linear coefficient is smooth in `η`. -/
theorem linearTerm_contDiff (c : Parameters) : ContDiff ℝ ∞ (linearTerm c) :=
  contDiff_const.mul parameterPolynomial_contDiff

/-- The constant term is smooth in `η`. -/
theorem constantTerm_contDiff (d : OutgoingTail.TailData) : ContDiff ℝ ∞ (constantTerm d) :=
  (((contDiff_const.mul (parameterPolynomial_contDiff.pow 2)).sub contDiff_const).sub
    contDiff_const).sub (normalizedTail_contDiff d)

/-- A globally smooth extension of a negative constant coefficient. It
agrees with the original coefficient below `-1/5`; on the physical parameter
band the coefficient lies strictly in that region
(`CorrectedPulseAmplitude.numerical_coefficient_bounds`). -/
def negativeClamp (x : ℝ) : ℝ :=
  (1 - sigma (10 * (x + 1 / 5))) * x - sigma (10 * (x + 1 / 5)) / 10

/-- The clamp is smooth. -/
theorem negativeClamp_contDiff : ContDiff ℝ ∞ negativeClamp :=
  ((contDiff_const.sub (sigma_contDiff.comp (contDiff_const.mul
    (contDiff_id.add contDiff_const)))).mul contDiff_id).sub
      ((sigma_contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).div_const 10)

/-- The clamp is the identity on `(-∞, -1/5]`. -/
theorem negativeClamp_eq {x : ℝ} (hx : x ≤ -(1 / 5)) : negativeClamp x = x := by
  unfold negativeClamp
  rw [sigma_zero (by linarith : 10 * (x + 1 / 5) ≤ 0)]
  ring

/-- The clamp is negative. -/
theorem negativeClamp_neg (x : ℝ) : negativeClamp x < 0 := by
  by_cases hx : x ≤ -(1 / 10)
  · have h1 := sigma_le_one (10 * (x + 1 / 5))
    unfold negativeClamp
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ -(1 / 10) - x by linarith)]
  · simp only [negativeClamp, sigma_one (by linarith : 1 ≤ 10 * (x + 1 / 5))]
    norm_num

/-- The quadratic coefficient is positive. -/
theorem quadraticCoefficient_pos (c : Parameters) : 0 < quadraticCoefficient c :=
  lt_of_lt_of_le (lt_trans (by norm_num) pulseConstant_lower) (quadraticCoefficient_ge c)

/-! ## Coefficient estimates for the paper's wait duration -/

/-- The error rate `λ (1 + log (1/λ))` of (A.19) and (A.20). -/
@[expose] def logarithmicRate (lam : ℝ) : ℝ := lam * (1 + Real.log (1 / lam))

/-- `log (1/λ) ≥ 0` for the admissible `λ`. -/
theorem log_inverse_nonneg (c : Parameters) : 0 ≤ Real.log (1 / c.lam) :=
  Real.log_nonneg (one_le_one_div c.lam_pos (by linarith [c.lam_lt]))

/-- The logarithmic rate is positive. -/
theorem logarithmicRate_pos (c : Parameters) : 0 < logarithmicRate c.lam :=
  mul_pos c.lam_pos (by linarith [log_inverse_nonneg c])

/-- `λ` is at most the logarithmic rate. -/
theorem lambda_le_logarithmicRate (c : Parameters) : c.lam ≤ logarithmicRate c.lam := by
  unfold logarithmicRate
  nlinarith [mul_nonneg c.lam_pos.le (log_inverse_nonneg c)]

/-- The prefix axial energy is nonnegative. -/
theorem prefixAxialEnergy_nonneg (c : Parameters) : 0 ≤ prefixAxialEnergy c := by
  have hi := intervalIntegral.integral_nonneg_of_forall (μ := volume) c.pulseStart_pos.le
    (fun y ↦ mul_nonneg (Real.exp_pos y).le (sq_nonneg (dropCoefficient c.m y)))
  unfold prefixAxialEnergy
  linarith

/-- The prefix azimuthal energy is nonnegative. -/
theorem prefixAngularEnergy_nonneg (c : Parameters) : 0 ≤ prefixAngularEnergy c := by
  have hi := intervalIntegral.integral_nonneg_of_forall (μ := volume) c.pulseStart_pos.le
    (fun y ↦ div_nonneg (coreEnergyWeight_nonneg c y) (by norm_num : (0 : ℝ) ≤ 2))
  unfold prefixAngularEnergy
  nlinarith [sq_nonneg c.P]

/-- The normalized prefix energies before the wait length is fixed. -/
private theorem normalizedPrefix_bound_raw (c : Parameters) :
    normalizedPrefixAxial c + normalizedPrefixAngular c ≤
      c.lam * Real.exp (2 * c.lam * c.pulseStart) *
        (16 * Real.exp (Real.exp c.m) / c.P ^ 2 + 5 / 12 + c.pulseStart / 2) := by
  have prefixAngularEnergy_bound (c : Parameters) :
      prefixAngularEnergy c ≤ (5 / 12 + c.pulseStart / 2) *
        (normalization c * Real.exp (2 * c.lam * c.pulseStart)) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) c.pulseStart_pos.le
      (((coreEnergyWeight_contDiff c).continuous.div_const 2).intervalIntegrable 0 c.pulseStart)
      (continuous_const.intervalIntegrable 0 c.pulseStart)
      (fun y hy ↦ div_le_div_of_nonneg_right (prefix_weight_bound c hy.1 hy.2) (by norm_num))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    unfold prefixAngularEnergy
    nlinarith [initial_weight_bound c]
  have hN := normalization_pos c
  have hP := sq_pos_of_pos c.P_pos
  have hinv : 1 / normalization c ≤ Real.exp (2 * c.lam * c.pulseStart) / c.P ^ 2 := by
    apply (div_le_div_iff₀ hN hP).mpr
    simpa only [one_mul, mul_one, mul_comm] using initial_weight_bound c
  have hax : prefixAxialEnergy c / normalization c ≤
      (16 * Real.exp (Real.exp c.m)) * (Real.exp (2 * c.lam * c.pulseStart) / c.P ^ 2) := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul (prefixAxialEnergy_bound c) hinv (by positivity)
        (show 0 ≤ 16 * Real.exp (Real.exp c.m) by positivity)
  have hang : prefixAngularEnergy c / normalization c ≤
      (5 / 12 + c.pulseStart / 2) * Real.exp (2 * c.lam * c.pulseStart) := by
    apply (div_le_iff₀ hN).mpr
    convert! prefixAngularEnergy_bound c using 1
    ring
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hax hang) c.lam_pos.le
  unfold normalizedPrefixAxial normalizedPrefixAngular
  convert! hsum using 1 <;> ring

/-- The constant `C_pre` bounding the normalized prefix energy. -/
def prefixBoundConstant (P m : ℝ) : ℝ :=
  Real.exp ((Real.exp m + 12) / 5 + 120) *
    (16 * Real.exp (Real.exp m) / P ^ 2 + 5 / 12 + (Real.exp m + 12) / 2 + 30)

/-- The prefix constant is positive. -/
theorem prefixBoundConstant_pos (P m : ℝ) : 0 < prefixBoundConstant P m := by cas

/-- The normalized prefix energy is `O(λ (1 + log (1/λ)))`, the last estimate of (A.14). -/
theorem normalizedPrefix_bound (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) :
    normalizedPrefixAxial c + normalizedPrefixAngular c ≤
      prefixBoundConstant c.P c.m * logarithmicRate c.lam := by
  have hb : c.pulseStart = Real.exp c.m + 12 + 60 * Real.log (1 / c.lam) := by
    simp only [Parameters.pulseStart, Parameters.holdStart, Parameters.dropLength, hwait]
    ring
  have hexp : Real.exp (2 * c.lam * c.pulseStart) ≤
      Real.exp ((Real.exp c.m + 12) / 5 + 120) := by
    have hm := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr c.lam_pos)) c.lam_pos.le
    rw [mul_sub, mul_one_div_cancel c.lam_pos.ne', mul_one] at hm
    apply Real.exp_le_exp.mpr
    rw [hb]
    nlinarith [c.lam_pos, mul_nonneg (show 0 ≤ Real.exp c.m + 12 by positivity)
      (show 0 ≤ 1 / 10 - c.lam by linarith [c.lam_lt])]
  let F := 16 * Real.exp (Real.exp c.m) / c.P ^ 2 + 5 / 12 + (Real.exp c.m + 12) / 2 + 30
  have hfac : 16 * Real.exp (Real.exp c.m) / c.P ^ 2 + 5 / 12 + c.pulseStart / 2 ≤
      F * (1 + Real.log (1 / c.lam)) := by
    rw [hb]
    dsimp [F]
    nlinarith [mul_nonneg (show 0 ≤ 16 * Real.exp (Real.exp c.m) / c.P ^ 2 +
      5 / 12 + (Real.exp c.m + 12) / 2 by positivity) (log_inverse_nonneg c)]
  calc
    normalizedPrefixAxial c + normalizedPrefixAngular c ≤
        c.lam * Real.exp (2 * c.lam * c.pulseStart) *
          (16 * Real.exp (Real.exp c.m) / c.P ^ 2 + 5 / 12 + c.pulseStart / 2) :=
      normalizedPrefix_bound_raw c
    _ ≤ c.lam * Real.exp ((Real.exp c.m + 12) / 5 + 120) *
        (F * (1 + Real.log (1 / c.lam))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp c.lam_pos.le) hfac
        (by have := c.pulseStart_pos; positivity) (mul_pos c.lam_pos (Real.exp_pos _)).le
    _ = prefixBoundConstant c.P c.m * logarithmicRate c.lam := by
      dsimp [prefixBoundConstant, logarithmicRate, F]
      ring

/-- The pulse weight is at most one. -/
theorem pulseWeight_le_one (c : Parameters) {y : ℝ} (hy : 0 ≤ y) : pulseWeight c y ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith [mul_nonneg c.lam_pos.le hy]

/-- A product of two bounded functions has weighted energy on the pulse at most `13 M²`. -/
private theorem weighted_product_bound (c : Parameters) (f g : ℝ → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ y, |f y| ≤ M) (hg : ∀ y, |g y| ≤ M) :
    |c.lam * (∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * f y * g y)| ≤ 13 * M ^ 2 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := c.pulseLength) (C := M ^ 2)
    (f := fun y ↦ pulseWeight c y * f y * g y) (fun y hy ↦ by
      have hy0 : 0 ≤ y := (uIoc_of_le c.pulseLength_pos.le ▸ hy).1.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (show 0 < pulseWeight c y from Real.exp_pos _)]
      exact (mul_le_mul (mul_le_mul (pulseWeight_le_one c hy0) (hf y) (abs_nonneg _)
        (by norm_num)) (hg y) (abs_nonneg _) (by simpa using hM)).trans_eq (by ring))
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg c.pulseLength_pos.le] at hi
  rw [abs_mul, abs_of_pos c.lam_pos]
  have hmul := mul_le_mul_of_nonneg_left hi c.lam_pos.le
  have hL : c.lam * c.pulseLength = 13 := by
    dsimp [Parameters.pulseLength]
    field_simp [c.lam_pos.ne']
  nlinarith [hmul, hL]

/-- A function bounded by `M` has nonnegative weighted square energy on the pulse, at most
`13 M²`. -/
private theorem weighted_square_bound (c : Parameters) (f : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ y, |f y| ≤ M) :
    0 ≤ c.lam * (∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * f y ^ 2) ∧
      c.lam * (∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * f y ^ 2) ≤ 13 * M ^ 2 := by
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) c.pulseLength_pos.le
    (fun y ↦ mul_nonneg (Real.exp_pos (-2 * c.lam * y)).le (sq_nonneg (f y)))
  refine ⟨mul_nonneg c.lam_pos.le hn, (le_abs_self _).trans ?_⟩
  simpa only [mul_assoc, ← sq] using weighted_product_bound c f f M hM hbound hbound

/-- On `[-1, 1]` the parameter polynomial is at most `2` and its derivative at most `4`. -/
private theorem parameterPolynomial_bounds {eta : ℝ} (heta : eta ^ 2 ≤ 1) :
    |parameterPolynomial eta| ≤ 2 ∧ |deriv parameterPolynomial eta| ≤ 4 := by
  have he : |eta| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  refine ⟨parameterPolynomial_bound he, ?_⟩
  rw [(parameterPolynomial_hasDerivAt eta).deriv,
    abs_of_nonneg (by positivity : 0 ≤ 1 + 3 * eta ^ 2)]
  linarith

/-- At `e^y`, the repair of the affine debt `-(q · prefixCoefficient + A · mainMoment)` is the
affine profile with coefficients `q` and `A`. -/
private theorem repair_affineDebt_eq (c : Parameters) (q A y : ℝ) :
    LocalizedMomentRepair.repair c.exponents c.lower c.upper
        (OutgoingPulseBounds.affineDebt c q A) (Real.exp y) =
      OutgoingPulseBounds.affineProfile c q A y := by
  unfold LocalizedMomentRepair.repair OutgoingPulseBounds.affineProfile
    OutgoingPulseBounds.affineCoefficients
  apply Finset.sum_congr rfl
  intro j _
  rw [OutgoingPulseBounds.bump_log_translate]

/-- The prefix repair is the affine profile with coefficients `1` and `0`. -/
private theorem prefixRepair_eq_affineProfile (c : Parameters) (y : ℝ) :
    prefixRepair c y = OutgoingPulseBounds.affineProfile c 1 0 y := by
  rw [← repair_affineDebt_eq]
  unfold prefixRepair OutgoingPulseBounds.affineDebt
  simp only [one_mul, zero_mul, add_zero]

/-- The amplitude repair is the affine profile with coefficients `0` and `1`. -/
private theorem amplitudeRepair_eq_affineProfile (c : Parameters) (y : ℝ) :
    amplitudeRepair c y = OutgoingPulseBounds.affineProfile c 0 1 y := by
  rw [← repair_affineDebt_eq]
  unfold amplitudeRepair OutgoingPulseBounds.affineDebt
  simp only [one_mul, zero_mul, zero_add]

/-- Both repair bumps are bounded by `C e^{-1/(4λ)}`, the estimate (A.15). -/
private theorem repairBasis_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120) (y : ℝ) :
    |prefixRepair c y| ≤ OutgoingPulseBounds.correctionJetBound c.P c.m 0 *
        Real.exp (-(1 / (4 * c.lam))) ∧
      |amplitudeRepair c y| ≤ OutgoingPulseBounds.correctionJetBound c.P c.m 0 *
        Real.exp (-(1 / (4 * c.lam))) := by
  rw [prefixRepair_eq_affineProfile, amplitudeRepair_eq_affineProfile]
  constructor
  · simpa using OutgoingPulseBounds.affineProfile_jet_bound c hsmall 1 0 0 y
  · simpa using OutgoingPulseBounds.affineProfile_jet_bound c hsmall 0 1 0 y

/-- The constant bounding the energy of the repair bumps. -/
def correctionEnergyConstant (P m : ℝ) : ℝ :=
  104 * OutgoingPulseBounds.correctionJetBound P m 0 ^ 2

/-- The repair energy constant is positive. -/
private theorem correctionEnergyConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < correctionEnergyConstant P m := by
  unfold correctionEnergyConstant
  exact mul_pos (by norm_num) (sq_pos_of_pos (OutgoingPulseBounds.correctionJetBound_pos hP m 0))

/-- The repair bumps change `q`, `b` and `c` by `O(λ)`. -/
private theorem correctionEnergy_bounds (c : Parameters) (hsmall : c.lam ≤ 1 / 120) :
    0 ≤ quadraticCoefficient c - pulseConstant ∧
      quadraticCoefficient c - pulseConstant ≤ correctionEnergyConstant c.P c.m * c.lam ∧
      |linearCoefficient c| ≤ correctionEnergyConstant c.P c.m * c.lam ∧
      0 ≤ constantCorrection c ∧
      constantCorrection c ≤ correctionEnergyConstant c.P c.m * c.lam := by
  have exp_inverse_bound {lam : ℝ} (hlam : 0 < lam) :
      Real.exp (-(1 / (4 * lam))) ^ 2 ≤ 4 * lam := by
    have hlin : Real.exp (-(1 / (4 * lam))) ≤ 4 * lam := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), ← one_div]
      linarith [Real.add_one_le_exp (1 / (4 * lam))]
    exact (pow_le_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) two_ne_zero).trans hlin
  let M := OutgoingPulseBounds.correctionJetBound c.P c.m 0 * Real.exp (-(1 / (4 * c.lam)))
  have hM : 0 ≤ M := mul_nonneg (OutgoingPulseBounds.correctionJetBound_pos c.P_pos c.m 0).le
    (Real.exp_pos _).le
  have h0 : ∀ y, |prefixRepair c y| ≤ M := fun y ↦ (repairBasis_bound c hsmall y).1
  have h1 : ∀ y, |amplitudeRepair c y| ≤ M := fun y ↦ (repairBasis_bound c hsmall y).2
  have hb0 := weighted_square_bound c (prefixRepair c) M hM h0
  have hb1 := weighted_square_bound c (amplitudeRepair c) M hM h1
  have hcross := weighted_product_bound c (amplitudeRepair c) (prefixRepair c) M hM h1 h0
  have hlin : linearCoefficient c = 2 * (c.lam *
      ∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * amplitudeRepair c y * prefixRepair c y) := by
    unfold linearCoefficient
    rw [mul_assoc]
    congr 2
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    unfold amplitudeShape
    linear_combination pulseWeight c y * mainPulse_mul_prefixRepair c y
  have hqeq : quadraticCoefficient c - pulseConstant =
      c.lam * ∫ y in (0 : ℝ)..c.pulseLength, pulseWeight c y * amplitudeRepair c y ^ 2 := by
    rw [quadraticCoefficient_eq]
    ring
  rw [← hqeq] at hb1
  have hlarge : 26 * M ^ 2 ≤ correctionEnergyConstant c.P c.m * c.lam := by
    have he := mul_le_mul_of_nonneg_left (exp_inverse_bound c.lam_pos)
      (sq_nonneg (OutgoingPulseBounds.correctionJetBound c.P c.m 0))
    dsimp [M, correctionEnergyConstant]
    nlinarith
  have hq : 13 * M ^ 2 ≤ 26 * M ^ 2 := by nlinarith [sq_nonneg M]
  refine ⟨hb1.1, hb1.2.trans (hq.trans hlarge), ?_, hb0.1, hb0.2.trans (hq.trans hlarge)⟩
  rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 2)).trans
    (by nlinarith [hlarge])

/-- One constant that dominates every error term in the energy polynomial. -/
def errorConstant (P m : ℝ) : ℝ :=
  1 + prefixBoundConstant P m + correctionEnergyConstant P m +
    2 * OutgoingTail.flattenLength + 4 * TailEnergyBounds.tailConstant

/-- The error constant is positive. -/
theorem errorConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < errorConstant P m := by
  unfold errorConstant
  linarith [prefixBoundConstant_pos P m, correctionEnergyConstant_pos hP m,
    OutgoingTail.flattenLength_pos, TailEnergyBounds.tailConstant_pos]

/-- The error constant dominates each individual constant. -/
private theorem errorConstant_ge {P : ℝ} (hP : 0 < P) (m : ℝ) :
    prefixBoundConstant P m ≤ errorConstant P m ∧
      correctionEnergyConstant P m ≤ errorConstant P m ∧
      TailEnergyBounds.tailConstant / 2 ≤ errorConstant P m ∧
      OutgoingTail.flattenLength + 2 * TailEnergyBounds.tailConstant ≤ errorConstant P m := by
  unfold errorConstant
  have hp := prefixBoundConstant_pos P m
  have hc := correctionEnergyConstant_pos hP m
  have hf := OutgoingTail.flattenLength_pos
  have ht := TailEnergyBounds.tailConstant_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The error scale `C λ (1 + log (1/λ))` of (A.19). -/
@[expose] def errorScale (c : Parameters) : ℝ := errorConstant c.P c.m * logarithmicRate c.lam

/-- Bounds on the integral coefficients. This proposition is proved
from the explicit schedule in `energy_error_bounds`. -/
structure EnergyErrorBounds (d : OutgoingTail.TailData) (eta e : ℝ) : Prop where
  /-- The common energy-error allowance is nonnegative. -/
  scale_nonneg : 0 ≤ e
  /-- The quadratic coefficient exceeds the pulse constant by at most `e`. -/
  quadratic_error : quadraticCoefficient d.core - pulseConstant ≤ e
  /-- The linear energy coefficient has absolute value at most `e`. -/
  linear_error : |linearCoefficient d.core| ≤ e
  /-- The constant energy correction is nonnegative. -/
  correction_nonneg : 0 ≤ constantCorrection d.core
  /-- The constant energy correction is at most `e`. -/
  correction_error : constantCorrection d.core ≤ e
  /-- The normalized axial prefix energy is nonnegative. -/
  prefix_axial_nonneg : 0 ≤ normalizedPrefixAxial d.core
  /-- The normalized axial prefix energy is at most `e`. -/
  prefix_axial_error : normalizedPrefixAxial d.core ≤ e
  /-- The normalized angular prefix energy is nonnegative. -/
  prefix_angular_nonneg : 0 ≤ normalizedPrefixAngular d.core
  /-- The normalized angular prefix energy is at most `e`. -/
  prefix_angular_error : normalizedPrefixAngular d.core ≤ e
  /-- The normalized tail energy is nonnegative. -/
  tail_nonneg : 0 ≤ normalizedTail d eta
  /-- The normalized tail energy is at most `e`. -/
  tail_error : normalizedTail d eta ≤ e

/-- The constructed profile satisfies `EnergyErrorBounds` at scale `errorScale`. -/
theorem energy_error_bounds (d : OutgoingTail.TailData)
    (hsmall : d.core.lam ≤ 1 / 120) (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (eta : ℝ) (heta : eta ^ 2 ≤ 1) : EnergyErrorBounds d eta (errorScale d.core) := by
  have normalizedTail_bound (d : OutgoingTail.TailData) (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
      normalizedTail d eta ≤ (TailEnergyBounds.tailConstant / 2) * logarithmicRate d.core.lam := by
    have h := TailEnergyBounds.normalized_postPulseEnergy_le d eta heta
    unfold normalizedTail logarithmicRate normalization
    change d.core.lam * TailEnergyBounds.postPulseEnergy d eta /
      (2 * (Real.exp d.core.pulseStart * pulseAmplitude d.core ^ 2) * shape eta ^ 2) ≤ _
    convert! div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
  obtain ⟨_, hq, hl, hc0, hc⟩ := correctionEnergy_bounds d.core hsmall
  have hC := errorConstant_ge d.core.P_pos d.core.m
  have hrate := logarithmicRate_pos d.core
  have hcorr : correctionEnergyConstant d.core.P d.core.m * d.core.lam ≤ errorScale d.core :=
    (mul_le_mul_of_nonneg_left (lambda_le_logarithmicRate d.core)
      (correctionEnergyConstant_pos d.core.P_pos d.core.m).le).trans
      (mul_le_mul_of_nonneg_right hC.2.1 hrate.le)
  have hpre : normalizedPrefixAxial d.core + normalizedPrefixAngular d.core ≤ errorScale d.core :=
    (normalizedPrefix_bound d.core hwait).trans (mul_le_mul_of_nonneg_right hC.1 hrate.le)
  have hN := normalization_pos d.core
  have hax : 0 ≤ normalizedPrefixAxial d.core :=
    div_nonneg (mul_nonneg d.core.lam_pos.le (prefixAxialEnergy_nonneg d.core)) hN.le
  have han : 0 ≤ normalizedPrefixAngular d.core :=
    div_nonneg (mul_nonneg d.core.lam_pos.le (prefixAngularEnergy_nonneg d.core)) hN.le
  have htail : 0 ≤ normalizedTail d eta := div_nonneg
    (mul_nonneg d.core.lam_pos.le (TailEnergyBounds.postPulseEnergy_nonneg d eta)) (by positivity)
  exact ⟨(mul_pos (errorConstant_pos d.core.P_pos d.core.m) hrate).le, hq.trans hcorr,
    hl.trans hcorr, hc0, hc.trans hcorr, hax, by linarith, han, by linarith, htail,
    (normalizedTail_bound d eta heta).trans (mul_le_mul_of_nonneg_right hC.2.2.1 hrate.le)⟩

/-- Keep the error scale symbolic so numerical bounds share one analytic proof. -/
private theorem coefficient_bounds_of_error (d : OutgoingTail.TailData) (eta e : ℝ)
    (heta : eta ^ 2 ≤ 1) (h : EnergyErrorBounds d eta e) :
    pulseConstant ≤ quadraticCoefficient d.core ∧ quadraticCoefficient d.core ≤ pulseConstant + e ∧
      |linearTerm d.core eta| ≤ 2 * e ∧
      -RadialSchedule.pulseEnergyDebt - 2 * e ≤ constantTerm d eta ∧
      constantTerm d eta ≤ 8 * e - RadialSchedule.pulseEnergyDebt := by
  have hq := parameterPolynomial_bounds heta
  have hq2 : parameterPolynomial eta ^ 2 ≤ 4 := by cega
  have hprod0 : 0 ≤
      (constantCorrection d.core + normalizedPrefixAxial d.core) * parameterPolynomial eta ^ 2 :=
    mul_nonneg (add_nonneg h.correction_nonneg h.prefix_axial_nonneg) (sq_nonneg _)
  have hprod :
      (constantCorrection d.core + normalizedPrefixAxial d.core) * parameterPolynomial eta ^ 2 ≤
        8 * e := by
    have hm := mul_le_mul (add_le_add h.correction_error h.prefix_axial_error) hq2
      (sq_nonneg (parameterPolynomial eta)) (by linarith [h.scale_nonneg])
    nlinarith
  have hb : |linearTerm d.core eta| ≤ e * 2 := by
    unfold linearTerm
    rw [abs_mul]
    exact mul_le_mul h.linear_error hq.1 (abs_nonneg _) h.scale_nonneg
  refine ⟨quadraticCoefficient_ge d.core, ?_, by linarith only [hb], ?_, ?_⟩
  · linarith only [h.quadratic_error]
  · unfold constantTerm
    linarith [h.prefix_angular_error, h.tail_error]
  · unfold constantTerm
    linarith [h.prefix_angular_nonneg, h.tail_nonneg]

/-- Numerical brackets for `q`, `b` and `κ` once the error scale is at most `1/1000`. -/
theorem numerical_coefficient_bounds (d : OutgoingTail.TailData) (eta e : ℝ)
    (heta : eta ^ 2 ≤ 1) (h : EnergyErrorBounds d eta e) (he : e ≤ 1 / 1000) :
    2450492 / 10000000 ≤ quadraticCoefficient d.core ∧
      quadraticCoefficient d.core ≤ 246052 / 1000000 ∧
      |linearTerm d.core eta| ≤ 1 / 500 ∧
      -(63 / 250) ≤ constantTerm d eta ∧ constantTerm d eta ≤ -(241999 / 1000000) := by
  obtain ⟨ha, ha', hb, hc, hc'⟩ := coefficient_bounds_of_error d eta e heta h
  have hD := RadialSchedule.pulse_energy_debt_bounds_tight
  refine ⟨pulseConstant_lower.le.trans ha, ?_, ?_, ?_, ?_⟩ <;>
    linarith [pulseConstant_upper]

/-- The `η`-derivative of the normalized tail energy is at most the error scale. -/
theorem normalizedTail_derivative_bound (d : OutgoingTail.TailData) (eta : ℝ)
    (heta : eta ^ 2 ≤ 1) : |deriv (normalizedTail d) eta| ≤ errorScale d.core := by
  have he : normalizedTail d = (fun t ↦ TailEnergyBounds.normalizedPostPulseEnergy d t / 2) := by
    funext t
    unfold normalizedTail TailEnergyBounds.normalizedPostPulseEnergy normalization
    rw [show tailEnergy d t = TailEnergyBounds.postPulseEnergy d t from rfl]
    ring
  have hd := (((TailEnergyBounds.normalizedPostPulseEnergy_contDiff d).differentiable
    (by simp) eta).hasDerivAt.div_const 2).deriv
  rw [he, hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := TailEnergyBounds.abs_deriv_normalizedPostPulseEnergy_le d eta heta
  have hC := (errorConstant_ge d.core.P_pos d.core.m).2.2.2
  calc
    _ ≤ (OutgoingTail.flattenLength + 2 * TailEnergyBounds.tailConstant) *
        logarithmicRate d.core.lam := by
      unfold logarithmicRate
      nlinarith
    _ ≤ errorScale d.core := mul_le_mul_of_nonneg_right hC (logarithmicRate_pos d.core).le

/-- The `η`-derivatives of `b` and `κ` are `O(e)`, the input to (A.20). -/
theorem coefficient_derivative_bounds (d : OutgoingTail.TailData) (eta e : ℝ)
    (heta : eta ^ 2 ≤ 1) (h : EnergyErrorBounds d eta e)
    (hT : |deriv (normalizedTail d) eta| ≤ e) :
    |deriv (linearTerm d.core) eta| ≤ 4 * e ∧ |deriv (constantTerm d) eta| ≤ 33 * e := by
  have constantTerm_hasDerivAt (d : OutgoingTail.TailData) (eta : ℝ) :
      HasDerivAt (constantTerm d)
        (2 * (constantCorrection d.core + normalizedPrefixAxial d.core) *
          parameterPolynomial eta * (1 + 3 * eta ^ 2) - deriv (normalizedTail d) eta) eta := by
    have hd := (((((parameterPolynomial_hasDerivAt eta).pow 2).const_mul
      (constantCorrection d.core + normalizedPrefixAxial d.core)).sub_const
        RadialSchedule.pulseEnergyDebt).sub_const (normalizedPrefixAngular d.core)).sub
          (((normalizedTail_contDiff d).differentiable (by simp) eta).hasDerivAt)
    convert! hd using 1
    ring
  have linearTerm_hasDerivAt (c : Parameters) (eta : ℝ) :
      HasDerivAt (linearTerm c) (linearCoefficient c * (1 + 3 * eta ^ 2)) eta :=
    (parameterPolynomial_hasDerivAt eta).const_mul _
  have hq := parameterPolynomial_bounds heta
  have hq' : 0 ≤ 1 + 3 * eta ^ 2 := by positivity
  have hq4 : 1 + 3 * eta ^ 2 ≤ 4 := by linarith
  have hsum : 0 ≤ constantCorrection d.core + normalizedPrefixAxial d.core :=
    add_nonneg h.correction_nonneg h.prefix_axial_nonneg
  have hsum' : constantCorrection d.core + normalizedPrefixAxial d.core ≤ 2 * e := by
    linarith [h.correction_error, h.prefix_axial_error]
  constructor
  · rw [(linearTerm_hasDerivAt d.core eta).deriv, abs_mul, abs_of_nonneg hq']
    have hm := mul_le_mul h.linear_error hq4 hq' h.scale_nonneg
    nlinarith
  · rw [(constantTerm_hasDerivAt d eta).deriv]
    calc
      _ ≤ |2 * (constantCorrection d.core + normalizedPrefixAxial d.core) *
          parameterPolynomial eta * (1 + 3 * eta ^ 2)| + |deriv (normalizedTail d) eta| :=
        abs_sub _ _
      _ ≤ 32 * e + e := by
        apply add_le_add _ hT
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hsum, abs_of_nonneg hq']
        have hm := mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hsum' (by norm_num : (0 : ℝ) ≤ 2)) hq.1
            (abs_nonneg _) (by linarith [h.scale_nonneg])) hq4 hq'
              (by linarith [h.scale_nonneg])
        nlinarith
      _ = 33 * e := by ring

/-- For every constant `C`, small `λ` gives `C λ (1 + log (1/λ)) ≤ 1/1000`. -/
theorem exists_rate_threshold (C : ℝ) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ lam : ℝ, 0 < lam → lam < delta →
      C * logarithmicRate lam ≤ 1 / 1000 := by
  have logarithmicRate_tendsto_zero : Tendsto logarithmicRate (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left inf_le_left
    have hl : Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1)
    have h := hid.sub hl
    convert! h using 1
    · funext x
      simp only [logarithmicRate, one_div, Real.log_inv]
      ring
    · simp
  have ht := logarithmicRate_tendsto_zero.const_mul C
  have he : ∀ᶠ lam in 𝓝[>] (0 : ℝ), C * logarithmicRate lam < 1 / 1000 :=
    ht.eventually (gt_mem_nhds (by norm_num : C * (0 : ℝ) < 1 / 1000))
  obtain ⟨delta, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨delta, hd, fun lam hl hu ↦ (hsub ⟨hl, hu⟩).le⟩

/-- The axial profile at `η` depends on the amplitude function only through its value at `η`. -/
theorem axial_eq_of_amplitude_eq (c : Parameters) (amp₁ amp₂ : ℝ → ℝ) (eta y : ℝ)
    (hamp : amp₁ eta = amp₂ eta) : axial c amp₁ (y, eta) = axial c amp₂ (y, eta) := by
  have hd : debt c amp₁ eta = debt c amp₂ eta := by
    funext i
    simp only [debt, hamp]
  have hc : correction c amp₁ eta (Real.exp (y - c.pulseStart)) =
      correction c amp₂ eta (Real.exp (y - c.pulseStart)) := by
    unfold correction
    rw [hd]
  simp only [axial, pulseRatio, hamp, hc]

/-! ## The same equality in the radial variable -/

/-- The energy integrand is integrable on the whole line. -/
theorem energyIntegrand_integrable (d : OutgoingTail.TailData) (A eta : ℝ) :
    Integrable (energyIntegrand d A eta) := by
  have h := (energyIntegrand_integrable_Iic d A eta (coreEndpoint_pos d.core).le).union
    (energyIntegrand_integrableOn_late d A eta)
  simpa only [Iic_union_Ioi, integrableOn_univ] using h

end NavierStokes.PulseAmplitude
