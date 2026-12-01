/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Pulse.Amplitude
public import NavierStokes.Profiles.Outgoing.ResetEnergyBounds
import Core.Algebra.QuadraticRoots

/-!
# Pulse amplitude after the angular-moment reset

The angular moment correction of Appendix A.3 changes `E` after the pulse, so the energy identity
(A.8) must be solved with the reset azimuthal profile `UniformAngularReset.correctedAngular`. The
reset only shifts the constant term of the energy polynomial of `PulseAmplitude` by `energyShift`,
and `energyShift_bounds` shows the shift is of the same order as the other errors.

`amplitude` is the positive root of `q A² + b A + negativeClamp κ = 0`. The clamp keeps the
discriminant positive, so the root formula is smooth everywhere and agrees with the energy root
wherever `κ ≤ -1/5`. `amplitude_spec_of_bounds` places the root in `(0.985, 1.021)`, inside the
paper's bracket `[0.9, 1.2]`, and `amplitude_derivative_bound` gives (A.20) with constant `79`.
`amplitude_spec` packages smoothness, the bracket, the vanishing energy, the derivative bound and
the uniqueness of the root for a reset witness at small combined scale.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.3: the root of (A.19) with the angular correction, and the bound (A.20).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset

namespace NavierStokes.CorrectedPulseAmplitude

/-- The energy integrand `X (U² - E²/2)` with the reset azimuthal profile. -/
@[expose] def energyIntegrand (d : TailData) (c : ℝ → Coeff) (A eta y : ℝ) : ℝ :=
  Real.exp y * (axial d.core (fun _ ↦ A) (y, eta) ^ 2 - correctedAngular d c (y, eta) ^ 2 / 2)

/-- The total energy with the reset azimuthal profile, for constant amplitude `A`. -/
@[expose] def totalEnergy (d : TailData) (c : ℝ → Coeff) (A eta : ℝ) : ℝ :=
  ∫ y, energyIntegrand d c A eta y

/-- The reset integrand is the uncorrected one minus half the reset density. -/
private theorem energyIntegrand_eq (d : TailData) (c : ℝ → Coeff) (A eta y : ℝ) :
    energyIntegrand d c A eta y = PulseAmplitude.energyIntegrand d A eta y -
      ResetEnergyBounds.resetDensity d c eta y / 2 := by
  unfold energyIntegrand PulseAmplitude.energyIntegrand ResetEnergyBounds.resetDensity
  ring

/-- The reset energy integrand is integrable. -/
theorem energyIntegrand_integrable (d : TailData) (c : ℝ → Coeff) (A eta : ℝ) :
    Integrable (energyIntegrand d c A eta) := by
  rw [funext (energyIntegrand_eq d c A eta)]
  exact (PulseAmplitude.energyIntegrand_integrable d A eta).sub
    ((ResetEnergyBounds.resetDensity_integrable d c eta).div_const 2)

/-- The shift of the constant term caused by the angular-moment reset. -/
def energyShift (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  ResetEnergyBounds.normalizedResetEnergy d c eta / 2

/-- The constant term `κ(η)` of the energy polynomial after the reset. -/
def constantTerm (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  PulseAmplitude.constantTerm d eta - energyShift d c eta

/-- The normalized energy `q A² + b(η) A + κ(η)` after the reset. -/
def energyPolynomial (d : TailData) (c : ℝ → Coeff) (A eta : ℝ) : ℝ :=
  PulseAmplitude.quadraticCoefficient d.core * A ^ 2 +
    PulseAmplitude.linearTerm d.core eta * A + constantTerm d c eta

/-- The normalized reset energy is the reset energy polynomial: the reset total energy is the
uncorrected one minus half the reset energy. -/
private theorem totalEnergy_normalized (d : TailData) (c : ℝ → Coeff) (A eta : ℝ) :
    d.core.lam * totalEnergy d c A eta / (PulseAmplitude.normalization d.core * shape eta ^ 2) =
      energyPolynomial d c A eta := by
  have hE : totalEnergy d c A eta =
      PulseAmplitude.totalEnergy d A eta - ResetEnergyBounds.resetEnergy d c eta / 2 := by
    unfold totalEnergy
    simp_rw [energyIntegrand_eq]
    rw [integral_sub (PulseAmplitude.energyIntegrand_integrable d A eta)
      ((ResetEnergyBounds.resetDensity_integrable d c eta).div_const 2), integral_div]
    rfl
  rw [hE, mul_sub, sub_div, PulseAmplitude.totalEnergy_normalized]
  unfold energyPolynomial constantTerm energyShift PulseAmplitude.energyPolynomial
    ResetEnergyBounds.normalizedResetEnergy ResetEnergyBounds.pulseNormalization
        PulseAmplitude.normalization
  ring

/-- The reset shift is smooth in `η` for smooth reset coefficients. -/
private theorem energyShift_contDiff (d : TailData) {c : ℝ → Coeff} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (energyShift d c) :=
  (ResetEnergyBounds.normalizedResetEnergy_contDiff d hc).div_const 2

/-- The reset constant term is smooth in `η`. -/
theorem constantTerm_contDiff (d : TailData) {c : ℝ → Coeff} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (constantTerm d c) :=
  (PulseAmplitude.constantTerm_contDiff d).sub (energyShift_contDiff d hc)

/-- The discriminant of the clamped energy polynomial. -/
def discriminant (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  PulseAmplitude.linearTerm d.core eta ^ 2 - 4 * PulseAmplitude.quadraticCoefficient d.core *
    PulseAmplitude.negativeClamp (constantTerm d c eta)

/-- The clamped discriminant is positive, since the clamp is negative and `q > 0`. -/
private theorem discriminant_pos (d : TailData) (c : ℝ → Coeff) (eta : ℝ) :
    0 < discriminant d c eta := by
  unfold discriminant
  have ha := PulseAmplitude.quadraticCoefficient_pos d.core
  have hc := PulseAmplitude.negativeClamp_neg (constantTerm d c eta)
  nlinarith [sq_nonneg (PulseAmplitude.linearTerm d.core eta), mul_neg_of_pos_of_neg ha hc]

/-- The pulse amplitude: the positive root of the clamped energy polynomial. -/
@[expose] def amplitude (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  (-PulseAmplitude.linearTerm d.core eta + Real.sqrt (discriminant d c eta)) /
    (2 * PulseAmplitude.quadraticCoefficient d.core)

/-- The pulse amplitude is smooth in `η`. -/
theorem amplitude_contDiff (d : TailData) {c : ℝ → Coeff} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (amplitude d c) := by
  have hd : ContDiff ℝ ∞ (discriminant d c) :=
    ((PulseAmplitude.linearTerm_contDiff d.core).pow 2).sub (contDiff_const.mul
      (PulseAmplitude.negativeClamp_contDiff.comp (constantTerm_contDiff d hc)))
  exact ((PulseAmplitude.linearTerm_contDiff d.core).neg.add
    (hd.sqrt (fun eta ↦ (discriminant_pos d c eta).ne'))).div_const _

/-- The pulse amplitude is positive. -/
theorem amplitude_pos (d : TailData) (c : ℝ → Coeff) (eta : ℝ) : 0 < amplitude d c eta := by
  have ha := PulseAmplitude.quadraticCoefficient_pos d.core
  have hc := PulseAmplitude.negativeClamp_neg (constantTerm d c eta)
  have hd := Real.sq_sqrt (discriminant_pos d c eta).le
  have hs := Real.sqrt_nonneg (discriminant d c eta)
  have hb : PulseAmplitude.linearTerm d.core eta < Real.sqrt (discriminant d c eta) := by
    dsimp only [discriminant] at hd hs ⊢
    nlinarith [mul_neg_of_pos_of_neg ha hc]
  exact div_pos (by linarith) (mul_pos (by norm_num) ha)

/-- Where `κ ≤ -1/5` the clamp is inactive, so the amplitude solves the energy polynomial itself. -/
private theorem amplitude_energy_equation (d : TailData) (c : ℝ → Coeff) (eta : ℝ)
    (hc : constantTerm d c eta ≤ -(1 / 5)) : energyPolynomial d c (amplitude d c eta) eta = 0 := by
  have hs : Real.sqrt (discriminant d c eta) ^ 2 = PulseAmplitude.linearTerm d.core eta ^ 2 -
      4 * PulseAmplitude.quadraticCoefficient d.core * constantTerm d c eta := by
    rw [Real.sq_sqrt (discriminant_pos d c eta).le, discriminant, PulseAmplitude.negativeClamp_eq
        hc]
  unfold energyPolynomial amplitude
  field_simp [(PulseAmplitude.quadraticCoefficient_pos d.core).ne']
  linear_combination hs

/-- Where `κ ≤ -1/5` the amplitude makes the total energy vanish, the first identity of (A.8). -/
theorem amplitude_totalEnergy_zero (d : TailData) (c : ℝ → Coeff) (eta : ℝ)
    (hc : constantTerm d c eta ≤ -(1 / 5)) : totalEnergy d c (amplitude d c eta) eta = 0 := by
  have h := totalEnergy_normalized d c (amplitude d c eta) eta
  rw [amplitude_energy_equation d c eta hc] at h
  simpa [d.core.lam_pos.ne', (PulseAmplitude.normalization_pos d.core).ne',
    (shape_pos eta).ne'] using h

/-- The error constant enlarged to absorb the reset with coefficient size `K`. -/
def combinedConstant (P m K : ℝ) : ℝ := PulseAmplitude.errorConstant P m + 36 * K + 1
/-- The combined error scale `C λ (1 + log (1/λ))`. -/
@[expose] def combinedScale (d : TailData) (K : ℝ) : ℝ :=
  combinedConstant d.core.P d.core.m K * PulseAmplitude.logarithmicRate d.core.lam

/-- The combined constant is positive. -/
theorem combinedConstant_pos {P : ℝ} (hP : 0 < P) (m K : ℝ) (hK : 0 < K) :
    0 < combinedConstant P m K := by
  unfold combinedConstant
  linarith [PulseAmplitude.errorConstant_pos hP m]

/-- The uncorrected error scale is at most the combined one. -/
private theorem errorScale_le_combinedScale (d : TailData) (K : ℝ) (hK : 0 < K) :
    PulseAmplitude.errorScale d.core ≤ combinedScale d K := by
  apply mul_le_mul_of_nonneg_right _ (PulseAmplitude.logarithmicRate_pos d.core).le
  unfold combinedConstant
  linarith

/-- The reset shift and its `η`-derivative are bounded by the combined scale. -/
theorem energyShift_bounds {d : TailData} {K : ℝ} (w : ResetWitness d K) (eta : ℝ)
    (heta : eta ^ 2 ≤ 1) :
    |energyShift d w.coefficients eta| ≤ combinedScale d K ∧
      |deriv (energyShift d w.coefficients) eta| ≤ combinedScale d K := by
  -- The coefficient bound `‖c η‖ ≤ K λ²⁸` with `λ > 0` forces `0 ≤ K`.
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (w.coefficient_bound eta))
    (pow_pos d.core.lam_pos _)
  have h0 := ResetEnergyBounds.normalizedResetEnergy_abs_le w eta heta
  have h1 := ResetEnergyBounds.normalizedResetEnergy_deriv_abs_le w eta heta
  have hpow : d.core.lam ^ (29 : ℕ) ≤ d.core.lam :=
    pow_le_of_le_one d.core.lam_pos.le (by linarith [d.core.lam_lt]) (by norm_num)
  have hcap : 36 * K * d.core.lam ^ (29 : ℕ) ≤ combinedScale d K := by
    calc
      _ ≤ 36 * K * d.core.lam := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 36 * K * PulseAmplitude.logarithmicRate d.core.lam :=
        mul_le_mul_of_nonneg_left (PulseAmplitude.lambda_le_logarithmicRate d.core) (by positivity)
      _ ≤ combinedScale d K := by
        apply mul_le_mul_of_nonneg_right _ (PulseAmplitude.logarithmicRate_pos d.core).le
        unfold combinedConstant
        linarith [PulseAmplitude.errorConstant_pos d.core.P_pos d.core.m]
  have hd := (((ResetEnergyBounds.normalizedResetEnergy_contDiff d w.smooth).differentiable
    (by simp) eta).hasDerivAt.div_const 2).deriv
  constructor
  · unfold energyShift
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg hK (pow_nonneg d.core.lam_pos.le (29 : ℕ))]
  · change |deriv (fun t ↦ ResetEnergyBounds.normalizedResetEnergy d w.coefficients t / 2) eta| ≤ _
    rw [hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith

/-- The uncorrected error bounds persist at the combined scale. -/
theorem uncorrected_error_bounds (d : TailData) (K : ℝ) (hK : 0 < K)
    (hsmall : d.core.lam ≤ 1 / 120) (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (eta : ℝ) (heta : eta ^ 2 ≤ 1) :
        PulseAmplitude.EnergyErrorBounds d eta (combinedScale d K) := by
  have h := PulseAmplitude.energy_error_bounds d hsmall hwait eta heta
  have hm := errorScale_le_combinedScale d K hK
  exact ⟨h.scale_nonneg.trans hm, h.quadratic_error.trans hm, h.linear_error.trans hm,
    h.correction_nonneg, h.correction_error.trans hm, h.prefix_axial_nonneg,
    h.prefix_axial_error.trans hm, h.prefix_angular_nonneg, h.prefix_angular_error.trans hm,
    h.tail_nonneg, h.tail_error.trans hm⟩

/-- Sharp numerical brackets for `q`, `b` and `κ` after the reset, for error scale at most `1/1000`.
-/
private theorem numerical_coefficient_bounds_certified (d : TailData) (c : ℝ → Coeff) (eta e : ℝ)
    (heta : eta ^ 2 ≤ 1) (h : PulseAmplitude.EnergyErrorBounds d eta e)
    (hshift : |energyShift d c eta| ≤ e) (he : e ≤ 1 / 1000) :
    2450492 / 10000000 ≤ PulseAmplitude.quadraticCoefficient d.core ∧
      PulseAmplitude.quadraticCoefficient d.core ≤ 246052 / 1000000 ∧
      |PulseAmplitude.linearTerm d.core eta| ≤ 1 / 500 ∧
      -(253 / 1000) ≤ constantTerm d c eta ∧
      constantTerm d c eta ≤ -(240999 / 1000000) := by
  obtain ⟨ha, ha', hb, hc, hc'⟩ :=
    PulseAmplitude.numerical_coefficient_bounds d eta e heta h he
  obtain ⟨hsl, hsu⟩ := abs_le.mp hshift
  refine ⟨ha, ha', hb, ?_, ?_⟩ <;> unfold constantTerm <;>
    linarith only [hc, hc', hsl, hsu, he]

/-- The brackets of `numerical_coefficient_bounds_certified`, rounded to the form used by the heat
construction. -/
theorem numerical_coefficient_bounds (d : TailData) (c : ℝ → Coeff) (eta e : ℝ)
    (heta : eta ^ 2 ≤ 1) (h : PulseAmplitude.EnergyErrorBounds d eta e)
    (hshift : |energyShift d c eta| ≤ e) (he : e ≤ 1 / 1000) :
    1 / 5 ≤ PulseAmplitude.quadraticCoefficient d.core ∧
      PulseAmplitude.quadraticCoefficient d.core ≤ 13 / 50 ∧
      |PulseAmplitude.linearTerm d.core eta| ≤ 1 / 100 ∧
      -(13 / 50) ≤ constantTerm d c eta ∧ constantTerm d c eta ≤ -(23 / 100) := by
  obtain ⟨ha, ha', hb, hc, hc'⟩ := numerical_coefficient_bounds_certified d c eta e heta h hshift he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ha, ha', hb, hc, hc']

/-- Under the numerical brackets, the amplitude lies in `(0.985, 1.021)` and makes the total energy
vanish. -/
private theorem amplitude_spec_of_bounds (d : TailData) (c : ℝ → Coeff) (eta e : ℝ)
    (heta : eta ^ 2 ≤ 1) (h : PulseAmplitude.EnergyErrorBounds d eta e)
    (hshift : |energyShift d c eta| ≤ e) (he : e ≤ 1 / 1000) :
    985 / 1000 < amplitude d c eta ∧ amplitude d c eta < 1021 / 1000 ∧
      totalEnergy d c (amplitude d c eta) eta = 0 := by
  obtain ⟨ha, ha', hb, hconst, hconst'⟩ :=
    numerical_coefficient_bounds_certified d c eta e heta h hshift he
  have hneg : constantTerm d c eta ≤ -(1 / 5) := by linarith only [hconst']
  have heq := amplitude_energy_equation d c eta hneg
  have ha0 := (PulseAmplitude.quadraticCoefficient_pos d.core).le
  have hc0 : constantTerm d c eta < 0 := by linarith only [hconst']
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  refine ⟨?_, ?_, amplitude_totalEnergy_zero d c eta hneg⟩
  · apply (Core.QuadraticRoot.lt_root_iff ha0 hc0 (amplitude_pos d c eta) heq
      (by norm_num : (0 : ℝ) ≤ 985 / 1000)).mpr
    nlinarith only [ha', hbu, hconst']
  · apply (Core.QuadraticRoot.root_lt_iff ha0 hc0 (amplitude_pos d c eta) heq
      (by norm_num : (0 : ℝ) ≤ 1021 / 1000)).mpr
    nlinarith only [ha, hbl, hconst]

/-- The reset shifts the constant coefficient by at most one error scale.
The resulting discriminant still gives a denominator of at least `0.486`. -/
private theorem amplitude_derivative_bound (d : TailData) {c : ℝ → Coeff}
    (hc : ContDiff ℝ ∞ c) (eta e : ℝ) (heta : eta ^ 2 ≤ 1)
    (h : PulseAmplitude.EnergyErrorBounds d eta e) (hshift : |energyShift d c eta| ≤ e)
    (he : e ≤ 1 / 1000) (hT : |deriv (PulseAmplitude.normalizedTail d) eta| ≤ e)
    (hs : |deriv (energyShift d c) eta| ≤ e) : |deriv (amplitude d c) eta| ≤ 79 * e := by
  obtain ⟨ha, _, _, _, hconst⟩ := numerical_coefficient_bounds_certified d c eta e heta h hshift he
  obtain ⟨_, hr', _⟩ := amplitude_spec_of_bounds d c eta e heta h hshift he
  obtain ⟨hdb, hdc0⟩ := PulseAmplitude.coefficient_derivative_bounds d eta e heta h hT
  have hdc : |deriv (constantTerm d c) eta| ≤ 34 * e := by
    have hd :=
        (((PulseAmplitude.constantTerm_contDiff d).differentiable (by simp) eta).hasDerivAt).sub
      (((energyShift_contDiff d hc).differentiable (by simp) eta).hasDerivAt)
    change HasDerivAt (constantTerm d c) _ eta at hd
    rw [hd.deriv]
    linarith [abs_sub (deriv (PulseAmplitude.constantTerm d) eta) (deriv (energyShift d c) eta)]
  have hroot := amplitude_energy_equation d c eta
    (show constantTerm d c eta ≤ -(1 / 5) by linarith only [hconst])
  have ha0 := (PulseAmplitude.quadraticCoefficient_pos d.core).le
  have hprod := mul_le_mul ha
    (show (240999 / 1000000 : ℝ) ≤ -constantTerm d c eta by linarith only [hconst])
    (by norm_num : (0 : ℝ) ≤ 240999 / 1000000) ha0
  have hden := Core.QuadraticRoot.slope_lower_bound (δ := 486 / 1000) ha0
    (show constantTerm d c eta < 0 by linarith only [hconst]) (amplitude_pos d c eta) hroot
    (by nlinarith only [hprod])
  have hneg : constantTerm d c eta < -(1 / 5) := by linarith only [hconst]
  have hid : (2 * PulseAmplitude.quadraticCoefficient d.core * amplitude d c eta +
        PulseAmplitude.linearTerm d.core eta) * deriv (amplitude d c) eta +
      deriv (PulseAmplitude.linearTerm d.core) eta * amplitude d c eta +
        deriv (constantTerm d c) eta = 0 := by
    let F : ℝ → ℝ := fun t ↦ energyPolynomial d c (amplitude d c t) t
    have he : F =ᶠ[𝓝 eta] (fun _ ↦ 0) := by
      filter_upwards [(isOpen_lt (constantTerm_contDiff d hc).continuous continuous_const).mem_nhds
        hneg] with t ht
      exact amplitude_energy_equation d c t ht.le
    have hz : deriv F eta = 0 := by rw [he.deriv_eq]; exact deriv_const _ _
    have hA := ((amplitude_contDiff d hc).differentiable (by simp) eta).hasDerivAt
    have hb := ((PulseAmplitude.linearTerm_contDiff d.core).differentiable (by simp) eta).hasDerivAt
    have hcc := ((constantTerm_contDiff d hc).differentiable (by simp) eta).hasDerivAt
    have hd := (((hA.pow 2).const_mul (PulseAmplitude.quadraticCoefficient d.core)).add
      (hb.mul hA)).add hcc
    change HasDerivAt F _ eta at hd
    rw [hd.deriv] at hz
    convert! hz using 1
    ring
  have hbound := Core.QuadraticRoot.abs_implicit_derivative_le
    (show |amplitude d c eta| ≤ 1021 / 1000 by
      simpa only [abs_of_pos (amplitude_pos d c eta)] using hr'.le)
    (by norm_num : (0 : ℝ) < 486 / 1000) hden hdb hdc hid
  linarith only [hbound, h.scale_nonneg]

/-- The energy integrand `U² - E²/2` in the physical radius `X`. -/
@[expose]
def radialEnergyIntegrand (d : TailData) (c : ℝ → Coeff) (amp : ℝ → ℝ) (eta XR X : ℝ) : ℝ :=
  axial d.core amp (Real.log (X / XR), eta) ^ 2 -
      correctedAngular d c (Real.log (X / XR), eta) ^ 2 / 2

/-- The logarithmic radial coordinate `y ↦ X_R e^y` is an injective differentiable map onto
`(0, ∞)`, and it turns the radial energy integrand into `X_R` times the logarithmic one. -/
private theorem radialCoordinate (d : TailData) (c : ℝ → Coeff) (amp : ℝ → ℝ)
    (eta XR : ℝ) (hXR : 0 < XR) :
    (∀ y ∈ (univ : Set ℝ), HasDerivWithinAt (fun y ↦ XR * Real.exp y) (XR * Real.exp y) univ y) ∧
      InjOn (fun y : ℝ ↦ XR * Real.exp y) univ ∧
      (fun y : ℝ ↦ XR * Real.exp y) '' univ = Ioi 0 ∧
      (fun y ↦ |XR * Real.exp y| • radialEnergyIntegrand d c amp eta XR (XR * Real.exp y)) =
        (fun y ↦ XR * energyIntegrand d c (amp eta) eta y) := by
  refine ⟨fun y _ ↦ ((Real.hasDerivAt_exp y).const_mul XR).hasDerivWithinAt,
    fun x _ y _ h ↦ Real.exp_injective (mul_left_cancel₀ hXR.ne' h), ?_, ?_⟩
  · ext X
    constructor
    · rintro ⟨y, _, rfl⟩
      exact mul_pos hXR (Real.exp_pos _)
    · intro hX
      refine ⟨Real.log (X / XR), mem_univ _, ?_⟩
      dsimp only
      rw [Real.exp_log (div_pos hX hXR)]
      field_simp [hXR.ne']
  · funext y
    have hlog : Real.log (XR * Real.exp y / XR) = y := by cas
    simp only [radialEnergyIntegrand, hlog, abs_of_pos (mul_pos hXR (Real.exp_pos _)), smul_eq_mul,
      energyIntegrand]
    rw [PulseAmplitude.axial_eq_of_amplitude_eq d.core amp (fun _ ↦ amp eta) eta y rfl]
    ring

/-- The physical energy integrand is integrable on `(0, ∞)`. -/
theorem radialEnergy_integrable (d : TailData) (c : ℝ → Coeff) (amp : ℝ → ℝ)
    (eta XR : ℝ) (hXR : 0 < XR) :
    IntegrableOn (radialEnergyIntegrand d c amp eta XR) (Ioi 0) := by
  obtain ⟨hd, hinj, himg, htr⟩ := radialCoordinate d c amp eta XR hXR
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj
    (radialEnergyIntegrand d c amp eta XR)
  rw [himg, htr, integrableOn_univ] at h
  exact h.mpr ((energyIntegrand_integrable d c (amp eta) eta).const_mul XR)

/-- The physical energy integral is `X_R` times the logarithmic one. -/
theorem radialEnergy_integral (d : TailData) (c : ℝ → Coeff) (amp : ℝ → ℝ)
    (eta XR : ℝ) (hXR : 0 < XR) :
    (∫ X in Ioi 0, radialEnergyIntegrand d c amp eta XR X) =
        XR * totalEnergy d c (amp eta) eta := by
  obtain ⟨hd, hinj, himg, htr⟩ := radialCoordinate d c amp eta XR hXR
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj
    (radialEnergyIntegrand d c amp eta XR)
  rwa [himg, htr, setIntegral_univ, integral_const_mul] at h

/-- For a reset witness at small combined scale, the amplitude is smooth, lies in
`(0.985, 1.021)`, makes the energy vanish and has `η`-derivative at most `79` times the combined
scale. No root or sign change of the scalar amplitude is assumed. -/
theorem amplitude_spec {d : TailData} {K : ℝ} (w : ResetWitness d K) (hK : 0 < K)
    (hsmall : d.core.lam ≤ 1 / 120) (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hscale : combinedScale d K ≤ 1 / 1000) :
    ContDiff ℝ ∞ (amplitude d w.coefficients) ∧ ∀ eta : ℝ, eta ^ 2 ≤ 1 →
      985 / 1000 < amplitude d w.coefficients eta ∧ amplitude d w.coefficients eta < 1021 / 1000 ∧
      totalEnergy d w.coefficients (amplitude d w.coefficients eta) eta = 0 ∧
      |deriv (amplitude d w.coefficients) eta| ≤ 79 * combinedScale d K ∧
      (∀ A ∈ Icc (9 / 10 : ℝ) (6 / 5), totalEnergy d w.coefficients A eta = 0 →
        A = amplitude d w.coefficients eta) := by
  have amplitude_unique (d : TailData) (c : ℝ → Coeff) (eta e : ℝ)
      (heta : eta ^ 2 ≤ 1) (h : PulseAmplitude.EnergyErrorBounds d eta e)
      (hshift : |energyShift d c eta| ≤ e) (he : e ≤ 1 / 1000)
      (A : ℝ) (hA : A ∈ Icc (9 / 10 : ℝ) (6 / 5)) (hz : totalEnergy d c A eta = 0) :
      A = amplitude d c eta := by
    have hr := amplitude_spec_of_bounds d c eta e heta h hshift he
    have hn := totalEnergy_normalized d c A eta
    rw [hz, mul_zero, zero_div] at hn
    have hn' := totalEnergy_normalized d c (amplitude d c eta) eta
    rw [hr.2.2, mul_zero, zero_div] at hn'
    have hmono : StrictMonoOn (fun A ↦ energyPolynomial d c A eta) (Ici (9 / 10 : ℝ)) := by
      obtain ⟨ha, _, hb, _, _⟩ := numerical_coefficient_bounds_certified d c eta e heta h hshift he
      intro A hA B hB hAB
      have hsum : 0 ≤ A + B := by simp only [mem_Ici] at hA hB; linarith
      have hm := mul_le_mul_of_nonneg_right ha hsum
      have hcoef : 0 < PulseAmplitude.quadraticCoefficient d.core * (A + B) +
          PulseAmplitude.linearTerm d.core eta := by
        linarith only [hm, mem_Ici.mp hA, hAB, (abs_le.mp hb).1]
      have hp := mul_pos (sub_pos.mpr hAB) hcoef
      change PulseAmplitude.quadraticCoefficient d.core * A ^ 2 +
          PulseAmplitude.linearTerm d.core eta * A + constantTerm d c eta <
        PulseAmplitude.quadraticCoefficient d.core * B ^ 2 +
          PulseAmplitude.linearTerm d.core eta * B + constantTerm d c eta
      nlinarith only [hp]
    exact hmono.injOn hA.1 (lt_trans (by norm_num) hr.1).le
      (hn.symm.trans hn')
  refine ⟨amplitude_contDiff d w.smooth, fun eta heta ↦ ?_⟩
  have h := uncorrected_error_bounds d K hK hsmall hwait eta heta
  have hs := energyShift_bounds w eta heta
  have hr := amplitude_spec_of_bounds d w.coefficients eta
    (combinedScale d K) heta h hs.1 hscale
  have hT :=
      (PulseAmplitude.normalizedTail_derivative_bound d eta heta).trans
        (errorScale_le_combinedScale d K hK)
  exact ⟨hr.1, hr.2.1, hr.2.2,
    amplitude_derivative_bound d w.smooth eta (combinedScale d K) heta h hs.1 hscale hT hs.2,
    fun A hA hz ↦
        amplitude_unique d w.coefficients eta (combinedScale d K) heta h hs.1 hscale A hA hz⟩

end NavierStokes.CorrectedPulseAmplitude
