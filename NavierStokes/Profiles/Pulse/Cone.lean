/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Profiles.Matching.ShapedWaitBounds

public import NavierStokes.Profiles.Pulse.ConeFields

/-!
# The pulse contribution to the outgoing stress cone

The stress cone condition for the outgoing profile holds across the pulse window of Appendix A.5.
The proof uses the expansions of the pulse fields. The axial history error is bounded through the
energy moments, the angular lag is divided out near the equator, and the shaped wait supplies the
angular equilibrium error. All component errors are bounded by `componentConstant * coneRate lam`,
where `coneRate lam = lam + sqrt lam (1 + log (1 / lam))` tends to zero, and strict numerical
margins absorb them. One small-parameter threshold is chosen after the prefix and the reset
constant, so it serves every reset witness.

## Main definitions

* `coneRate`: the rate `lam + sqrt lam (1 + log (1 / lam))` of the component errors.
* `PulseConeAt`: the numerical cone margins at a point.

## Main results

* `PulseConeAt.true_criterion`: the numerical cone margins imply the true cone criterion.
* `exists_corrected_pulse_threshold`: one threshold serving every reset witness. The numerical
  margins are stable under small errors and every component error is bounded by
  `componentConstant * coneRate lam`, which gives the pulse cone for a smooth amplitude with the
  proved size and derivative rate, and then for the corrected amplitude.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5, the pulse: the admissible stress cone, from (A.28) to (A.30).
-/

public section

noncomputable section

namespace NavierStokes.PulseCone

open Set Filter MeasureTheory
open scoped Topology ContDiff
open OutgoingSchedule OutgoingPulseBounds PulseLag
open PulseEnergyHistory (forceConstant forceConstant_pos forcing_abs_bound pulse_U_eq)
open OutgoingEntranceCone (shapeGradient)

open OutgoingHistories
open OutgoingTail (TailData)
open UniformAngularReset (ResetWitness)

variable {d : TailData} {K : ℝ}

/-! ## Strict numerical margins, stable under quantified errors -/

/-- The error budget `2 eps (M + F + 1) + eps (2 F + 1) / 2 + 2 lam (M + 1) ^ 2` of the numerical
cone margins. -/
noncomputable def coneErrorBudget (F M eps lam : ℝ) : ℝ :=
  2 * eps * (M + F + 1) + eps * (2 * F + 1) / 2 + 2 * lam * (M + 1) ^ 2

/-- A numerical perturbation lemma for the cone margins. The profile estimates of the pulse
window supply both errors and the small budget. -/
private theorem perturbed_cone_margins {lam R C Z b v eps F M : ℝ}
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) (heps : 0 ≤ eps) (heps' : eps ≤ 1)
    (hR : 0 ≤ R) (hR' : R ≤ F) (hC : 0 ≤ C) (hC' : C ≤ 2001 / 1000)
    (hZ : Z ≤ 6 / 5) (hmain : |2 * R - C * Z| ≤ M)
    (hb : |b + R| ≤ eps) (hv : |v - (2 * R - C * Z)| ≤ eps)
    (hbudget : coneErrorBudget F M eps lam ≤ 1 / 100) :
    b * v ≤ 74 / 100 ∧
      2 * b * v + b ^ 2 / (2 + 2 * lam) + 2 * lam * v ^ 2 ≤ 168 / 100 := by
  have hF : 0 ≤ F := by linarith
  have ideal_cross_bound {R C Z : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
      (hC' : C ≤ 2001 / 1000) (hZ : Z ≤ 6 / 5) :
      -R * (2 * R - C * Z) ≤ -2 * R ^ 2 + (241 / 100) * R := by
    have hc := mul_le_mul_of_nonneg_left hZ hC
    have hcz : C * Z ≤ 241 / 100 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hcz hR
    nlinarith
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hvabs : |v| ≤ M + 1 := by linarith [abs_sub_abs_le_abs_sub v (2 * R - C * Z)]
  have hcross : |b * v + R * (2 * R - C * Z)| ≤ eps * (M + F + 1) := by
    rw [show b * v + R * (2 * R - C * Z) = (b + R) * v - R * (v - (2 * R - C * Z)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hR]
    linarith [mul_le_mul hb hvabs (abs_nonneg v) heps, mul_le_mul hR' hv (abs_nonneg _) hF]
  have hsq : b ^ 2 ≤ R ^ 2 + eps * (2 * F + 1) := by nlinarith
  have hvsq := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hvabs).1 (abs_le.mp hvabs).2)
    (show 0 ≤ 2 * lam by linarith)
  have hideal := ideal_cross_bound hR hC hC' hZ
  have hnonneg₁ : 0 ≤ eps * (2 * F + 1) / 2 := by positivity
  have hnonneg₂ : 0 ≤ 2 * lam * (M + 1) ^ 2 := by positivity
  dsimp [coneErrorBudget] at hbudget
  have hcrossBound : b * v ≤ -2 * R ^ 2 + (241 / 100) * R + eps * (M + F + 1) := by grind
  constructor
  · linarith [sq_nonneg (R - 241 / 400)]
  · have hdiv : b ^ 2 / (2 + 2 * lam) ≤ R ^ 2 / 2 + eps * (2 * F + 1) / 2 :=
      (div_le_div_of_nonneg_left (sq_nonneg b) (by norm_num : (0 : ℝ) < 2) (by linarith)).trans
        (by linarith only [hsq])
    linarith [sq_nonneg (R - 241 / 350)]

/-! ## The axial history error is derived from moments -/

/-- During the pulse the weight `W` is close to one. -/
private theorem W_pulse_error_bound (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    |1 - W d amp (d.core.pulseStart + y, eta)| ≤
      4 * averageConstant d.core.P d.core.m * E w (d.core.pulseStart + y, eta) := by
  have hid : 1 - W d amp (d.core.pulseStart + y, eta) = E w (d.core.pulseStart + y, eta) *
      ((2 * (1 / 2 - d.h) * eta - (1 - eta ^ 2) * shapeGradient eta) *
          normalizedLag d.core amp eta y +
        (1 - eta ^ 2) * deriv (fun t ↦ normalizedLag d.core amp t y) eta) := by
    rw [W_formula d, Ubar_pulse w amp eta hy', Ubar_parameter_pulse w ha eta hy hy']
    dsimp only [Prod.snd, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor]
    ring
  have hdata := pulse_data_bounds d.core hwait hsmall
    ((ha.differentiable (by simp) eta).hasDerivAt) heta hamp hamp' hy
  obtain ⟨hcoef, hd, _⟩ := geometric_coefficient_bounds d.h_pos.le d.h_lt_half.le heta
  have h₁ := mul_le_mul hcoef hdata.2.1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have h₂ := mul_le_mul hd hdata.2.2 (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h₁ h₂
  have hs := abs_add_le
    ((2 * (1 / 2 - d.h) * eta - (1 - eta ^ 2) * shapeGradient eta) * normalizedLag d.core amp eta y)
    ((1 - eta ^ 2) * deriv (fun t ↦ normalizedLag d.core amp t y) eta)
  rw [hid, abs_mul, abs_of_pos (E_pos w _)]
  have hm :
      |(2 * (1 / 2 - d.h) * eta - (1 - eta ^ 2) * shapeGradient eta) *
        normalizedLag d.core amp eta y +
      (1 - eta ^ 2) * deriv (fun t ↦ normalizedLag d.core amp t y) eta| ≤
          4 * averageConstant d.core.P d.core.m := by linarith
  convert! mul_le_mul_of_nonneg_left hm (E_pos w _).le using 1
  ring

/-- Scalar bound on the normalized axial error from the bounds on its factors. -/
private theorem normalized_axial_bound {E u R a b c S Seta P Peta M F Ks Kp Kpe : ℝ}
    (hE : 0 ≤ E) (hu : |u| ≤ M) (hR : |R| ≤ F)
    (ha : |a| ≤ 2) (hb : |b| ≤ 1) (hc : |c| ≤ 4)
    (hS : |S| ≤ Ks) (hSe : |Seta| ≤ Ks) (hP : |P| ≤ Kp) (hPe : |Peta| ≤ Kpe) :
    |E * (u * R + a * S - b * Seta + c * P - b * Peta)| ≤ E * (M * F + 3 * Ks + 4 * Kp + Kpe) := by
  have huR := mul_le_mul hu hR (abs_nonneg R) ((abs_nonneg u).trans hu)
  have haS := mul_le_mul ha hS (abs_nonneg S) (by norm_num : (0 : ℝ) ≤ 2)
  have hbSe := mul_le_mul hb hSe (abs_nonneg Seta) zero_le_one
  have hcP := mul_le_mul hc hP (abs_nonneg P) (by norm_num : (0 : ℝ) ≤ 4)
  have hbPe := mul_le_mul hb hPe (abs_nonneg Peta) zero_le_one
  rw [← abs_mul] at huR haS hbSe hcP hbPe
  have hs : |u * R + a * S - b * Seta + c * P - b * Peta| ≤ M * F + 3 * Ks + 4 * Kp + Kpe := by
    linarith [abs_add_le (u * R) (a * S), abs_sub (u * R + a * S) (b * Seta),
      abs_add_le (u * R + a * S - b * Seta) (c * P),
      abs_sub (u * R + a * S - b * Seta + c * P) (b * Peta)]
  rw [abs_mul, abs_of_nonneg hE]
  exact mul_le_mul_of_nonneg_left hs hE

/-- The constant in the axial history error bound. -/
noncomputable def axialErrorConstant (P m : ℝ) : ℝ := energyConstant P m *
  (24 * averageConstant P m * forceConstant P m +
    3 * PulseEnergyHistory.historyConstant P m * Real.exp 26 + 4 *
        FuturePressureBounds.envelopeConstant)

/-- The axial error constant is positive. -/
private theorem axialErrorConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < axialErrorConstant P m := by
  have he := energyConstant_pos hP m
  have hm := averageConstant_pos hP m
  have hf := forceConstant_pos hP m
  have hh := PulseEnergyHistory.historyConstant_pos P m
  have hp := FuturePressureBounds.envelopeConstant_pos
  dsimp [axialErrorConstant]
  positivity

/-- The axial history error is bounded by `axialErrorConstant` times a power of `lam`. -/
private theorem axialHistoryError_bound (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    |axialHistoryError w amp eta y| ≤ axialErrorConstant d.core.P d.core.m * d.core.lam ^ 29 := by
  let p := (d.core.pulseStart + y, eta)
  have hE : 0 < E w p := E_pos w p
  have hX : 0 < X p := X_pos p
  have hEsq : 0 < E w p ^ 2 := sq_pos_of_pos hE
  have hden : 0 < X p * E w p ^ 2 := mul_pos hX hEsq
  have hdata := pulse_data_bounds d.core hwait hsmall
    ((ha.differentiable (by simp) eta).hasDerivAt) heta hamp hamp' hy
  have hW := W_pulse_error_bound w hwait hsmall ha heta hamp hamp' hy hy'
  have hS := PulseEnergyHistory.pulse_history_bounds w ha hwait hsmall heta hamp hamp' hy hy'
  have hP := pulse_pressure_bounds w heta hy hy'
  have hcoef := geometric_coefficient_bounds d.h_pos.le d.h_lt_half.le heta
  have ha' : |4 * d.h * eta| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos d.h_pos]
    have h := mul_le_mul d.h_lt_half.le heta (abs_nonneg eta) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith
  have hc' : |4 * (1 / 2 + d.h) * eta| ≤ 4 := by grind
  have hw' : |(1 - W d amp p) / E w p| ≤ 4 * averageConstant d.core.P d.core.m := by
    rw [abs_div, abs_of_pos hE]
    exact (div_le_iff₀ hE).mpr hW
  have hs' : |S w amp p / (X p * E w p ^ 2)| ≤
      PulseEnergyHistory.historyConstant d.core.P d.core.m * Real.exp 26 / d.core.lam := by
    rw [abs_div, abs_of_pos hden]
    exact hS.1
  have hse' : |dEta (S w amp) p / (X p * E w p ^ 2)| ≤
      PulseEnergyHistory.historyConstant d.core.P d.core.m * Real.exp 26 / d.core.lam := by
    rw [abs_div, abs_of_pos hden]
    exact hS.2
  have hp' : |Pi w p / E w p ^ 2| ≤ FuturePressureBounds.envelopeConstant / 2 := by
    rw [abs_div, abs_of_pos hEsq]
    exact (div_le_iff₀ hEsq).mpr hP.1
  have hpe' : |dEta (Pi w) p / E w p ^ 2| ≤ 2 * FuturePressureBounds.envelopeConstant := by
    rw [abs_div, abs_of_pos hEsq, div_le_iff₀ hEsq]
    exact hP.2.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (mul_nonneg zero_le_two FuturePressureBounds.envelopeConstant_pos.le) heta) hEsq.le)
  have hid : axialHistoryError w amp eta y = E w p *
      (((1 - W d amp p) / E w p) * pulseRatio d.core amp (y, eta) +
        (4 * d.h * eta) * (S w amp p / (X p * E w p ^ 2)) -
        (1 - eta ^ 2) * (dEta (S w amp) p / (X p * E w p ^ 2)) +
        (4 * (1 / 2 + d.h) * eta) * (Pi w p / E w p ^ 2) -
        (1 - eta ^ 2) * (dEta (Pi w) p / E w p ^ 2)) := by
    unfold axialHistoryError
    dsimp only [p] at *
    field_simp [hE.ne', hX.ne']; ring
  have hb := normalized_axial_bound hE.le hw' hdata.1 ha' hcoef.2.1 hc' hs' hse' hp' hpe'
  rw [← hid] at hb
  let A := 24 * averageConstant d.core.P d.core.m * forceConstant d.core.P d.core.m +
    4 * FuturePressureBounds.envelopeConstant
  let B := 3 * PulseEnergyHistory.historyConstant d.core.P d.core.m * Real.exp 26
  have hA : 0 ≤ A := by
    have hm := averageConstant_pos d.core.P_pos d.core.m
    have hf := forceConstant_pos d.core.P_pos d.core.m
    have hp := FuturePressureBounds.envelopeConstant_pos
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by
    have hh := PulseEnergyHistory.historyConstant_pos d.core.P d.core.m
    dsimp [B]
    positivity
  have hb' : |axialHistoryError w amp eta y| ≤ E w p * (A + B / d.core.lam) := by grind
  have hAB : A + B / d.core.lam ≤ (A + B) / d.core.lam := by
    rw [add_div]
    gcongr
    exact le_div_self hA d.core.lam_pos (by linarith [d.core.lam_lt])
  have he : E w p ≤ energyConstant d.core.P d.core.m * d.core.lam ^ 30 := by
    rw [E_before w eta (by dsimp [Parameters.endpoint]; linarith)]
    exact pulse_angular_small d.core hwait eta hy
  calc
    _ ≤ E w p * (A + B) / d.core.lam := by
      simpa only [mul_div_assoc] using hb'.trans (mul_le_mul_of_nonneg_left hAB hE.le)
    _ ≤ (energyConstant d.core.P d.core.m * d.core.lam ^ 30) * (A + B) / d.core.lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (add_nonneg hA hB))
          d.core.lam_pos.le
    _ = axialErrorConstant d.core.P d.core.m * d.core.lam ^ 29 := by
      have hc : axialErrorConstant d.core.P d.core.m =
          energyConstant d.core.P d.core.m * (A + B) := by
        dsimp [axialErrorConstant, A, B]
        ring
      rw [hc]
      field_simp [d.core.lam_pos.ne']

/-! ## Division by the angular lag near the equator -/

/-- A denominator above half the equilibrium numerator is positive, with reciprocal at most `4 /
lam`. -/
private theorem denominator_bounds (d : TailData) {eta Q : ℝ} (heta : |eta| ≤ 1)
    (hQ : equilibriumNumerator d eta / 2 ≤ Q) :
    0 < Q ∧ 1 / Q ≤ 4 / d.core.lam ∧ |eta| / Q ≤ 4 / Real.sqrt d.core.lam := by
  have hA := (pulse_geometric_bounds d heta).2
  have hQpos : 0 < Q := by nlinarith [d.core.lam_pos, sq_nonneg eta]
  have hs := Real.sqrt_pos.mpr d.core.lam_pos
  have hs₂ := Real.sq_sqrt d.core.lam_pos.le
  refine ⟨hQpos, ?_, ?_⟩
  · apply (div_le_div_iff₀ hQpos d.core.lam_pos).mpr
    nlinarith [sq_nonneg eta]
  · apply (div_le_div_iff₀ hQpos hs).mpr
    nlinarith [sq_nonneg (Real.sqrt d.core.lam - |eta| / 2), sq_abs eta]

/-- The constant `18 * forceConstant + 3 * derivativeConstant` bounding the main direction. -/
noncomputable def mainDirectionBound (P m : ℝ) : ℝ :=
  18 * forceConstant P m + 3 * derivativeConstant P m

/-- The main direction bound is positive. -/
private theorem mainDirectionBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < mainDirectionBound P m := by
  have hf := forceConstant_pos hP m
  have hd := derivativeConstant_pos hP m
  dsimp [mainDirectionBound]
  positivity

/-- The pulse ratio is bounded by `6 * forceConstant`. -/
private theorem pulseRatio_abs_le (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (amp : ℝ → ℝ) {eta : ℝ} (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (y : ℝ) :
    |pulseRatio c amp (y, eta)| ≤ 6 * forceConstant c.P c.m := by
  rw [← forcing_eq_pulseRatio]
  apply (forcing_abs_bound c hsmall _ _ y).trans
  have hsum : |parameterPolynomial eta| + |amp eta| ≤ 6 := by
    linarith [parameterPolynomial_bound heta]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsum (forceConstant_pos c.P_pos c.m).le

/-- The main direction term is bounded by `mainDirectionBound`. -/
private theorem mainDirection_abs_le (d : TailData)
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000)
    {amp : ℝ → ℝ} {eta : ℝ} (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (y : ℝ) :
    |mainDirection d amp eta y| ≤ mainDirectionBound d.core.P d.core.m := by
  have hc := derivativeCoefficient_le d hsmall hh eta
  have hc₀ := derivativeCoefficient_nonneg d eta
  have hR := pulseRatio_abs_le d.core (by linarith) amp heta hamp y
  have hZ := scaledPulse_deriv_abs_le d.core (by linarith) amp heta hamp y
  have hr₀ : 0 ≤ (1 - d.core.lam) / decay d.core :=
    div_nonneg (by linarith [d.core.lam_lt]) (decay_pos d.core).le
  have hr : (1 - d.core.lam) / decay d.core ≤ 3 := by
    apply (div_le_iff₀ (decay_pos d.core)).mpr
    dsimp [decay]
    linarith [d.core.lam_lt]
  have h₁ := mul_le_mul hr hR (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have h₂ := mul_le_mul (hc.trans (by norm_num : (2001 / 1000 : ℝ) ≤ 3)) hZ
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  rw [mainDirection]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hr₀, abs_of_nonneg hc₀]
  dsimp [mainDirectionBound]
  nlinarith

/-- Scalar bound on the remainder of a quotient `N / Q` against its model `q`. -/
private theorem quotient_remainder_bound
    {N Q q B C D eta e m H eQ eE eM eH BM I J : ℝ}
    (hQ : 0 < Q) (hid : N = q * B + C * e - D * eta * m + H)
    (hC : |C| ≤ 1) (hD : |D| ≤ 1) (hq : |Q - q| ≤ eQ)
    (he : |e| ≤ eE) (hm : |m| ≤ eM) (hH : |H| ≤ eH) (hB : |B| ≤ BM)
    (hI : 1 / Q ≤ I) (hJ : |eta| / Q ≤ J) :
    |N / Q - B| ≤ I * (eQ * BM + eE + eH) + J * eM := by
  have hq' : |q - Q| ≤ eQ := by simpa only [abs_sub_comm] using hq
  have ht₁ := mul_le_mul hq' hB (abs_nonneg B) ((abs_nonneg _).trans hq')
  have ht₂ := mul_le_mul hC he (abs_nonneg e) zero_le_one
  have hDeta : |D * eta| ≤ |eta| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hD (abs_nonneg eta)
  have ht₃ := mul_le_mul hDeta hm (abs_nonneg m) (abs_nonneg eta)
  rw [← abs_mul] at ht₁ ht₂ ht₃
  have hs : |(q - Q) * B + C * e + H - D * eta * m| ≤
      eQ * BM + eE + eH + |eta| * eM := by
    linarith [abs_add_le ((q - Q) * B) (C * e), abs_add_le ((q - Q) * B + C * e) H,
      abs_sub ((q - Q) * B + C * e + H) (D * eta * m)]
  have heq : N / Q - B = ((q - Q) * B + C * e + H - D * eta * m) / Q := by grind
  rw [heq, abs_div, abs_of_pos hQ]
  have hA : 0 ≤ eQ * BM + eE + eH := by grind
  calc
    _ ≤ (eQ * BM + eE + eH + |eta| * eM) / Q := div_le_div_of_nonneg_right hs hQ.le
    _ = (eQ * BM + eE + eH) * (1 / Q) + eM * (|eta| / Q) := by ring
    _ ≤ (eQ * BM + eE + eH) * I + eM * J := add_le_add
      (mul_le_mul_of_nonneg_left hI hA)
      (mul_le_mul_of_nonneg_left hJ ((abs_nonneg _).trans hm))
    _ = _ := by ring

/-- A quantified division step retaining every error term. Its two
angular-lag hypotheses are supplied by the shaped-wait estimate. -/
private theorem directionRatio_error_bound (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y Cq : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength)
    (hQlow : equilibriumNumerator d eta / 2 ≤ Qs w amp (d.core.pulseStart + y, eta))
    (hQerr : |Qs w amp (d.core.pulseStart + y, eta) - angularEquilibrium d eta| ≤
        Cq * d.core.lam ^ 28) :
    |directionRatio w amp (d.core.pulseStart + y, eta) - mainDirection d amp eta y| ≤
      (4 / d.core.lam) * (Cq * d.core.lam ^ 28 * mainDirectionBound d.core.P d.core.m +
        fullLagBound d.core.P d.core.m * d.core.lam ^ 2 + axialErrorConstant d.core.P d.core.m *
            d.core.lam ^ 29) +
      (4 / Real.sqrt d.core.lam) * (3 * mainBound * |deriv amp eta| +
        parameterLagConstant d.core.P d.core.m * d.core.lam ^ 2) := by
  have hden := denominator_bounds d heta hQlow
  have hdata := fullError_bounds_of_amplitude_bounds d.core hwait (by linarith)
    ((ha.differentiable (by simp) eta).hasDerivAt) heta hamp hamp' hy
  have hmp := normalizedLag_parameter_fine_bound d.core hwait (by linarith)
    ((ha.differentiable (by simp) eta).hasDerivAt) heta hamp' hy
  have hH := axialHistoryError_bound w hwait (by linarith) ha heta hamp hamp' hy hy'
  have hB := mainDirection_abs_le d hsmall hh heta hamp y
  have hC : |(1 / 2 - d.h) + geometricSource d eta| ≤ 1 := by
    rw [abs_of_nonneg (by have hg := geometricSource_nonneg d eta; linarith [d.h_lt_half])]
    exact (pulse_geometric_bounds d heta).1
  have hD : |1 / 2 - d.h| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [d.h_lt_half])]
    linarith [d.h_pos]
  have hb := quotient_remainder_bound hden.1 (Ns_pulse_expansion w ha eta hy hy')
    hC hD hQerr hdata.1 hmp hH hB hden.2.1 hden.2.2
  simpa only [directionRatio, div_div] using hb

/-- The main pulse ratio `amp eta * mainPulse (lam y)`. -/
noncomputable def mainRatio (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  amp eta * mainPulse (c.lam * y)

/-- The main pulse slope `amp eta * mainPulse' (lam y)`. -/
noncomputable def mainSlope (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  amp eta * deriv mainPulse (c.lam * y)

/-- The ideal direction `2 mainRatio - derivativeCoefficient * mainSlope`. -/
noncomputable def idealDirection (d : TailData) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  2 * mainRatio d.core amp eta y - derivativeCoefficient d eta * mainSlope d.core amp eta y

/-- The bound `2 * mainBound` for the main ratio. -/
noncomputable def mainRatioBound : ℝ := 2 * mainBound
/-- The bound `4 * mainBound + 6 * mainFirstBound` for the ideal direction. -/
noncomputable def idealDirectionBound : ℝ := 4 * mainBound + 6 * mainFirstBound

/-- Bounds for the main ratio, the ideal direction and the ideal cross term. -/
private theorem main_profile_bounds (d : TailData)
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000)
    {amp : ℝ → ℝ} {eta y : ℝ} (hamp₀ : 0 ≤ amp eta) (hamp : |amp eta| ≤ 6 / 5) (hy : 0 ≤ y) :
    0 ≤ mainRatio d.core amp eta y ∧ mainRatio d.core amp eta y ≤ mainRatioBound ∧
      mainSlope d.core amp eta y ≤ 6 / 5 ∧ |idealDirection d amp eta y| ≤ idealDirectionBound := by
  have hR₀ : 0 ≤ mainRatio d.core amp eta y := mul_nonneg hamp₀
    (PulseAmplitude.mainPulse_nonneg (mul_nonneg d.core.lam_pos.le hy))
  have hR : |mainRatio d.core amp eta y| ≤ mainRatioBound := by
    rw [mainRatio, abs_mul]
    have h :=
        mul_le_mul hamp (mainPulse_abs_le (d.core.lam * y)) (abs_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 6 / 5)
    dsimp [mainRatioBound]
    nlinarith [mainBound_pos]
  have hZ : |mainSlope d.core amp eta y| ≤ 2 * mainFirstBound := by
    rw [mainSlope, abs_mul]
    have h :=
        mul_le_mul hamp (main_first_le (d.core.lam * y)) (abs_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 6 / 5)
    nlinarith [mainFirstBound_pos]
  have hZup := mul_le_mul_of_nonneg_left
    (mainPulse_deriv_le_one (mul_nonneg d.core.lam_pos.le hy)) hamp₀
  have hCd : |derivativeCoefficient d eta| ≤ 3 := by
    rw [abs_of_nonneg (derivativeCoefficient_nonneg d eta)]
    exact (derivativeCoefficient_le d hsmall hh eta).trans (by norm_num)
  refine ⟨hR₀, (abs_le.mp hR).2, ?_, ?_⟩
  · dsimp [mainSlope]
    have h := (abs_le.mp hamp).2
    linarith
  · have h₂ := mul_le_mul hCd hZ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    rw [idealDirection]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    dsimp [idealDirectionBound, mainRatioBound] at *
    nlinarith

/-- The constant in the error of the shear coefficient against its main term. -/
noncomputable def shearErrorConstant (P m : ℝ) : ℝ :=
  valueRepairConstant P m + 2 * derivativeConstant P m + 12 * forceConstant P m

/-- The constant in the error of the main direction against the ideal direction. -/
noncomputable def directionMainErrorConstant (P m : ℝ) : ℝ :=
  18 * forceConstant P m + 2 * valueRepairConstant P m + 3 * derivativeRepairConstant P m

/-- The shear error constant is positive. -/
private theorem shearErrorConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < shearErrorConstant P m := by
  have hv := valueRepairConstant_pos hP m
  have hd := derivativeConstant_pos hP m
  have hf := forceConstant_pos hP m
  dsimp [shearErrorConstant]
  positivity

/-- The direction error constant is positive. -/
private theorem directionMainErrorConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < directionMainErrorConstant P m := by
  have hv := valueRepairConstant_pos hP m
  have hd := derivativeRepairConstant_pos hP m
  have hf := forceConstant_pos hP m
  dsimp [directionMainErrorConstant]
  positivity

/-- The shear coefficient is close to twice the main slope. -/
private theorem shearB_main_error (w : ResetWitness d K) (hsmall : d.core.lam ≤ 1 / 120)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    |shearB w amp (d.core.pulseStart + y, eta) + mainRatio d.core amp eta y| ≤
      shearErrorConstant d.core.P d.core.m * d.core.lam := by
  have hR := pulseRatio_abs_le d.core hsmall amp heta hamp y
  have hZ := scaledPulse_deriv_abs_le d.core hsmall amp heta hamp y
  have he := (scaledPulse_correction_bounds d.core hsmall amp heta hamp y).1
  have hpow : d.core.lam ^ 2 ≤ d.core.lam := by nlinarith [d.core.lam_pos, d.core.lam_lt]
  have hscale := mul_le_mul_of_nonneg_left hpow (valueRepairConstant_pos d.core.P_pos d.core.m).le
  have hid : shearB w amp (d.core.pulseStart + y, eta) + mainRatio d.core amp eta y =
      -(pulseRatio d.core amp (y, eta) - mainRatio d.core amp eta y) + 2 * d.core.lam *
        (deriv (scaledPulse d.core amp eta) (d.core.lam * y) - pulseRatio d.core amp (y, eta)) := by
    rw [shearB_pulse w ha eta hy hy']
    ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 2 * d.core.lam by linarith [d.core.lam_pos])]
  have hdiff := (abs_sub (deriv (scaledPulse d.core amp eta) (d.core.lam * y))
    (pulseRatio d.core amp (y, eta))).trans (add_le_add hZ hR)
  have hm := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * d.core.lam by linarith [d.core.lam_pos])
  dsimp only [mainRatio] at *
  dsimp [shearErrorConstant]
  nlinarith

/-- The main direction is close to the ideal direction. -/
private theorem mainDirection_ideal_error (d : TailData)
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000)
    {amp : ℝ → ℝ} {eta : ℝ} (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (y : ℝ) :
    |mainDirection d amp eta y - idealDirection d amp eta y| ≤
      directionMainErrorConstant d.core.P d.core.m * d.core.lam := by
  have hR := pulseRatio_abs_le d.core (by linarith) amp heta hamp y
  have hc := scaledPulse_correction_bounds d.core (by linarith) amp heta hamp y
  have hCd : |derivativeCoefficient d eta| ≤ 3 := by
    rw [abs_of_nonneg (derivativeCoefficient_nonneg d eta)]
    exact (derivativeCoefficient_le d hsmall hh eta).trans (by norm_num)
  have hratio : |d.core.lam / decay d.core| ≤ 3 * d.core.lam := by
    rw [abs_of_pos (div_pos d.core.lam_pos (decay_pos d.core))]
    exact decay_div_le_three d.core d.core.lam_pos.le
  have hid : mainDirection d amp eta y - idealDirection d amp eta y =
      (d.core.lam / decay d.core) * pulseRatio d.core amp (y, eta) +
        2 * (pulseRatio d.core amp (y, eta) - mainRatio d.core amp eta y) -
        derivativeCoefficient d eta *
          (deriv (scaledPulse d.core amp eta) (d.core.lam * y) - mainSlope d.core amp eta y) := by
    unfold mainDirection idealDirection
    field_simp [(decay_pos d.core).ne']
    dsimp [decay]
    ring
  have h₁ :=
      mul_le_mul hratio hR (abs_nonneg _) (show 0 ≤ 3 * d.core.lam by linarith [d.core.lam_pos])
  have h₃ := mul_le_mul hCd hc.2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have hpow : d.core.lam ^ 2 ≤ d.core.lam := by nlinarith [d.core.lam_pos, d.core.lam_lt]
  have hscale := mul_le_mul_of_nonneg_left hpow (valueRepairConstant_pos d.core.P_pos d.core.m).le
  rw [hid]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  dsimp [directionMainErrorConstant, mainRatio, mainSlope] at *
  nlinarith

/-! ## The shaped wait supplies the angular equilibrium error -/

/-- The constant `19 + 2 * sourceConstant` in the angular equilibrium error. -/
noncomputable def angularErrorConstant (P m : ℝ) : ℝ := 19 + 2 * sourceConstant P m

/-- The angular error constant is positive. -/
private theorem angularErrorConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < angularErrorConstant P m := by
  have h := sourceConstant_pos hP m
  dsimp [angularErrorConstant]
  positivity

/-- Along the pulse, `Qs` stays within `angularErrorConstant P m * lam ^ 28` of the angular
equilibrium. The shaped wait bounds the error at the pulse start, so no initial-error hypothesis
is needed. -/
private theorem Qs_pulse_error (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    (hh : d.h ≤ 1 / 100) {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    |Qs w amp (d.core.pulseStart + y, eta) - angularEquilibrium d eta| ≤
      angularErrorConstant d.core.P d.core.m * d.core.lam ^ 28 := by
  have canonical_wait_for_power28 (c : Parameters)
      (hwait : c.wait = 60 * Real.log (1 / c.lam)) :
      ShapedWaitBounds.waitForPower c 28 ≤ c.wait := by
    rw [hwait]
    unfold ShapedWaitBounds.waitForPower
    rw [one_div, Real.log_inv]
    norm_num only [Nat.cast_ofNat]
    apply (div_le_iff₀ (show 0 < 1 - c.lam by linarith [c.lam_lt])).mpr
    have hl : 0 ≤ -Real.log c.lam := by
      simpa only [one_div, Real.log_inv] using PulseAmplitude.log_inverse_nonneg c
    have hm := mul_nonneg hl (show 0 ≤ (1 : ℝ) / 10 - c.lam by linarith [c.lam_lt])
    nlinarith
  have hi := ShapedWaitBounds.canonical_Qs_pulseStart_power_error w ha hh heta 28
    (canonical_wait_for_power28 d.core hwait)
  change |Qs w amp (d.core.pulseStart, eta) - angularEquilibrium d eta| ≤ 19 * d.core.lam ^ 28 at hi
  have hb := Qs_pulse_equilibrium_error w hwait hsmall ha heta hamp hamp' hy hy'
  change |Qs w amp (d.core.pulseStart + y, eta) - angularEquilibrium d eta| ≤
    |Qs w amp (d.core.pulseStart, eta) - angularEquilibrium d eta| *
      Real.exp (-(1 - d.core.lam) * y) + _ at hb
  have hr : 0 < 1 - d.core.lam := by linarith [d.core.lam_lt]
  have hexp : Real.exp (-(1 - d.core.lam) * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hy)
  have hiprod := mul_le_mul hi hexp (Real.exp_pos _).le
    (show 0 ≤ 19 * d.core.lam ^ 28 by positivity)
  have hpow : d.core.lam ^ 30 ≤ d.core.lam ^ 28 :=
    pow_le_pow_of_le_one d.core.lam_pos.le (by linarith [d.core.lam_lt]) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left hpow (sourceConstant_pos d.core.P_pos d.core.m).le
  have hfac : 1 ≤ 2 * (1 - d.core.lam) := by linarith [d.core.lam_lt]
  have hfac' := mul_le_mul_of_nonneg_left hfac
    (mul_nonneg (sourceConstant_pos d.core.P_pos d.core.m).le (pow_nonneg d.core.lam_pos.le 28))
  have hc : sourceConstant d.core.P d.core.m * d.core.lam ^ 30 / (1 - d.core.lam) ≤
      2 * sourceConstant d.core.P d.core.m * d.core.lam ^ 28 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith only [hs, hfac']
  dsimp [angularErrorConstant]
  nlinarith only [hb, hiprod, hc]

/-- During the pulse the shear quotient `Qs` is at least half the equilibrium numerator. -/
private theorem Qs_pulse_lower (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    (hh : d.h ≤ 1 / 100)
    (hnum : angularErrorConstant d.core.P d.core.m * d.core.lam ^ 27 ≤ 1 / 4)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    equilibriumNumerator d eta / 2 ≤ Qs w amp (d.core.pulseStart + y, eta) := by
  have he := Qs_pulse_error w hwait hsmall hh ha heta hamp hamp' hy hy'
  have herr := mul_le_mul_of_nonneg_right hnum d.core.lam_pos.le
  rw [mul_assoc, ← pow_succ] at herr
  have hA := (pulse_geometric_bounds d heta).2
  have heq : equilibriumNumerator d eta ≤ angularEquilibrium d eta := by
    apply (le_div_iff₀ (show 0 < 1 - d.core.lam by linarith [d.core.lam_lt])).mpr
    nlinarith [mul_nonneg (equilibriumNumerator_pos d eta).le d.core.lam_pos.le]
  have hlo := (abs_le.mp he).1
  nlinarith [sq_nonneg eta]

/-! ## A single explicit vanishing rate for the cone errors -/

/-- The vanishing rate `lam + sqrt lam (1 + log (1 / lam))` of the cone errors. -/
noncomputable def coneRate (lam : ℝ) : ℝ :=
  lam + Real.sqrt lam * (1 + Real.log (1 / lam))

/-- Elementary bounds for the parts of the cone rate. -/
theorem coneRate_parts {lam : ℝ} (hlam : 0 < lam) (hsmall : lam ≤ 1) :
    0 ≤ coneRate lam ∧ lam ≤ coneRate lam ∧
      Real.sqrt lam * (1 + Real.log (1 / lam)) ≤ coneRate lam := by
  have hl : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (one_le_one_div hlam hsmall)
  have hp : 0 ≤ Real.sqrt lam * (1 + Real.log (1 / lam)) := by positivity
  dsimp [coneRate]
  exact ⟨add_nonneg hlam.le hp, le_add_of_nonneg_right hp, le_add_of_nonneg_left hlam.le⟩

/-- The cone rate tends to zero as `lam → 0⁺`. -/
theorem coneRate_tendsto_zero : Tendsto coneRate (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left inf_le_left
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).mono_left inf_le_left
    simpa only [Real.sqrt_zero] using h
  have hl : Tendsto (fun x : ℝ ↦ Real.log x * Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2))
  convert! (hi.add hs).sub hl using 1
  · funext x
    simp only [coneRate, one_div, Real.log_inv]
    ring
  · norm_num

/-- For `0 < λ ≤ 1` the raw cone error is at most a constant times `coneRate λ`. -/
private theorem raw_error_le_rate {lam Q B M H P A F v : ℝ}
    (hlam : 0 < lam) (hsmall : lam ≤ 1)
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hv : v ≤ A * lam * (1 + Real.log (1 / lam))) :
    (4 / lam) * (Q * lam ^ 28 * B + M * lam ^ 2 + H * lam ^ 29) +
      (4 / Real.sqrt lam) * (3 * F * v + P * lam ^ 2) ≤
      (4 * (Q * B + M + H + P) + 12 * F * A) * coneRate lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs₂ := Real.sq_sqrt hlam.le
  have hp28 : lam ^ 28 ≤ lam ^ 2 := pow_le_pow_of_le_one hlam.le hsmall (by norm_num)
  have hp29 : lam ^ 29 ≤ lam ^ 2 := pow_le_pow_of_le_one hlam.le hsmall (by norm_num)
  have hfirstInside : Q * lam ^ 28 * B + M * lam ^ 2 + H * lam ^ 29 ≤
      (Q * B + M + H) * lam ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hp28 (mul_nonneg hQ hB)
    have h₂ := mul_le_mul_of_nonneg_left hp29 hH
    nlinarith only [h₁, h₂]
  have hfirst : (4 / lam) * (Q * lam ^ 28 * B + M * lam ^ 2 + H * lam ^ 29) ≤
      4 * (Q * B + M + H) * lam := by
    have h := mul_le_mul_of_nonneg_left hfirstInside (by positivity : 0 ≤ 4 / lam)
    convert! h using 1
    field_simp [hlam.ne']
  have hv' : v / Real.sqrt lam ≤ A * Real.sqrt lam * (1 + Real.log (1 / lam)) := by
    rw [div_le_iff₀ hs]
    exact hv.trans_eq (by linear_combination (-(A * (1 + Real.log (1 / lam)))) * hs₂)
  have hp2 : lam ^ 2 / Real.sqrt lam ≤ lam := by
    apply (div_le_iff₀ hs).mpr
    have hl : lam ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le (by nlinarith only [hlam, hsmall])
    nlinarith only [mul_le_mul_of_nonneg_left hl hlam.le]
  have hsecond : (4 / Real.sqrt lam) * (3 * F * v + P * lam ^ 2) ≤
      12 * F * A * (Real.sqrt lam * (1 + Real.log (1 / lam))) + 4 * P * lam := by
    have h₁ := mul_le_mul_of_nonneg_left hv' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hF)
    have h₂ := mul_le_mul_of_nonneg_left hp2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hP)
    calc
      _ = 12 * F * (v / Real.sqrt lam) + 4 * P * (lam ^ 2 / Real.sqrt lam) := by ring
      _ ≤ _ := by linarith
  have hr := coneRate_parts hlam hsmall
  have hlinear := mul_le_mul_of_nonneg_left hr.2.1
    (show 0 ≤ 4 * (Q * B + M + H + P) by positivity)
  have hparameter := mul_le_mul_of_nonneg_left hr.2.2
    (show 0 ≤ 12 * F * A by positivity)
  nlinarith only [hfirst, hsecond, hlinear, hparameter]

/-- The constant in the direction error bound. -/
noncomputable def directionErrorConstant (P m A : ℝ) : ℝ :=
  4 * (angularErrorConstant P m * mainDirectionBound P m + fullLagBound P m +
    axialErrorConstant P m + parameterLagConstant P m) + 12 * mainBound * A

/-- The direction error constant is positive. -/
private theorem directionErrorConstant_pos {P A : ℝ} (hP : 0 < P) (m : ℝ) (hA : 0 ≤ A) :
    0 < directionErrorConstant P m A := by
  have hq := angularErrorConstant_pos hP m
  have hb := mainDirectionBound_pos hP m
  have hm := fullLagBound_pos hP m
  have hh := axialErrorConstant_pos hP m
  have hp := parameterLagConstant_pos hP m
  have hf := mainBound_pos
  dsimp [directionErrorConstant]
  positivity

/-- The constant multiplying `coneRate` in all component errors. -/
noncomputable def componentConstant (P m A : ℝ) : ℝ :=
  directionErrorConstant P m A + directionMainErrorConstant P m + shearErrorConstant P m + 1

/-- The three component errors are bounded by `componentConstant * coneRate lam`. -/
private theorem component_errors (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000)
    (hnum : angularErrorConstant d.core.P d.core.m * d.core.lam ^ 27 ≤ 1 / 4)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y A : ℝ} (hA : 0 ≤ A)
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hamprate : |deriv amp eta| ≤ A * d.core.lam * (1 + Real.log (1 / d.core.lam)))
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    |shearB w amp (d.core.pulseStart + y, eta) + mainRatio d.core amp eta y| ≤
        componentConstant d.core.P d.core.m A * coneRate d.core.lam ∧
      |directionRatio w amp (d.core.pulseStart + y, eta) - idealDirection d amp eta y| ≤
        componentConstant d.core.P d.core.m A * coneRate d.core.lam := by
  have hlam_le : d.core.lam ≤ 1 := by linarith
  have hh₁ : d.h ≤ 1 / 100 := by linarith
  have hQlow := Qs_pulse_lower w hwait (by linarith) hh₁ hnum ha heta hamp hamp' hy hy'
  have hQerr := Qs_pulse_error w hwait (by linarith) hh₁ ha heta hamp hamp' hy hy'
  have hraw := directionRatio_error_bound w hwait hsmall hh ha heta hamp hamp' hy hy' hQlow hQerr
  have hr := raw_error_le_rate d.core.lam_pos hlam_le
    (angularErrorConstant_pos d.core.P_pos d.core.m).le
    (mainDirectionBound_pos d.core.P_pos d.core.m).le
    (fullLagBound_pos d.core.P_pos d.core.m).le
    (axialErrorConstant_pos d.core.P_pos d.core.m).le
    (parameterLagConstant_pos d.core.P_pos d.core.m).le hA mainBound_pos.le hamprate
  have hmain : |directionRatio w amp (d.core.pulseStart + y, eta) - mainDirection d amp eta y| ≤
      directionErrorConstant d.core.P d.core.m A * coneRate d.core.lam := hraw.trans hr
  have hparts := coneRate_parts d.core.lam_pos hlam_le
  have hD := directionErrorConstant_pos d.core.P_pos d.core.m hA
  have hM := directionMainErrorConstant_pos d.core.P_pos d.core.m
  have hS := shearErrorConstant_pos d.core.P_pos d.core.m
  have hbig₁ : shearErrorConstant d.core.P d.core.m ≤ componentConstant d.core.P d.core.m A := by
    dsimp [componentConstant]; linarith
  have hbig₂ :
      directionErrorConstant d.core.P d.core.m A + directionMainErrorConstant d.core.P d.core.m ≤
      componentConstant d.core.P d.core.m A := by
    dsimp [componentConstant]; linarith
  constructor
  · exact (shearB_main_error w (by linarith) ha heta hamp hy hy').trans
      ((mul_le_mul_of_nonneg_left hparts.2.1 hS.le).trans
        (mul_le_mul_of_nonneg_right hbig₁ hparts.1))
  · have hdelta := (mainDirection_ideal_error d hsmall hh heta hamp y).trans
      (mul_le_mul_of_nonneg_left hparts.2.1 hM.le)
    linarith [abs_sub_le (directionRatio w amp (d.core.pulseStart + y, eta))
      (mainDirection d amp eta y) (idealDirection d amp eta y),
      mul_le_mul_of_nonneg_right hbig₂ hparts.1]

/-- The cone error budget with the component errors at rate `coneRate`. -/
noncomputable def pulseBudget (P m A lam : ℝ) : ℝ :=
  coneErrorBudget mainRatioBound idealDirectionBound (componentConstant P m A * coneRate lam) lam

/-- A cone budget at most `1/100` forces `ε ≤ 1`. -/
private theorem cone_budget_eps_le_one {F M eps lam : ℝ}
    (hF : 0 ≤ F) (hM : 0 ≤ M) (heps : 0 ≤ eps) (hlam : 0 ≤ lam)
    (hb : coneErrorBudget F M eps lam ≤ 1 / 100) : eps ≤ 1 := by
  have h₁ := mul_nonneg heps (add_nonneg hM hF)
  have h₂ : 0 ≤ eps * (2 * F + 1) / 2 := by positivity
  have h₃ : 0 ≤ 2 * lam * (M + 1) ^ 2 := by positivity
  dsimp [coneErrorBudget] at hb
  nlinarith only [h₁, h₂, h₃, hb]

/-- The numerical margins refer only to the global stress histories
and the first radial derivatives of the corrected fields. -/
structure PulseConeAt (w : ResetWitness d K) (amp : ℝ → ℝ) (p : Point) : Prop where
  /-- The pulse angular source is positive at the chosen point. -/
  angular_positive : 0 < Qs w amp p
  /-- The shear times the direction ratio is at most seventy-four hundredths. -/
  first_margin : shearB w amp p * directionRatio w amp p ≤ 74 / 100
  /-- The combined quadratic cone expression is at most one hundred sixty-eight hundredths. -/
  second_margin : 2 * shearB w amp p * directionRatio w amp p +
    shearB w amp p ^ 2 / radialA w p + (radialA w p - 2) * directionRatio w amp p ^ 2 ≤ 168 / 100
  /-- The normalized radial coefficient is strictly greater than two. -/
  radial_gt_two : 2 < radialA w p

/-- The pulse cone condition implies the positivity `radialA - shearB * directionRatio > 0`. -/
theorem PulseConeAt.true_criterion {w : ResetWitness d K} {amp : ℝ → ℝ} {p : Point}
    (h : PulseConeAt w amp p) :
    0 < radialA w p - shearB w amp p * directionRatio w amp p ∧
      2 * shearB w amp p * directionRatio w amp p + shearB w amp p ^ 2 / radialA w p +
        (radialA w p - 2) * directionRatio w amp p ^ 2 < 2 ∧
      2 < radialA w p * (1 + (shearB w amp p / radialA w p) ^ 2) := by
  have ha := h.radial_gt_two
  have hmul := mul_nonneg (show 0 ≤ radialA w p by linarith)
    (sq_nonneg (shearB w amp p / radialA w p))
  refine ⟨?_, ?_, ?_⟩
  · linarith [h.first_margin]
  · linarith [h.second_margin]
  · nlinarith only [ha, hmul]

/-- The full pulse cone for any smooth amplitude with the proved size and
first-derivative rate. Every further hypothesis is a scalar parameter bound. -/
private theorem pulse_cone (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000)
    (hnum : angularErrorConstant d.core.P d.core.m * d.core.lam ^ 27 ≤ 1 / 4)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y A : ℝ} (hA : 0 ≤ A)
    (heta : |eta| ≤ 1) (hamp₀ : 0 ≤ amp eta) (hamp : |amp eta| ≤ 6 / 5)
    (hamp' : |deriv amp eta| ≤ 1)
    (hamprate : |deriv amp eta| ≤ A * d.core.lam * (1 + Real.log (1 / d.core.lam)))
    (hbudget : pulseBudget d.core.P d.core.m A d.core.lam ≤ 1 / 100)
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    PulseConeAt w amp (d.core.pulseStart + y, eta) := by
  have componentConstant_pos {P A : ℝ} (hP : 0 < P) (m : ℝ) (hA : 0 ≤ A) :
      0 < componentConstant P m A := by
    have hd := directionErrorConstant_pos hP m hA
    have hm := directionMainErrorConstant_pos hP m
    have hs := shearErrorConstant_pos hP m
    dsimp [componentConstant]
    positivity
  let eps := componentConstant d.core.P d.core.m A * coneRate d.core.lam
  have heps : 0 ≤ eps := mul_nonneg (componentConstant_pos d.core.P_pos d.core.m hA).le
    (coneRate_parts d.core.lam_pos (by linarith)).1
  have hM : 0 ≤ mainRatioBound := by dsimp [mainRatioBound]; linarith [mainBound_pos]
  have hI : 0 ≤ idealDirectionBound := by
    dsimp [idealDirectionBound]; linarith [mainBound_pos, mainFirstBound_pos]
  have heps' : eps ≤ 1 := cone_budget_eps_le_one hM hI heps d.core.lam_pos.le hbudget
  have he := component_errors w hwait hsmall hh hnum ha hA heta hamp hamp' hamprate hy hy'
  have hm := main_profile_bounds d hsmall hh hamp₀ hamp hy
  have hc := perturbed_cone_margins d.core.lam_pos.le hI
    heps heps' hm.1 hm.2.1 (derivativeCoefficient_nonneg d eta)
        (derivativeCoefficient_le d hsmall hh eta)
    hm.2.2.1 hm.2.2.2 he.1 he.2 hbudget
  have hQ := Qs_pulse_lower w hwait (by linarith) (by linarith) hnum ha heta hamp hamp' hy hy'
  refine ⟨(denominator_bounds d heta hQ).1, hc.1, ?_, ?_⟩
  · rw [radialA_pulse w eta hy hy']
    convert! hc.2 using 1
    ring
  · rw [radialA_pulse w eta hy hy']
    linarith [d.core.lam_pos]

/-- The amplitude derivative constant `79 * combinedConstant` of the corrected amplitude. -/
noncomputable def amplitudeDerivativeConstant (P m K : ℝ) : ℝ :=
  79 * CorrectedPulseAmplitude.combinedConstant P m K

/-- The pulse budget for the corrected amplitude. -/
noncomputable def correctedPulseBudget (P m K lam : ℝ) : ℝ :=
  pulseBudget P m (amplitudeDerivativeConstant P m K) lam

/-- The full pulse cone for the same corrected amplitude and reset
witness as the global schedule. No stress or cone estimate is assumed. -/
private theorem corrected_pulse_cone (w : ResetWitness d K) (hK : 0 < K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam))
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000)
    (hscale : CorrectedPulseAmplitude.combinedScale d K ≤ 1 / 1000)
    (hnum : angularErrorConstant d.core.P d.core.m * d.core.lam ^ 27 ≤ 1 / 4)
    (hbudget : correctedPulseBudget d.core.P d.core.m K d.core.lam ≤ 1 / 100)
    {eta y : ℝ} (heta : |eta| ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    PulseConeAt w (CorrectedPulseAmplitude.amplitude d w.coefficients)
      (d.core.pulseStart + y, eta) := by
  have hs := CorrectedPulseAmplitude.amplitude_spec w hK (by linarith) hwait hscale
  have heta₂ : eta ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one eta).mpr heta
  have hb := hs.2 eta heta₂
  have hamp : |CorrectedPulseAmplitude.amplitude d w.coefficients eta| ≤ 6 / 5 := by grind
  have hamp' : |deriv (CorrectedPulseAmplitude.amplitude d w.coefficients) eta| ≤ 1 := by linarith
  have hrate : |deriv (CorrectedPulseAmplitude.amplitude d w.coefficients) eta| ≤
      amplitudeDerivativeConstant d.core.P d.core.m K * d.core.lam *
        (1 + Real.log (1 / d.core.lam)) := by
    convert! hb.2.2.2.1 using 1
    dsimp [amplitudeDerivativeConstant, CorrectedPulseAmplitude.combinedScale,
        PulseAmplitude.logarithmicRate]
    ring
  exact pulse_cone w hwait hsmall hh hnum hs.1
    (mul_pos (by norm_num)
      (CorrectedPulseAmplitude.combinedConstant_pos d.core.P_pos d.core.m K hK)).le heta
    (by linarith [hb.1]) hamp hamp' hrate hbudget hy hy'

/-- One threshold is chosen after the fixed prefix and reset constant.
It works for every supplied reset witness, keeps its energy-closing
amplitude, and is uniform over the full pulse and the physical parameter band. -/
theorem exists_corrected_pulse_threshold (P m K : ℝ) (hP : 0 < P) (hK : 0 < K) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ d : TailData,
      d.core.P = P → d.core.m = m → d.core.wait = 60 * Real.log (1 / d.core.lam) →
      d.core.lam < lam₀ → d.h ≤ d.core.lam / 100000 → ∀ w : ResetWitness d K,
        ∀ eta y : ℝ, |eta| ≤ 1 → 0 ≤ y → y ≤ d.core.pulseLength →
          PulseConeAt w (CorrectedPulseAmplitude.amplitude d w.coefficients)
            (d.core.pulseStart + y, eta) := by
  have exists_pulseBudget_threshold (P m A : ℝ) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, 0 < lam → lam < δ → pulseBudget P m A lam ≤ 1 / 100 := by
    have pulseBudget_tendsto_zero (P m A : ℝ) :
        Tendsto (pulseBudget P m A) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left inf_le_left
      have he := coneRate_tendsto_zero.const_mul (componentConstant P m A)
      have h := ((he.const_mul (2 * (idealDirectionBound + mainRatioBound + 1))).add
        (he.const_mul ((2 * mainRatioBound + 1) / 2))).add
          (hi.const_mul (2 * (idealDirectionBound + 1) ^ 2))
      convert! h using 1
      · funext lam
        dsimp [pulseBudget, coneErrorBudget]
        ring
      · ring_nf
    have he : ∀ᶠ lam in 𝓝[>] (0 : ℝ), pulseBudget P m A lam < 1 / 100 :=
      (pulseBudget_tendsto_zero P m A).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    exact ⟨δ, hδ, fun lam hlam hlt ↦ (hsub ⟨hlam, hlt⟩).le⟩
  obtain ⟨δbudget, hδbudget, hbudget⟩ :=
      exists_pulseBudget_threshold P m (amplitudeDerivativeConstant P m K)
  obtain ⟨δscale, hδscale, hscale⟩ :=
    PulseAmplitude.exists_rate_threshold (CorrectedPulseAmplitude.combinedConstant P m K)
  have hC := angularErrorConstant_pos hP m
  refine ⟨min δbudget (min δscale (min (1 / 100000) (1 / (4 * angularErrorConstant P m)))),
    lt_min hδbudget (lt_min hδscale (lt_min (by norm_num) (by positivity))), ?_⟩
  intro d hdP hdm hwait hlam hh w eta y heta hy hy'
  have hb : d.core.lam < δbudget := hlam.trans_le (min_le_left _ _)
  have hr := hlam.trans_le (min_le_right _ _)
  have hs : d.core.lam < δscale := hr.trans_le (min_le_left _ _)
  have hr' := hr.trans_le (min_le_right _ _)
  have hsmall : d.core.lam ≤ 1 / 100000 := (hr'.trans_le (min_le_left _ _)).le
  have hCsmall : d.core.lam ≤ 1 / (4 * angularErrorConstant P m) :=
    (hr'.trans_le (min_le_right _ _)).le
  have hnum : angularErrorConstant d.core.P d.core.m * d.core.lam ^ 27 ≤ 1 / 4 := by
    rw [hdP, hdm]
    have hp : d.core.lam ^ 27 ≤ d.core.lam :=
      pow_le_of_le_one d.core.lam_pos.le (by linarith) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hp hC.le
    have hd := (le_div_iff₀ (show 0 < 4 * angularErrorConstant P m by positivity)).mp hCsmall
    nlinarith only [hm, hd]
  have hscale' : CorrectedPulseAmplitude.combinedScale d K ≤ 1 / 1000 := by
    dsimp [CorrectedPulseAmplitude.combinedScale]
    rw [hdP, hdm]
    exact hscale d.core.lam d.core.lam_pos hs
  have hbudget' : correctedPulseBudget d.core.P d.core.m K d.core.lam ≤ 1 / 100 := by
    dsimp only [correctedPulseBudget]
    rw [hdP, hdm]
    exact hbudget d.core.lam d.core.lam_pos hb
  exact corrected_pulse_cone w hK hwait hsmall hh hscale' hnum hbudget' heta hy hy'

end NavierStokes.PulseCone

end
