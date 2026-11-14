/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Cones.EntranceCone
public import NavierStokes.Profiles.Pulse.EnergyHistory

/-!
# Pulse fields for the outgoing stress cone

The corrected outgoing fields of Appendix A.5 are evaluated during the pulse, with their pointwise
expansions. During the pulse the angular stress source is the explicit `pulseAngularSource`,
which lies within `sourceConstant * lam ^ 30` of its limit and above `3 lam / 8`. The endpoint
lower bound for the angular lag follows from the incoming lag and a lower barrier for the scalar
lag equation. The integrated axial stress is written through the energy and pressure histories,
which gives the expansion `Ns_pulse_expansion`, and the jet bounds for the scaled pulse control
its parameter sensitivity. The last section computes the coefficient `derivativeCoefficient` of
the pulse-direction expansion used by `PulseCone`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5, the pulse: the angular source and lag (A.29) and the identity (A.30) for `N_s`.
-/

public section

noncomputable section

open PDE.Analysis (hasDerivAt_primitive)

namespace NavierStokes.PulseCone

open Set Filter MeasureTheory
open scoped Topology ContDiff
open OutgoingSchedule OutgoingPulseBounds PulseLag
open PulseEnergyHistory (forceConstant forceConstant_pos forcing_abs_bound pulse_U_eq)
open OutgoingEntranceCone (shapeGradient eta_shapeGradient_bounds)

/-- Division by the pulse decay rate costs at most a factor three. -/
theorem decay_div_le_three (c : Parameters) {M : ℝ} (hM : 0 ≤ M) :
    M / decay c ≤ 3 * M := by
  have hd : (2 / 5 : ℝ) ≤ decay c := by dsimp [decay]; linarith [c.lam_lt]
  apply (div_le_iff₀ (decay_pos c)).mpr
  nlinarith [mul_nonneg hM (show 0 ≤ 3 * decay c - 1 by linarith)]

/-- The affine pulse lag is bounded by its prefix and forcing contributions. -/
private theorem affineLag_abs_le (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    (q A : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |affineLag c q A y| ≤ prefixBound c.P c.m 0 * |q| +
      3 * forceConstant c.P c.m * (|q| + |A|) := by
  have initial_coefficient_le (c : Parameters)
      (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120) :
      |prefixCoefficient c 0| ≤ prefixBound c.P c.m 0 := by
    exact (prefixCoefficient_small c hwait hsmall 0).trans (mul_le_of_le_one_right
      (prefixBound_pos c.P_pos c.m 0).le (pow_le_one₀ c.lam_pos.le (by linarith [c.lam_lt])))
  have hB : 0 ≤ forceConstant c.P c.m * (|q| + |A|) :=
    mul_nonneg (forceConstant_pos c.P_pos c.m).le (by positivity)
  have hc := convolution_abs_le (decay_pos c) hB hy (forcing_contDiff c q A).continuous
    (fun t _ ↦ forcing_abs_bound c hsmall q A t)
  have hc' := hc.trans (decay_div_le_three c hB)
  have he : Real.exp (-decay c * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos c).le) hy)
  have hp : |(prefixCoefficient c 0 * q) * Real.exp (-decay c * y)| ≤
      prefixBound c.P c.m 0 * |q| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) he).trans
      (mul_le_mul_of_nonneg_right (initial_coefficient_le c hwait hsmall) (abs_nonneg q))
  calc
    _ ≤ |(prefixCoefficient c 0 * q) * Real.exp (-decay c * y)| +
        |convolution (decay c) (forcing c q A) y| := abs_add_le _ _
    _ ≤ prefixBound c.P c.m 0 * |q| + 3 * (forceConstant c.P c.m * (|q| + |A|)) :=
      add_le_add hp hc'
    _ = _ := by ring

/-- The constant `4 * prefixBound + 18 * forceConstant` in the averaged lag bounds. -/
@[expose]
noncomputable def averageConstant (P m : ℝ) : ℝ := 4 * prefixBound P m 0 + 18 * forceConstant P m

/-- The averaged lag constant is positive. -/
theorem averageConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < averageConstant P m := by
  have hp := prefixBound_pos hP m 0
  have hf := forceConstant_pos hP m
  dsimp [averageConstant]
  linarith

/-- Uniform bounds for the pulse ratio, normalized mass history,
and its first parameter derivative. -/
theorem pulse_data_bounds (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    {amp : ℝ → ℝ} {eta amp' : ℝ} (ha : HasDerivAt amp amp' eta)
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |amp'| ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) :
    |pulseRatio c amp (y, eta)| ≤ 6 * forceConstant c.P c.m ∧
      |normalizedLag c amp eta y| ≤ averageConstant c.P c.m ∧
      |deriv (fun t ↦ normalizedLag c amp t y) eta| ≤ averageConstant c.P c.m := by
  have hq := parameterPolynomial_bound heta
  have hq' : |1 + 3 * eta ^ 2| ≤ 4 := by cega
  have hp := prefixBound_pos c.P_pos c.m 0
  have hf := forceConstant_pos c.P_pos c.m
  constructor
  · rw [← forcing_eq_pulseRatio c amp eta y]
    apply (forcing_abs_bound c hsmall _ _ y).trans
    nlinarith [mul_le_mul_of_nonneg_left
        (show |parameterPolynomial eta| + |amp eta| ≤ 6 by linarith) hf.le]
  constructor
  · rw [normalizedLag_eq_affineLag c amp eta hy]
    apply (affineLag_abs_le c hwait hsmall _ _ hy).trans
    dsimp [averageConstant]
    have hs : |parameterPolynomial eta| + |amp eta| ≤ 6 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hq hp.le, mul_le_mul_of_nonneg_left hs hf.le]
  · rw [(normalizedLag_eta_hasDerivAt c ha hy).deriv]
    apply (affineLag_abs_le c hwait hsmall _ _ hy).trans
    dsimp [averageConstant]
    have hs : |1 + 3 * eta ^ 2| + |amp'| ≤ 6 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hq' hp.le, mul_le_mul_of_nonneg_left hs hf.le]

/-- The energy constant `P * exp (exp m + 12)` bounding the angular energy during the pulse. -/
noncomputable def energyConstant (P m : ℝ) : ℝ := P * Real.exp (Real.exp m + 12)

/-- The energy constant is positive. -/
theorem energyConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < energyConstant P m :=
  mul_pos hP (Real.exp_pos _)

/-- During the pulse the angular energy is at most `energyConstant * lam ^ 30`. -/
theorem pulse_angular_small (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    angular c.P c.dropLength c.lam (c.pulseStart + y, eta) ≤
      energyConstant c.P c.m * c.lam ^ 30 := by
  rw [angular_pulse c eta (by linarith)]
  have hsub : c.pulseStart + y - c.pulseStart = y := by ring
  rw [hsub]
  have he : Real.exp (-(1 / 2 + c.lam) * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [c.lam_pos]) hy)
  have h :=
      mul_le_mul (mul_le_mul (pulseAmplitude_small c hwait) (UniformAngularReset.shape_le_one eta)
    (shape_pos eta).le (by have hp := c.P_pos; positivity)) he (Real.exp_pos _).le
    (by have hp := c.P_pos; positivity)
  simpa only [mul_one, energyConstant] using h

/-- `eta * shapeGradient eta = 2 eta ^ 2 / (1 + eta ^ 2)`. -/
private theorem eta_mul_shapeGradient (eta : ℝ) :
    eta * shapeGradient eta = 2 * eta ^ 2 / (1 + eta ^ 2) := by
  unfold shapeGradient
  ring

/-- Scalar bound for the remainder of the pulse angular source. -/
private theorem source_remainder_bound {E lam a b c m mp R M F : ℝ}
    (hE : 0 ≤ E) (hlam : 0 ≤ lam) (hlam' : lam ≤ 1)
    (ha : |a| ≤ 3) (hb : |b| ≤ 1) (hc : |c| ≤ 3)
    (hm : |m| ≤ M) (hmp : |mp| ≤ M) (hR : |R| ≤ F) :
    |E * (-lam * (a * m + b * mp) + c * R)| ≤ E * (4 * M + 3 * F) := by
  have hm₁ : |a * m| ≤ 3 * M := by
    rw [abs_mul]
    exact mul_le_mul ha hm (abs_nonneg m) (by norm_num)
  have hm₂ : |b * mp| ≤ M := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hb hmp (abs_nonneg mp) (by norm_num)
  have hsum : |a * m + b * mp| ≤ 4 * M :=
    (abs_add_le _ _).trans (by linarith)
  have hterm : |-lam * (a * m + b * mp)| ≤ 4 * M := by
    rw [abs_mul, abs_neg, abs_of_nonneg hlam]
    exact (mul_le_mul hlam' hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hr : |c * R| ≤ 3 * F := by
    rw [abs_mul]
    exact mul_le_mul hc hR (abs_nonneg R) (by norm_num)
  rw [abs_mul, abs_of_nonneg hE]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm hr)) hE

/-- Bounds for the two geometric coefficients in the pulse angular source. -/
theorem geometric_coefficient_bounds {h eta : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1 / 2)
    (heta : |eta| ≤ 1) :
    |2 * (1 / 2 - h) * eta - (1 - eta ^ 2) * shapeGradient eta| ≤ 3 ∧
      |1 - eta ^ 2| ≤ 1 ∧ |2 * h * eta + (1 - eta ^ 2) * shapeGradient eta| ≤ 3 := by
  unfold shapeGradient
  refine ⟨?_, ?_, ?_⟩
  · cega
  · have hs : eta ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one eta).mpr heta
    rw [abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg eta]
  · cega

/-- The explicit angular stress source during the pulse, in terms of the angular energy, the pulse
ratio and the normalized lag. -/
noncomputable def pulseAngularSource (c : Parameters) (h : ℝ) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  let E := angular c.P c.dropLength c.lam (c.pulseStart + y, eta)
  let R := pulseRatio c amp (y, eta)
  let m := normalizedLag c amp eta y
  let mp := deriv (fun t ↦ normalizedLag c amp t y) eta
  c.lam * (1 - 2 * (1 / 2 - h) * eta * E * m -
      (1 - eta ^ 2) * E * (mp - shapeGradient eta * m)) -
    h * (1 - 2 * eta * E * R) +
    ((1 / 2 - h) * eta + (1 - eta ^ 2) * E * R) * shapeGradient eta

/-- The constant `energyConstant * (4 * averageConstant + 18 * forceConstant)` in the angular source
error. -/
noncomputable def sourceConstant (P m : ℝ) : ℝ :=
  energyConstant P m * (4 * averageConstant P m + 18 * forceConstant P m)

/-- The angular source constant is positive. -/
theorem sourceConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < sourceConstant P m := by
  have he := energyConstant_pos hP m
  have ha := averageConstant_pos hP m
  have hf := forceConstant_pos hP m
  dsimp [sourceConstant]
  positivity

/-- The pulse angular source is within `sourceConstant * lam ^ 30` of its limit. -/
private theorem pulseAngularSource_error_bound (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1 / 2)
    {amp : ℝ → ℝ} {eta amp' : ℝ} (ha : HasDerivAt amp amp' eta)
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |amp'| ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) :
    |pulseAngularSource c h amp eta y - (c.lam - h + (1 / 2 - h) * eta * shapeGradient eta)| ≤
      sourceConstant c.P c.m * c.lam ^ 30 := by
  have pulseAngularSource_error_identity (c : Parameters) (h : ℝ) (amp : ℝ → ℝ) (eta y : ℝ) :
      pulseAngularSource c h amp eta y - (c.lam - h + (1 / 2 - h) * eta * shapeGradient eta) =
        angular c.P c.dropLength c.lam (c.pulseStart + y, eta) *
          (-c.lam * ((2 * (1 / 2 - h) * eta - (1 - eta ^ 2) * shapeGradient eta) *
            normalizedLag c amp eta y + (1 - eta ^ 2) *
                deriv (fun t ↦ normalizedLag c amp t y) eta) +
            (2 * h * eta + (1 - eta ^ 2) * shapeGradient eta) * pulseRatio c amp (y, eta)) := by cas
  obtain ⟨hR, hm, hmp⟩ := pulse_data_bounds c hwait hsmall ha heta hamp hamp' hy
  obtain ⟨hc₁, hc₂, hc₃⟩ := geometric_coefficient_bounds hh hh' heta
  rw [pulseAngularSource_error_identity]
  have hb := source_remainder_bound
    (angular_pos c.P_pos c.dropLength c.lam (c.pulseStart + y, eta)).le
    c.lam_pos.le (show c.lam ≤ 1 by linarith [c.lam_lt])
    hc₁ hc₂ hc₃ hm hmp hR
  refine hb.trans ?_
  have hp : 0 ≤ 4 * averageConstant c.P c.m + 18 * forceConstant c.P c.m := by grind
  have he := mul_le_mul_of_nonneg_right (pulse_angular_small c hwait eta hy) hp
  dsimp [sourceConstant]
  nlinarith

/-- Once `sourceConstant * lam ^ 29 ≤ 1/8`, the pulse angular source is at least `3 lam / 8`. -/
private theorem pulseAngularSource_lower (d : OutgoingTail.TailData)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    (herr : sourceConstant d.core.P d.core.m * d.core.lam ^ 29 ≤ 1 / 8)
    {amp : ℝ → ℝ} {eta amp' : ℝ} (ha : HasDerivAt amp amp' eta)
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |amp'| ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) :
    3 * d.core.lam / 8 ≤ pulseAngularSource d.core d.h amp eta y := by
  have he := pulseAngularSource_error_bound d.core hwait hsmall d.h_pos.le d.h_lt_half.le
    ha heta hamp hamp' hy
  have herr' := mul_le_mul_of_nonneg_right herr d.core.lam_pos.le
  have hpow : d.core.lam ^ 29 * d.core.lam = d.core.lam ^ 30 := by ring
  rw [mul_assoc, hpow] at herr'
  have hg : 0 ≤ eta * shapeGradient eta := by rw [eta_mul_shapeGradient]; positivity
  have hc := mul_nonneg (show 0 ≤ 1 / 2 - d.h by linarith [d.h_lt_half]) hg
  have hlo := (abs_le.mp he).1
  nlinarith [d.h_small]

/-- A lower barrier for the exact scalar lag equation on a finite interval.
Only the differential equation and a lower source bound are used. -/
private theorem ode_lower_barrier {r s L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {Q S : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc (0 : ℝ) L, HasDerivAt Q (S t - r * Q t) t)
    (hS : ∀ t ∈ Icc (0 : ℝ) L, s ≤ S t) :
    s / r + (Q 0 - s / r) * Real.exp (-r * L) ≤ Q L := by
  let G : ℝ → ℝ := fun t ↦ Real.exp (r * t) * (Q t - s / r)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      HasDerivAt G (Real.exp (r * t) * (S t - s)) t := by
    convert! (((hasDerivAt_id t).const_mul r).exp).mul ((hQ t ht).sub_const (s / r)) using 1
    dsimp [G]
    field_simp; ring
  have hcont : ContinuousOn G (Icc (0 : ℝ) L) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn G (Icc (0 : ℝ) L) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hS t (interior_subset ht))))
  have hg := hm ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  have hp := mul_le_mul_of_nonneg_right hg (Real.exp_pos (-r * L)).le
  dsimp [G] at hp
  simp only [mul_zero, Real.exp_zero, one_mul] at hp
  rw [mul_right_comm, ← Real.exp_add, show r * L + -r * L = 0 by ring, Real.exp_zero,
    one_mul] at hp
  linarith

/-- The long pulse turns a nonnegative incoming angular lag and
the lower source `3*lambda/8` into the endpoint bound needed by the tail. -/
private theorem pulse_endpoint_lower (c : Parameters) {Q S : ℝ → ℝ} (hQ₀ : 0 ≤ Q 0)
    (hQ : ∀ t ∈ Icc (0 : ℝ) c.pulseLength,
      HasDerivAt Q (S t - (1 - c.lam) * Q t) t)
    (hS : ∀ t ∈ Icc (0 : ℝ) c.pulseLength, 3 * c.lam / 8 ≤ S t) :
    c.lam / 4 ≤ Q c.pulseLength := by
  have pulse_memory_small (c : Parameters) :
      Real.exp (-(1 - c.lam) * c.pulseLength) ≤ 1 / 3 := by
    have htime : 2 ≤ (1 - c.lam) * c.pulseLength := by
      unfold Parameters.pulseLength
      rw [← mul_div_assoc]
      apply (le_div_iff₀ c.lam_pos).mpr
      linarith [c.lam_lt]
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp ((1 - c.lam) * c.pulseLength)]
  have hr : 0 < 1 - c.lam := by linarith [c.lam_lt]
  have hlower := ode_lower_barrier hr c.pulseLength_pos.le hQ hS
  have hm := pulse_memory_small c
  have he := Real.exp_pos (-(1 - c.lam) * c.pulseLength)
  have hpos : 0 ≤ (3 * c.lam / 8) / (1 - c.lam) := by have hl := c.lam_pos; positivity
  have hdiv : 3 * c.lam / 8 ≤ (3 * c.lam / 8) / (1 - c.lam) := by
    apply (le_div_iff₀ hr).mpr
    nlinarith [c.lam_pos]
  have hmain :=
      mul_le_mul hdiv (show (2 / 3 : ℝ) ≤ 1 - Real.exp (-(1 - c.lam) * c.pulseLength) by linarith)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) hpos
  have hini := mul_nonneg hQ₀ he.le
  nlinarith

/-! ## Binding the pulse formulas to the corrected histories -/

open OutgoingHistories
open OutgoingTail (TailData)
open UniformAngularReset (ResetWitness)

variable {d : TailData} {K : ℝ}

/-- One-sided equality before the endpoint determines the true radial
derivative there as well, since both profiles are smooth. -/
private theorem E_radial_before (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
    (hy : y ≤ d.core.endpoint) :
    dY (E w) (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) *
      (slope d.core.dropLength d.core.lam y - 1 / 2) := by
  have hd := ((radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y).mul_const
    (shape eta)).hasDerivWithinAt (s := Iic d.core.endpoint)
  have hd' := hd.congr (fun t ht ↦ E_before w eta ht) (E_before w eta hy)
  have he := (uniqueDiffOn_Iic d.core.endpoint y hy).eq_deriv _
    (dY_hasDerivAt (E_smooth w) (y, eta)).hasDerivWithinAt hd'
  rw [he]
  unfold angular
  ring

/-- Before the endpoint the parameter derivative of `E` is `-shapeGradient` times `E`. -/
private theorem E_parameter_before (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
    (hy : y ≤ d.core.endpoint) :
    dEta (E w) (y, eta) = E w (y, eta) * (-shapeGradient eta) := by
  have hd := (UniformAngularReset.shape_hasDerivAt eta).const_mul
    (radialAmplitude d.core.P d.core.dropLength d.core.lam y)
  have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun t ↦ E_before w t hy))
  rw [(dEta_hasDerivAt (E_smooth w) (y, eta)).unique hd', E_before w eta hy]
  unfold angular shapeGradient
  ring

/-- During the pulse the logarithmic radial derivative of `H`. -/
private theorem H_radial_ratio_pulse (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    dY (H w) (d.core.pulseStart + y, eta) / H w (d.core.pulseStart + y, eta) =
      -d.core.lam := by
  have H_radial_ratio_before (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
      (hy : y ≤ d.core.endpoint) :
      dY (H w) (y, eta) / H w (y, eta) = slope d.core.dropLength d.core.lam y := by
    have hd := (((hasDerivAt_id y).div_const 2).exp).fun_mul
      (dY_hasDerivAt (E_smooth w) (y, eta))
    have he := (dY_hasDerivAt (H_smooth w) (y, eta)).unique hd
    rw [he, E_radial_before w eta hy, ← E_before w eta hy]
    unfold H
    dsimp only [Prod.fst, id_eq]
    field_simp [(Real.exp_pos (y / 2)).ne', (E_pos w (y, eta)).ne']; ring
  rw [H_radial_ratio_before w eta (by dsimp [Parameters.endpoint]; linarith)]
  apply slope_hold d.core.dropLength_pos.le
  have hh := d.core.pulseStart_ge_hold
  dsimp [Parameters.holdStart] at hh
  linarith

/-- During the pulse the averaged field `Ubar` is `E` times the normalized lag. -/
theorem Ubar_pulse (w : ResetWitness d K) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy' : y ≤ d.core.pulseLength) :
    Ubar d amp (d.core.pulseStart + y, eta) =
      E w (d.core.pulseStart + y, eta) * normalizedLag d.core amp eta y := by
  rw [Ubar, M_eq_massMoment,
    E_before w eta (by dsimp [Parameters.endpoint]; linarith)]
  unfold normalizedLag X
  dsimp only [Prod.fst]
  field_simp [(Real.exp_pos (d.core.pulseStart + y)).ne',
    (angular_pos d.core.P_pos d.core.dropLength d.core.lam (d.core.pulseStart + y, eta)).ne']

/-- During the pulse the parameter derivative of `Ubar`. -/
theorem Ubar_parameter_pulse (w : ResetWitness d K) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    dEta (Ubar d amp) (d.core.pulseStart + y, eta) =
      E w (d.core.pulseStart + y, eta) *
        (deriv (fun t ↦ normalizedLag d.core amp t y) eta -
          shapeGradient eta * normalizedLag d.core amp eta y) := by
  have hn := (normalizedLag_eta_hasDerivAt d.core
    ((ha.differentiable (by simp) eta).hasDerivAt) hy).differentiableAt.hasDerivAt
  have hd := (dEta_hasDerivAt (E_smooth w) (d.core.pulseStart + y, eta)).mul hn
  have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun t ↦ Ubar_pulse w amp t hy'))
  have he := (dEta_hasDerivAt (Ubar_smooth d ha) (d.core.pulseStart + y, eta)).unique hd'
  rw [he, E_parameter_before w eta (by dsimp [Parameters.endpoint]; linarith)]
  ring

/-- During the pulse the angular stress source `Sq` equals the explicit `pulseAngularSource`. -/
private theorem Sq_pulse (w : ResetWitness d K) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    Sq w amp (d.core.pulseStart + y, eta) = pulseAngularSource d.core d.h amp eta y := by
  have E_parameter_ratio_before (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
      (hy : y ≤ d.core.endpoint) :
      dEta (E w) (y, eta) / E w (y, eta) = -shapeGradient eta := by
    rw [E_parameter_before w eta hy]
    field_simp [(E_pos w (y, eta)).ne']
  rw [Sq_formula, H_radial_ratio_pulse w eta hy hy',
    E_parameter_ratio_before w eta (by dsimp [Parameters.endpoint]; linarith),
    W_formula d, Ubar_pulse w amp eta hy', Ubar_parameter_pulse w ha eta hy hy',
    pulse_U_eq w amp eta hy hy', E_before w eta (by dsimp [Parameters.endpoint]; linarith)]
  dsimp only [Prod.snd, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor,
    pulseAngularSource]
  ring

/-- During the pulse the time derivative of the shear quotient `Qs`. -/
private theorem Qs_pulse_hasDerivAt (w : ResetWitness d K) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    HasDerivAt (fun t ↦ Qs w amp (d.core.pulseStart + t, eta))
      (pulseAngularSource d.core d.h amp eta y -
        (1 - d.core.lam) * Qs w amp (d.core.pulseStart + y, eta)) y := by
  have hd := (Qs_hasDerivAt w ha (d.core.pulseStart + y, eta)).comp y
    ((hasDerivAt_id y).const_add d.core.pulseStart)
  rw [Sq_pulse w ha eta hy hy', H_radial_ratio_pulse w eta hy hy'] at hd
  simp only [mul_one, Function.comp_def] at hd
  exact hd

/-- The angular lag at the endpoint, initially conditional only
on its incoming sign and explicit schedule/amplitude bounds. -/
private theorem Qs_endpoint_lower_of_nonnegative_entry (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    (herr : sourceConstant d.core.P d.core.m * d.core.lam ^ 29 ≤ 1 / 8)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hentry : 0 ≤ Qs w amp (d.core.pulseStart, eta)) :
    d.core.lam / 4 ≤ Qs w amp (d.core.endpoint, eta) := by
  exact pulse_endpoint_lower d.core
    (Q := fun t ↦ Qs w amp (d.core.pulseStart + t, eta))
    (S := pulseAngularSource d.core d.h amp eta)
    (by simpa only [add_zero] using hentry)
    (fun t ht ↦ Qs_pulse_hasDerivAt w ha eta ht.1 ht.2)
    (fun t ht ↦ pulseAngularSource_lower d hwait hsmall herr
      ((ha.differentiable (by simp) eta).hasDerivAt) heta hamp hamp' ht.1)

/-- Exact stability estimate for a scalar lag around a constant source.
The source error is allowed to have either sign. -/
private theorem ode_equilibrium_error {r s δ L : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    {Q S : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc (0 : ℝ) L, HasDerivAt Q (S t - r * Q t) t)
    (hS : ∀ t ∈ Icc (0 : ℝ) L, |S t - s| ≤ δ) :
    |Q L - s / r| ≤ |Q 0 - s / r| * Real.exp (-r * L) + δ / r := by
  have hlo := ode_lower_barrier hr hL hQ
    (s := s - δ) (fun t ht ↦ by have h := (abs_le.mp (hS t ht)).1; linarith)
  have hneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      HasDerivAt (fun t ↦ -Q t) (-S t - r * (-Q t)) t := by
    convert! (hQ t ht).neg using 1
    ring
  have hhi := ode_lower_barrier hr hL hneg
    (s := -(s + δ)) (S := fun t ↦ -S t)
    (fun t ht ↦ by grind)
  have he : 0 ≤ Real.exp (-r * L) := (Real.exp_pos _).le
  have hp := mul_le_mul_of_nonneg_right (le_abs_self (Q 0 - s / r)) he
  have hm := mul_le_mul_of_nonneg_right (neg_abs_le (Q 0 - s / r)) he
  have hδr : 0 ≤ δ / r := div_nonneg hδ hr.le
  have hδe := mul_nonneg hδr he
  rw [abs_le]
  constructor
  · rw [sub_div] at hlo
    nlinarith
  · rw [neg_div, add_div] at hhi
    nlinarith

/-- Uniform angular-lag error throughout the pulse; the incoming
error is retained explicitly for the shaped-wait theorem to supply. -/
theorem Qs_pulse_equilibrium_error (w : ResetWitness d K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    |Qs w amp (d.core.pulseStart + y, eta) -
      (d.core.lam - d.h + (1 / 2 - d.h) * eta * shapeGradient eta) / (1 - d.core.lam)| ≤
      |Qs w amp (d.core.pulseStart, eta) -
        (d.core.lam - d.h + (1 / 2 - d.h) * eta * shapeGradient eta) / (1 - d.core.lam)| *
          Real.exp (-(1 - d.core.lam) * y) +
        sourceConstant d.core.P d.core.m * d.core.lam ^ 30 / (1 - d.core.lam) := by
  have h := ode_equilibrium_error (show 0 < 1 - d.core.lam by linarith [d.core.lam_lt])
    (show 0 ≤ sourceConstant d.core.P d.core.m * d.core.lam ^ 30 by
      have hc := sourceConstant_pos d.core.P_pos d.core.m; positivity) hy
    (Q := fun t ↦ Qs w amp (d.core.pulseStart + t, eta))
    (S := pulseAngularSource d.core d.h amp eta)
    (fun t ht ↦ Qs_pulse_hasDerivAt w ha eta ht.1 (ht.2.trans hy'))
    (fun t ht ↦ pulseAngularSource_error_bound d.core hwait hsmall d.h_pos.le d.h_lt_half.le
      ((ha.differentiable (by simp) eta).hasDerivAt) heta hamp hamp' ht.1)
  simpa only [add_zero] using h

/-- The final energy-closing amplitude, including the angular reset, is
the amplitude used in this endpoint theorem. -/
theorem corrected_Qs_endpoint_lower (w : ResetWitness d K) (hK : 0 < K)
    (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
    (hscale : CorrectedPulseAmplitude.combinedScale d K ≤ 1 / 1000)
    (hpulse : sourceConstant d.core.P d.core.m * d.core.lam ^ 29 ≤ 1 / 8)
    (hh₁ : d.h ≤ 1 / 100)
    (hhT : d.h ≤ Real.exp (-(d.core.holdStart + 3 / 5)) / 8)
    {eta : ℝ} (heta : |eta| ≤ 1) :
    d.core.lam / 4 ≤ Qs w (CorrectedPulseAmplitude.amplitude d w.coefficients)
      (d.core.endpoint, eta) := by
  have Qs_endpoint_lower (w : ResetWitness d K)
      (hwait : d.core.wait = 60 * Real.log (1 / d.core.lam)) (hsmall : d.core.lam ≤ 1 / 120)
      (hpulse : sourceConstant d.core.P d.core.m * d.core.lam ^ 29 ≤ 1 / 8)
      (hh₁ : d.h ≤ 1 / 100)
      (hhT : d.h ≤ Real.exp (-(d.core.holdStart + 3 / 5)) / 8)
      {amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ amp) {eta : ℝ}
      (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |deriv amp eta| ≤ 1) :
      d.core.lam / 4 ≤ Qs w amp (d.core.endpoint, eta) :=
    Qs_endpoint_lower_of_nonnegative_entry w hwait hsmall hpulse ha heta hamp hamp'
      (OutgoingEntranceCone.canonical_Qs_pos_at_pulseStart w ha hh₁ hhT heta).le
  have hs := CorrectedPulseAmplitude.amplitude_spec w hK hsmall hwait hscale
  have heta₂ : eta ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one eta).mpr heta
  have hb := hs.2 eta heta₂
  apply Qs_endpoint_lower w hwait hsmall hpulse hh₁ hhT hs.1 heta
  · rw [abs_of_pos (CorrectedPulseAmplitude.amplitude_pos d w.coefficients eta)]
    linarith [hb.2.1]
  · linarith

/-! ## The axial identity and the pressure remainder -/

/-- The axial history error collecting the energy source and pressure terms along the pulse. -/
@[expose] noncomputable def axialHistoryError (w : ResetWitness d K) (amp : ℝ → ℝ)
    (eta y : ℝ) : ℝ :=
  let p := (d.core.pulseStart + y, eta)
  (1 - W d amp p) * pulseRatio d.core amp (y, eta) +
    ((4 * d.h * eta * S w amp p - (1 - eta ^ 2) * dEta (S w amp) p) / X p +
      4 * (1 / 2 + d.h) * eta * Pi w p - (1 - eta ^ 2) * dEta (Pi w) p) / E w p

/-- Exact substitution in the integrated axial stress. The error is an
explicit expression in the same constructed energy and pressure histories. -/
private theorem Ns_pulse_identity (w : ResetWitness d K) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    Ns w amp (d.core.pulseStart + y, eta) / E w (d.core.pulseStart + y, eta) =
      -pulseRatio d.core amp (y, eta) +
        ((1 / 2 - d.h) + (1 / 2 - d.h) * eta * shapeGradient eta) * normalizedLag d.core amp eta y -
        (1 / 2 - d.h) * eta * deriv (fun t ↦ normalizedLag d.core amp t y) eta +
        axialHistoryError w amp eta y := by
  have Ns_integrated_Ubar (w : ResetWitness d K) {amp : ℝ → ℝ} (p : Point) :
      Ns w amp p = -W d amp p * U d amp p +
        StressAlgebra.axialExponent d.h * (Ubar d amp p - p.2 * dEta (Ubar d amp) p) +
        (4 * d.h * p.2 * S w amp p - StressAlgebra.coordinateFactor p.2 * dEta (S w amp) p) / X p +
        4 * StressAlgebra.velocityExponent d.h * p.2 * Pi w p -
          StressAlgebra.coordinateFactor p.2 * dEta (Pi w) p := by
    rw [Ns_integrated, Ubar_parameter d]
    unfold Ubar
    ring
  rw [Ns_integrated_Ubar w, pulse_U_eq w amp eta hy hy', Ubar_pulse w amp eta hy',
    Ubar_parameter_pulse w ha eta hy hy']
  dsimp only [Prod.snd, StressAlgebra.axialExponent, StressAlgebra.velocityExponent,
    StressAlgebra.coordinateFactor, axialHistoryError]
  field_simp [(E_pos w (d.core.pulseStart + y, eta)).ne']; ring

/-- Before the endpoint the pressure history agrees with the future pressure of
`FuturePressureBounds`. -/
private theorem Pi_before (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.endpoint) :
    Pi w (y, eta) = FuturePressureBounds.futurePressure d y eta := by
  have hI : (∫ t in (0 : ℝ)..y, pressureWeight w (t, eta)) =
      (shape eta ^ 2 / 2) *
        ∫ t in (0 : ℝ)..y, radialAmplitude d.core.P d.core.dropLength d.core.lam t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ d.core.endpoint := ((uIcc_of_le hy ▸ ht).2).trans hy'
    change E w (t, eta) ^ 2 / 2 = _
    rw [E_before w eta ht']
    unfold angular
    ring
  rw [FuturePressureBounds.futurePressure_eq_radial_history d hy hy' eta]
  change initialPi d eta + (∫ t in (0 : ℝ)..y, pressureWeight w (t, eta)) = _
  rw [hI]
  unfold initialPi
  ring

/-- Uniform value and first parameter derivative bounds for the canonical pressure throughout the
pulse. -/
theorem pulse_pressure_bounds (w : ResetWitness d K) {eta y : ℝ}
    (heta : |eta| ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    |Pi w (d.core.pulseStart + y, eta)| ≤ (FuturePressureBounds.envelopeConstant / 2) *
        E w (d.core.pulseStart + y, eta) ^ 2 ∧
      |dEta (Pi w) (d.core.pulseStart + y, eta)| ≤
        2 * FuturePressureBounds.envelopeConstant * |eta| *
            E w (d.core.pulseStart + y, eta) ^ 2 := by
  have Pi_parameter_before (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
      (hy : 0 ≤ y) (hy' : y ≤ d.core.endpoint) :
      dEta (Pi w) (y, eta) = deriv (FuturePressureBounds.futurePressure d y) eta := by
    rw [dEta_eq_deriv (Pi_smooth w)]
    have he : (fun eta ↦ Pi w (y, eta)) = FuturePressureBounds.futurePressure d y :=
      funext (fun eta ↦ Pi_before w eta hy hy')
    rw [he]
  have hy₀ : 0 ≤ d.core.pulseStart + y := by linarith [d.core.pulseStart_pos]
  have hyend : d.core.pulseStart + y ≤ d.core.endpoint := by
    dsimp [Parameters.endpoint]
    linarith
  rw [Pi_before w eta hy₀ hyend, Pi_parameter_before w eta hy₀ hyend, E_before w eta hyend]
  have h := FuturePressureBounds.uniform_pressure_bounds d hy₀ heta
  rw [OutgoingTail.finalAngular_before d eta hyend] at h
  exact ⟨h.1, h.2.1⟩

/-! ## Viscous coefficients on the pulse -/

/-- The radial coefficient `2 - 2 dY H / H`. -/
@[expose] noncomputable def radialA (w : ResetWitness d K) (p : Point) : ℝ :=
  2 - 2 * (dY (H w) p / H w p)

/-- The shear coefficient `2 dY U / E`. -/
@[expose] noncomputable def shearB (w : ResetWitness d K) (amp : ℝ → ℝ) (p : Point) : ℝ :=
  2 * dY (U d amp) p / E w p

/-- The direction ratio `Ns / (E Qs)`. -/
@[expose] noncomputable def directionRatio (w : ResetWitness d K) (amp : ℝ → ℝ) (p : Point) : ℝ :=
  Ns w amp p / (E w p * Qs w amp p)

/-- The radial coefficient during the pulse. -/
theorem radialA_pulse (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    radialA w (d.core.pulseStart + y, eta) = 2 + 2 * d.core.lam := by
  rw [radialA, H_radial_ratio_pulse w eta hy hy']
  ring

/-- The radial derivative of `U` during the pulse. -/
private theorem U_radial_pulse (w : ResetWitness d K) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    dY (U d amp) (d.core.pulseStart + y, eta) =
      E w (d.core.pulseStart + y, eta) *
        (deriv (fun t ↦ pulseRatio d.core amp (t, eta)) y -
          (1 / 2 + d.core.lam) * pulseRatio d.core amp (y, eta)) := by
  have E_radial_pulse (w : ResetWitness d K) (eta : ℝ) {y : ℝ}
      (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
      dY (E w) (d.core.pulseStart + y, eta) =
        E w (d.core.pulseStart + y, eta) * (-(1 / 2 + d.core.lam)) := by
    have hyend : d.core.pulseStart + y ≤ d.core.endpoint := by
      dsimp [Parameters.endpoint]
      linarith
    rw [E_radial_before w eta hyend, ← E_before w eta hyend,
      slope_hold d.core.dropLength_pos.le (by
        have h := d.core.pulseStart_ge_hold
        dsimp [Parameters.holdStart] at h
        linarith)]
    ring
  have hshift := (hasDerivAt_id y).const_add d.core.pulseStart
  have hU := (dY_hasDerivAt (U_smooth d ha) (d.core.pulseStart + y, eta)).comp y hshift
  have hE := (dY_hasDerivAt (E_smooth w) (d.core.pulseStart + y, eta)).comp y hshift
  have hRsmooth : ContDiff ℝ ∞ (fun t ↦ pulseRatio d.core amp (t, eta)) :=
    (pulseRatio_contDiff d.core ha).comp (contDiff_id.prodMk contDiff_const)
  have hR := (hRsmooth.differentiable (by simp) y).hasDerivAt
  have hp := (hE.mul hR).hasDerivWithinAt (s := Icc (0 : ℝ) d.core.pulseLength)
  have hp' := hp.congr (fun t ht ↦ pulse_U_eq w amp eta ht.1 ht.2) (pulse_U_eq w amp eta hy hy')
  have he := (uniqueDiffOn_Icc d.core.pulseLength_pos y ⟨hy, hy'⟩).eq_deriv _
    hU.hasDerivWithinAt hp'
  simp only [mul_one] at he
  change dY (U d amp) (d.core.pulseStart + y, eta) =
    dY (E w) (d.core.pulseStart + y, eta) * pulseRatio d.core amp (y, eta) +
      E w (d.core.pulseStart + y, eta) * deriv (fun t ↦ pulseRatio d.core amp (t, eta)) y at he
  rw [he, E_radial_pulse w eta hy hy']
  ring

/-- The shear coefficient during the pulse. -/
theorem shearB_pulse (w : ResetWitness d K) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    shearB w amp (d.core.pulseStart + y, eta) = -pulseRatio d.core amp (y, eta) +
      2 * d.core.lam * (deriv (scaledPulse d.core amp eta) (d.core.lam * y) -
        pulseRatio d.core amp (y, eta)) := by
  rw [shearB, U_radial_pulse w ha eta hy hy', ← scaledPulse_deriv d.core amp eta y]
  field_simp [(E_pos w (d.core.pulseStart + y, eta)).ne']; ring

/-! ## Quantitative pulse jets and parameter sensitivity -/

/-- Only this upper derivative bound is used for the favorable cutoff sign. -/
theorem mainPulse_deriv_le_one {z : ℝ} (hz : 0 ≤ z) : deriv mainPulse z ≤ 1 := by
  have mainPulse_deriv_formula (z : ℝ) :
      deriv mainPulse z = sigma (50 * z) * (1 - sigma (z - 10)) -
        pulseRamp z * deriv sigma (z - 10) := by
    have hr : HasDerivAt pulseRamp (sigma (50 * z)) z :=
      hasDerivAt_primitive (sigma_contDiff.continuous.comp (continuous_const.mul continuous_id)) z
    have hs := (sigma_contDiff.differentiable (by simp) (z - 10)).hasDerivAt.comp z
      ((hasDerivAt_id z).sub_const 10)
    have h := hr.fun_mul ((hasDerivAt_const z (1 : ℝ)).fun_sub hs)
    change HasDerivAt mainPulse _ z at h
    rw [h.deriv]
    simp only [Function.comp_apply, id_eq]
    ring
  rw [mainPulse_deriv_formula]
  have hprod := mul_le_mul (sigma_le_one (50 * z))
    (show 1 - sigma (z - 10) ≤ 1 by linarith [sigma_nonneg (z - 10)])
    (sub_nonneg.mpr (sigma_le_one (z - 10))) zero_le_one
  have hcut := mul_nonneg (PulseAmplitude.pulseRamp_nonneg hz)
    (OutgoingTail.sigma_derivative_nonneg (z - 10))
  nlinarith

/-- A bound for the first derivative of the main pulse profile. -/
noncomputable def mainFirstBound : ℝ := 1 + Classical.choose
  (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 1)

/-- The main pulse derivative bound is positive. -/
theorem mainFirstBound_pos : 0 < mainFirstBound := by
  have h := (Classical.choose_spec (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 1)).1
  dsimp [mainFirstBound]
  linarith

/-- The main pulse derivative is bounded by `mainFirstBound`. -/
theorem main_first_le (z : ℝ) : |deriv mainPulse z| ≤ mainFirstBound := by
  have h := (Classical.choose_spec (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 1)).2 z
  rw [← iteratedDeriv_one]
  dsimp [mainFirstBound]
  linarith

/-- Derivative of the scaled pulse, with its amplitude and correction terms. -/
private theorem scaledPulse_deriv_formula (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
    deriv (scaledPulse c amp eta) (c.lam * y) =
      amp eta * deriv mainPulse (c.lam * y) +
        deriv (affineProfile c (parameterPolynomial eta) (amp eta)) y / c.lam := by
  have hs := scaledPulse_deriv c amp eta y
  have heq : (fun t ↦ pulseRatio c amp (t, eta)) =
      forcing c (parameterPolynomial eta) (amp eta) :=
    funext (fun t ↦ (forcing_eq_pulseRatio c amp eta t).symm)
  rw [heq] at hs
  have hf := forcing_jet_formula c (parameterPolynomial eta) (amp eta) 1 y
  simp only [iteratedDeriv_one, pow_one] at hf
  rw [hf] at hs
  field_simp [c.lam_pos.ne']
  linear_combination hs

/-- The constant `384 * correctionJetBound 0` for the value of the moment repair. -/
noncomputable def valueRepairConstant (P m : ℝ) : ℝ := 384 * correctionJetBound P m 0
/-- The constant `384 * correctionJetBound 1` for the derivative of the moment repair. -/
noncomputable def derivativeRepairConstant (P m : ℝ) : ℝ := 384 * correctionJetBound P m 1

/-- The value repair constant is positive. -/
theorem valueRepairConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < valueRepairConstant P m := mul_pos (by norm_num) (correctionJetBound_pos hP m 0)
/-- The derivative repair constant is positive. -/
theorem derivativeRepairConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < derivativeRepairConstant P m := mul_pos (by norm_num) (correctionJetBound_pos hP m 1)

/-- Bounds for the moment correction of the scaled pulse. -/
theorem scaledPulse_correction_bounds (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (amp : ℝ → ℝ) {eta : ℝ} (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (y : ℝ) :
    |pulseRatio c amp (y, eta) - amp eta * mainPulse (c.lam * y)| ≤
        valueRepairConstant c.P c.m * c.lam ^ 2 ∧
      |deriv (scaledPulse c amp eta) (c.lam * y) - amp eta * deriv mainPulse (c.lam * y)| ≤
        derivativeRepairConstant c.P c.m * c.lam := by
  have hq : |parameterPolynomial eta| + |amp eta| ≤ 6 := by
    linarith [parameterPolynomial_bound heta]
  have hb (k : ℕ) : |iteratedDeriv k (affineProfile c (parameterPolynomial eta) (amp eta)) y| ≤
      384 * correctionJetBound c.P c.m k * c.lam ^ 2 := by
    apply (affineProfile_jet_bound c hsmall _ _ k y).trans
    have hc := correctionJetBound_pos c.P_pos c.m k
    calc
      _ ≤ correctionJetBound c.P c.m k * (64 * c.lam ^ 2) * 6 := by
        gcongr
        exact exponential_correction_quadratic c.lam_pos
      _ = _ := by ring
  constructor
  · rw [← forcing_eq_pulseRatio c amp eta y]
    simpa only [forcing, add_sub_cancel_left, iteratedDeriv_zero, valueRepairConstant] using hb 0
  · rw [scaledPulse_deriv_formula, add_sub_cancel_left, abs_div, abs_of_pos c.lam_pos]
    apply (div_le_iff₀ c.lam_pos).mpr
    simpa only [iteratedDeriv_one, derivativeRepairConstant, pow_two, mul_assoc] using hb 1

/-- The constant `2 * mainFirstBound + derivativeRepairConstant` for the scaled pulse derivative. -/
noncomputable def derivativeConstant (P m : ℝ) : ℝ :=
  2 * mainFirstBound + derivativeRepairConstant P m

/-- The scaled pulse derivative constant is positive. -/
theorem derivativeConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < derivativeConstant P m := by
  have hm := mainFirstBound_pos
  have hc := derivativeRepairConstant_pos hP m
  dsimp [derivativeConstant]
  positivity

/-- The derivative of the scaled pulse is bounded by `derivativeConstant`. -/
theorem scaledPulse_deriv_abs_le (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (amp : ℝ → ℝ) {eta : ℝ} (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (y : ℝ) :
    |deriv (scaledPulse c amp eta) (c.lam * y)| ≤ derivativeConstant c.P c.m := by
  have he := (scaledPulse_correction_bounds c hsmall amp heta hamp y).2
  have hm : |amp eta * deriv mainPulse (c.lam * y)| ≤ 2 * mainFirstBound := by
    rw [abs_mul]
    exact (mul_le_mul hamp (main_first_le _) (abs_nonneg _) (by norm_num)).trans
      (by nlinarith [mainFirstBound_pos])
  have hc := mul_le_mul_of_nonneg_left (show c.lam ≤ 1 by linarith [c.lam_lt])
    (derivativeRepairConstant_pos c.P_pos c.m).le
  have htriangle := abs_add_le (deriv (scaledPulse c amp eta) (c.lam * y) -
    amp eta * deriv mainPulse (c.lam * y)) (amp eta * deriv mainPulse (c.lam * y))
  rw [sub_add_cancel] at htriangle
  dsimp [derivativeConstant]
  nlinarith

/-- A finer bound for the affine pulse lag. -/
private theorem affineLag_fine_abs_le (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    (q A : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |affineLag c q A y| ≤ 3 * mainBound * |A| +
      (prefixBound c.P c.m 0 * |q| + 192 * correctionJetBound c.P c.m 0 * (|q| + |A|)) *
          c.lam ^ 2 := by
  have forcing_fine_abs_le (c : Parameters) (hsmall : c.lam ≤ 1 / 120) (q A y : ℝ) :
      |forcing c q A y| ≤ mainBound * |A| +
        64 * correctionJetBound c.P c.m 0 * (|q| + |A|) * c.lam ^ 2 := by
    have hc := affineProfile_jet_bound c hsmall q A 0 y
    simp only [iteratedDeriv_zero] at hc
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exponential_correction_quadratic c.lam_pos)
        (correctionJetBound_pos c.P_pos c.m 0).le) (by positivity : 0 ≤ |q| + |A|)
    have hm : |A * mainPulse (c.lam * y)| ≤ mainBound * |A| := by
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (mainPulse_abs_le (c.lam * y)) (abs_nonneg A)]
    apply (abs_add_le _ _).trans
    change |A * mainPulse (c.lam * y)| + |affineProfile c q A y| ≤ _
    nlinarith
  have hB : 0 ≤ mainBound * |A| + 64 * correctionJetBound c.P c.m 0 * (|q| + |A|) * c.lam ^ 2 := by
    have hm := mainBound_pos
    have hc := correctionJetBound_pos c.P_pos c.m 0
    positivity
  have hc := (convolution_abs_le (decay_pos c) hB hy (forcing_contDiff c q A).continuous
    (fun t _ ↦ forcing_fine_abs_le c hsmall q A t)).trans (decay_div_le_three c hB)
  have hi := initial_memory_bound c hwait hsmall q hy
  have ht := abs_add_le ((prefixCoefficient c 0 * q) * Real.exp (-decay c * y))
    (convolution (decay c) (forcing c q A) y)
  change |affineLag c q A y| ≤ _ at ht
  nlinarith

/-- The constant `4 * prefixBound + 960 * correctionJetBound` in the parameter derivative of the
lag. -/
noncomputable def parameterLagConstant (P m : ℝ) : ℝ :=
  4 * prefixBound P m 0 + 960 * correctionJetBound P m 0

/-- The parameter lag constant is positive. -/
theorem parameterLagConstant_pos {P : ℝ} (hP : 0 < P) (m : ℝ) :
    0 < parameterLagConstant P m := by
  have hp := prefixBound_pos hP m 0
  have hc := correctionJetBound_pos hP m 0
  dsimp [parameterLagConstant]
  positivity

/-- The parameter derivative has the small amplitude-derivative factor;
the remaining dependence is quadratically small in lambda. -/
theorem normalizedLag_parameter_fine_bound (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    {amp : ℝ → ℝ} {eta amp' : ℝ} (ha : HasDerivAt amp amp' eta)
    (heta : |eta| ≤ 1) (hamp' : |amp'| ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    |deriv (fun t ↦ normalizedLag c amp t y) eta| ≤
      3 * mainBound * |amp'| + parameterLagConstant c.P c.m * c.lam ^ 2 := by
  rw [(normalizedLag_eta_hasDerivAt c ha hy).deriv]
  apply (affineLag_fine_abs_le c hwait hsmall _ _ hy).trans
  have hq : |1 + 3 * eta ^ 2| ≤ 4 := by cega
  have hp := mul_le_mul_of_nonneg_left hq (prefixBound_pos c.P_pos c.m 0).le
  have hs := mul_le_mul_of_nonneg_left (show |1 + 3 * eta ^ 2| + |amp'| ≤ 5 by linarith)
    (correctionJetBound_pos c.P_pos c.m 0).le
  have hcoeff : prefixBound c.P c.m 0 * |1 + 3 * eta ^ 2| +
      192 * correctionJetBound c.P c.m 0 * (|1 + 3 * eta ^ 2| + |amp'|) ≤
          parameterLagConstant c.P c.m := by
    dsimp [parameterLagConstant]
    nlinarith
  exact add_le_add_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg c.lam)) _

/-! ## The coefficient in the pulse-direction expansion -/

/-- The geometric source `(1/2 - h) eta shapeGradient`. -/
@[expose] noncomputable def geometricSource (d : TailData) (eta : ℝ) : ℝ :=
  (1 / 2 - d.h) * eta * shapeGradient eta

/-- The numerator `lam - h + geometricSource` of the angular equilibrium. -/
@[expose] noncomputable def equilibriumNumerator (d : TailData) (eta : ℝ) : ℝ :=
  d.core.lam - d.h + geometricSource d eta

/-- The angular equilibrium `equilibriumNumerator / (1 - lam)`. -/
@[expose] noncomputable def angularEquilibrium (d : TailData) (eta : ℝ) : ℝ :=
  equilibriumNumerator d eta / (1 - d.core.lam)

/-- The coefficient of the scaled pulse derivative in the direction expansion. -/
noncomputable def derivativeCoefficient (d : TailData) (eta : ℝ) : ℝ :=
  d.core.lam * ((1 / 2 - d.h) + geometricSource d eta) * (1 - d.core.lam) /
    (decay d.core ^ 2 * equilibriumNumerator d eta)

/-- The geometric source is nonnegative. -/
theorem geometricSource_nonneg (d : TailData) (eta : ℝ) : 0 ≤ geometricSource d eta := by
  have h := mul_nonneg (show 0 ≤ 1 / 2 - d.h by linarith [d.h_lt_half])
    (by rw [eta_mul_shapeGradient]; positivity : 0 ≤ eta * shapeGradient eta)
  simpa only [geometricSource, mul_assoc] using h

/-- The equilibrium numerator is positive. -/
theorem equilibriumNumerator_pos (d : TailData) (eta : ℝ) : 0 < equilibriumNumerator d eta := by
  have hg := geometricSource_nonneg d eta
  dsimp [equilibriumNumerator]
  linarith [d.h_small, d.core.lam_pos]

/-- Two-sided bounds for the geometric source and the equilibrium numerator. -/
theorem pulse_geometric_bounds (d : TailData) {eta : ℝ} (heta : |eta| ≤ 1) :
    (1 / 2 - d.h) + geometricSource d eta ≤ 1 ∧
      d.core.lam / 2 + (2 / 5) * eta ^ 2 ≤ equilibriumNumerator d eta := by
  obtain ⟨hg₁, hg₂⟩ := eta_shapeGradient_bounds heta
  have hD : (2 / 5 : ℝ) ≤ 1 / 2 - d.h := by linarith [d.h_small, d.core.lam_lt]
  have hc₁ := mul_le_mul_of_nonneg_left hg₁ (show 0 ≤ 1 / 2 - d.h by linarith)
  have hc₂ := mul_le_mul_of_nonneg_left hg₂ (show 0 ≤ 1 / 2 - d.h by linarith)
  have hc₃ := mul_le_mul_of_nonneg_right hD (sq_nonneg eta)
  dsimp [geometricSource, equilibriumNumerator] at *
  constructor <;> nlinarith [d.h_pos, d.h_small]

/-- The derivative coefficient is nonnegative. -/
theorem derivativeCoefficient_nonneg (d : TailData) (eta : ℝ) :
    0 ≤ derivativeCoefficient d eta := by
  have hg := geometricSource_nonneg d eta
  have hA := (equilibriumNumerator_pos d eta).le
  have hD : 0 ≤ 1 / 2 - d.h := by linarith [d.h_lt_half]
  have hr : 0 ≤ 1 - d.core.lam := by linarith [d.core.lam_lt]
  have hl := d.core.lam_pos.le
  dsimp [derivativeCoefficient]
  positivity

/-- A concrete version of `C_d <= 2+o(1)`, uniform in the parameter. -/
theorem derivativeCoefficient_le (d : TailData)
    (hsmall : d.core.lam ≤ 1 / 100000) (hh : d.h ≤ d.core.lam / 100000) (eta : ℝ) :
    derivativeCoefficient d eta ≤ 2001 / 1000 := by
  have hb : (49999 / 100000 : ℝ) ≤ decay d.core := by dsimp [decay]; linarith
  have hb₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 49999 / 100000) hb 2
  have hbase : (1 / 2 : ℝ) ≤ (2001 / 1000) * decay d.core ^ 2 * (99999 / 100000) := by linarith
  have hg := geometricSource_nonneg d eta
  have hD : 0 ≤ 1 / 2 - d.h := by linarith [d.h_lt_half]
  have hA : (99999 / 100000) * d.core.lam + geometricSource d eta ≤ equilibriumNumerator d eta := by
    cas
  have hnum : d.core.lam * ((1 / 2 - d.h) + geometricSource d eta) * (1 - d.core.lam) ≤
      d.core.lam * (1 / 2 + geometricSource d eta) := by
    have hm := mul_le_mul_of_nonneg_left (show 1 - d.core.lam ≤ 1 by linarith [d.core.lam_pos])
      (mul_nonneg d.core.lam_pos.le (add_nonneg hD hg))
    have hh' := mul_le_mul_of_nonneg_left d.h_pos.le d.core.lam_pos.le
    nlinarith
  have hbase' := mul_le_mul_of_nonneg_right hbase d.core.lam_pos.le
  have hc : d.core.lam ≤ (2001 / 1000) * decay d.core ^ 2 := by nlinarith [d.core.lam_pos]
  have hc' := mul_le_mul_of_nonneg_right hc hg
  have hA' := mul_le_mul_of_nonneg_left hA
    (show 0 ≤ (2001 / 1000) * decay d.core ^ 2 by positivity)
  unfold derivativeCoefficient
  apply (div_le_iff₀
      (mul_pos (sq_pos_of_pos (decay_pos d.core)) (equilibriumNumerator_pos d eta))).mpr
  nlinarith

/-- The main term of the pulse-direction expansion. -/
@[expose] noncomputable def mainDirection (d : TailData) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  ((1 - d.core.lam) / decay d.core) * pulseRatio d.core amp (y, eta) -
    derivativeCoefficient d eta * deriv (scaledPulse d.core amp eta) (d.core.lam * y)

/-- The field identity behind the normalized direction formula. -/
private theorem direction_identity_algebra {β C A r : ℝ} (lam R Z : ℝ)
    (hβ : β ≠ 0) (hA : A ≠ 0) (hr : r ≠ 0) (hrel : A = C - β) :
    -R + C * (R / β - lam * Z / β ^ 2) =
      A / r * (r / β * R - (lam * C * r / (β ^ 2 * A)) * Z) := by grind

/-- The mass expansion is inserted into the axial history. -/
theorem Ns_pulse_expansion (w : ResetWitness d K) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) (eta : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ d.core.pulseLength) :
    Ns w amp (d.core.pulseStart + y, eta) / E w (d.core.pulseStart + y, eta) =
      angularEquilibrium d eta * mainDirection d amp eta y +
        ((1 / 2 - d.h) + geometricSource d eta) * fullError d.core amp eta y -
        (1 / 2 - d.h) * eta * deriv (fun t ↦ normalizedLag d.core amp t y) eta +
        axialHistoryError w amp eta y := by
  have mainDirection_identity (d : TailData) (eta R Z : ℝ) :
      -R + ((1 / 2 - d.h) + geometricSource d eta) *
        (R / decay d.core - d.core.lam * Z / decay d.core ^ 2) =
      angularEquilibrium d eta * (((1 - d.core.lam) / decay d.core) * R -
        derivativeCoefficient d eta * Z) := by
    have hr : 1 - d.core.lam ≠ 0 := by linarith [d.core.lam_lt]
    apply direction_identity_algebra d.core.lam R Z (decay_pos d.core).ne'
      (equilibriumNumerator_pos d eta).ne' hr
    dsimp [equilibriumNumerator, decay]
    ring
  rw [Ns_pulse_identity w ha eta hy hy']
  unfold mainDirection
  rw [← mainDirection_identity]
  unfold fullError geometricSource
  ring

end NavierStokes.PulseCone

end
