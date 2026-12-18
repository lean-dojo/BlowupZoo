/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Cones.EntranceLags
public import NavierStokes.Profiles.Outgoing.Histories

/-!
# The admissible cone through the axial drop

The stress-cone fields `a`, `b_s` of (4.11) and the direction ratio `w = N_s/(E Q_s)` for the
corrected outgoing profile, on the preliminary window `[0, holdStart] × [-1, 1]` before the
shaped wait of Section A.3. The canonical histories of the outgoing profile are identified with
the scheduled lags, and the shear, which lives on the drop, is made small by a slow drop. The
parameters are chosen in the order `m`, `P`, `λ`, `h`, and on the window the cone test
`a - b_s w ≥ 4/5`, `2 b_s w + b_s²/a + (a - 2) w² ≤ 5/8` holds, which is the relaxed cone
condition (4.21) of Lemma 4.5. On the ideal past `a = 4/5` and `b_s = 0`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5, the reference inner profile and the axial transition: the test (A.24) of Lemma 4.5.
-/

public section

noncomputable section

open PDE.Analysis (hasDerivAt_primitive primitive)

namespace NavierStokes.OutgoingEntranceCone

open Set Filter MeasureTheory
open scoped Topology ContDiff
open OutgoingSchedule OutgoingTail NaturalAxisData

/-! ## The two small shear quantities in the cone test -/

/-- The scheduled shear `b_s = 2 k'(y) η / E` before the pulse. -/
noncomputable def shear (c : Parameters) (y η : ℝ) : ℝ :=
  2 * deriv (dropCoefficient c.m) y * η / angular c.P c.dropLength c.lam (y, η)

/-- The scheduled direction ratio `w = N_s / (E Q_s)`. -/
noncomputable def directionRatio (v : TailData) (y η : ℝ) : ℝ :=
  axialLag v y η /
    (angular v.core.P v.core.dropLength v.core.lam (y, η) * angularLag v.core v.h η y)

/-- The scheduled radial coefficient `a = 2 - 2l`. -/
@[expose] noncomputable def radialA (c : Parameters) (y : ℝ) : ℝ :=
  2 - 2 * slope c.dropLength c.lam y

/-- Before the pulse the shear is `2 ∂_y U / E`. -/
private theorem shear_eq_axial_ratio (c : Parameters) (amp : ℝ → ℝ) {y : ℝ}
    (hy : y < c.pulseStart) (η : ℝ) :
    shear c y η = 2 * deriv (fun t ↦ axial c amp (t, η)) y /
      angular c.P c.dropLength c.lam (y, η) := by
  have heq : (fun t ↦ axial c amp (t, η)) =ᶠ[𝓝 y] (fun t ↦ dropCoefficient c.m t * η) := by
    filter_upwards [Iio_mem_nhds hy] with t ht
    exact axial_before_pulse c amp η ht.le
  rw [heq.deriv_eq,
    ((((dropCoefficient_contDiff c.m_pos).differentiable (by simp) y).hasDerivAt).mul_const
        η).deriv]
  unfold shear
  ring

/-- On the drop `|b_s w| ≤ (4 axialBound / coneFloor) dropSpeed`. -/
private theorem shear_direction_drop_bound (v : TailData) {y η : ℝ}
    (hh1 : v.h ≤ 1 / 100) (hy : 1 ≤ y) (hy' : y ≤ v.core.dropLength + 1)
    (hη : |η| ≤ 1) (hP : Real.exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8) :
    |shear v.core y η * directionRatio v y η| ≤
      (4 * axialBound / coneFloor) * dropSpeed v.core.m := by
  have hy0 : 0 < y := by linarith
  have hyT : y ≤ v.core.holdStart := by dsimp [Parameters.holdStart]; linarith
  have hE := angular_pos v.core.P_pos v.core.dropLength v.core.lam (y, η)
  have hQ := angularLag_pos v.core v.h_pos.le hh1 hy0.le hyT hη hhT
  have hQb := angularLag_lower v.core v.h_pos.le hh1 hy0.le hyT hη hhT
  have hQη : coneFloor * η ^ 2 ≤ angularLag v.core v.h η y := by
    nlinarith [mul_pos coneFloor_pos (Real.exp_pos (-y))]
  have hd := dropCoefficient_deriv_bound v.core.m_pos hy0
  have hdy : |deriv (dropCoefficient v.core.m) y| * (1 + y) ≤ 2 * dropSpeed v.core.m := by
    have hmul := (le_div_iff₀ hy0).mp hd
    have h1 : |deriv (dropCoefficient v.core.m) y| ≤
        |deriv (dropCoefficient v.core.m) y| * y :=
      le_mul_of_one_le_right (abs_nonneg _) hy
    linarith
  have hN := axialLag_drop_bound v hh1 hy0.le hy' hη hP
  have hid : |shear v.core y η * directionRatio v y η| =
      (2 * |deriv (dropCoefficient v.core.m) y| * |η| * |axialLag v y η|) /
        (angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 * angularLag v.core v.h η y) := by
    simp only [shear, directionRatio, abs_mul, abs_div, abs_of_pos hE, abs_of_pos hQ, abs_two]
    ring
  rw [hid]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hE) hQ)).mpr
  have hnum : 2 * |deriv (dropCoefficient v.core.m) y| * |η| * |axialLag v y η| ≤
      4 * axialBound * dropSpeed v.core.m * η ^ 2 *
        angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    calc
      _ ≤ 2 * |deriv (dropCoefficient v.core.m) y| * |η| *
          (axialBound * |η| * (1 + y) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (2 * axialBound * η ^ 2 * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) *
          (|deriv (dropCoefficient v.core.m) y| * (1 + y)) := by rw [← sq_abs η]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hdy
          (show 0 ≤
              2 * axialBound * η ^ 2 * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 by
            have := axialBound_pos
            positivity)
        convert! h using 1
        ring
  apply hnum.trans
  have hc : 0 ≤ (4 * axialBound / coneFloor) * dropSpeed v.core.m *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    have := axialBound_pos
    have := coneFloor_pos
    have := dropSpeed_pos v.core.m_pos
    positivity
  have h := mul_le_mul_of_nonneg_left hQη hc
  convert! h using 1 <;> field_simp [coneFloor_pos.ne']

/-- Strict margins of the cone test on the drop, for a slow enough drop. -/
private theorem drop_cone_margins (v : TailData) {y η : ℝ}
    (hh1 : v.h ≤ 1 / 100) (hy : 1 ≤ y) (hy' : y ≤ v.core.dropLength + 1)
    (hη : |η| ≤ 1) (hP : Real.exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8)
    (he : dropSpeed v.core.m ≤ min (1 / 8) (coneFloor / (16 * axialBound))) :
    (7 / 4 : ℝ) ≤ radialA v.core y - shear v.core y η * directionRatio v y η ∧
      2 * shear v.core y η * directionRatio v y η + shear v.core y η ^ 2 / radialA v.core y +
        (radialA v.core y - 2) * directionRatio v y η ^ 2 ≤ 5 / 8 := by
  have he1 := he.trans (min_le_left _ _)
  have he2 := he.trans (min_le_right _ _)
  -- `E ≥ 1/2` on the drop, so `|b_s| ≤ 4 dropSpeed ≤ 1/2`
  have hsq' : shear v.core y η ^ 2 ≤ 1 / 4 := by
    have hy0 : 0 < y := by linarith
    have hs0 := dropSpeed_pos v.core.m_pos
    have hE := angular_pos v.core.P_pos v.core.dropLength v.core.lam (y, η)
    have hE2 : (1 / 4 : ℝ) ≤ angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
      have hexp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      have hm := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hy').trans hP) (Real.exp_pos
          (-y)).le
      rw [hexp] at hm
      nlinarith [angular_square_lower v.core hy0.le hy' hη]
    have hhalf : (1 / 2 : ℝ) ≤ angular v.core.P v.core.dropLength v.core.lam (y, η) := by nlinarith
    have hd : |deriv (dropCoefficient v.core.m) y| ≤ dropSpeed v.core.m :=
      (dropCoefficient_deriv_bound v.core.m_pos hy0).trans (div_le_self hs0.le hy)
    have hb : |shear v.core y η| ≤ 4 * dropSpeed v.core.m := by
      unfold shear
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hE]
      norm_num
      apply (div_le_iff₀ hE).mpr
      have hprod := mul_le_mul hd hη (abs_nonneg η) hs0.le
      have hden := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs0.le)
      nlinarith
    nlinarith [sq_abs (shear v.core y η), abs_nonneg (shear v.core y η)]
  have hsw := shear_direction_drop_bound v hh1 hy hy' hη hP hhT
  have hS : shear v.core y η * directionRatio v y η ≤ 1 / 4 := by
    have hc : (4 * axialBound / coneFloor) * dropSpeed v.core.m ≤ 1 / 4 := by
      have hmul := (le_div_iff₀ (mul_pos (by norm_num) axialBound_pos)).mp he2
      calc
        _ = 4 * axialBound * dropSpeed v.core.m / coneFloor := by ring
        _ ≤ 1 / 4 := (div_le_iff₀ coneFloor_pos).mpr (by nlinarith)
    exact (le_abs_self _).trans (hsw.trans hc)
  rw [show radialA v.core y = 2 by simp [radialA, slope_drop hy hy']]
  constructor <;> nlinarith

/-! ## A parameter-uniform bound at the shaped-wait entrance -/

/-- For `|η| ≤ 1`, `1/2 ≤ f(η) ≤ 1`. -/
theorem shape_interval {η : ℝ} (hη : |η| ≤ 1) : (1 / 2 : ℝ) ≤ shape η ∧ shape η ≤ 1 := by
  have hs := (sq_le_one_iff_abs_le_one _).mpr hη
  unfold shape
  rw [← one_div]
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 1 + η ^ 2)).mpr
    linarith
  · exact div_le_self (by norm_num) (by nlinarith [sq_nonneg η])

/-- The entrance time `e^m + 12`, the start of the hold. -/
@[expose] noncomputable def entranceTime (m : ℝ) : ℝ := Real.exp m + 12

/-- The hold starts at the entrance time. -/
theorem holdStart_eq_entranceTime (c : Parameters) : c.holdStart = entranceTime c.m := by
  unfold Parameters.holdStart Parameters.dropLength entranceTime
  ring

/-- The energy envelope `P² e^{2T}`. -/
@[expose] noncomputable def energyEnvelope (P T : ℝ) : ℝ := P ^ 2 * Real.exp (2 * T)

/-- Up to `T` the squared amplitude is below the envelope. -/
private theorem clockEnergy_le_envelope (c : Parameters) {y T : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T) :
    clockEnergy c y ≤ energyEnvelope c.P T := by
  have hb := (OutgoingPulseBounds.radialAmplitude_bounds c hy).2
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyT) c.P_pos.le
  have ha : 0 ≤ radialAmplitude c.P c.dropLength c.lam y :=
    (mul_pos c.P_pos (Real.exp_pos _)).le
  have hsq := pow_le_pow_left₀ ha (hb.trans he) 2
  simpa only [clockEnergy, energyEnvelope, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    using hsq

/-- Up to `T`, `E ≥ P e^{-T}/2`. -/
theorem angular_lower_envelope (c : Parameters) {y T η : ℝ} (hy : 0 ≤ y)
    (hyT : y ≤ T) (hη : |η| ≤ 1) :
    c.P * Real.exp (-T) / 2 ≤ angular c.P c.dropLength c.lam (y, η) := by
  have hb := (OutgoingPulseBounds.radialAmplitude_bounds c hy).1
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hyT)) c.P_pos.le
  have hp := mul_le_mul (he.trans hb) (shape_interval hη).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (mul_pos c.P_pos (Real.exp_pos _)).le
  simpa only [angular, div_eq_mul_inv, one_div, mul_one, one_mul] using hp

/-- Envelope bound for the pressure part of the axial lag. -/
theorem pressureAxialLag_le_envelope (v : TailData) {y T η : ℝ} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ T) (hyend : y ≤ v.core.endpoint) (hη : |η| ≤ 1) :
    |pressureAxialLag v y η| ≤ (3 + 4 * pressureBound) * |η| * energyEnvelope v.core.P T := by
  have hp := entrancePressure_bounds v hy hyend hη
  have hK : 0 ≤ energyEnvelope v.core.P T := by unfold energyEnvelope; positivity
  have hs := shape_interval hη
  have hss : shape η ^ 2 ≤ 1 := by nlinarith [shape_pos η]
  have hEE : angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 ≤
      energyEnvelope v.core.P T := by
    have h := mul_le_mul (clockEnergy_le_envelope v.core hy hyT) hss (sq_nonneg _) hK
    simpa only [angular, clockEnergy, mul_pow, mul_one] using h
  have hB : averagedEnergy v.core y η ≤ energyEnvelope v.core.P T := by
    have he : 1 ≤ Real.exp (2 * T) := Real.one_le_exp_iff.mpr (by linarith)
    have hinit : (5 / 6 : ℝ) * v.core.P ^ 2 ≤ energyEnvelope v.core.P T := by
      unfold energyEnvelope
      nlinarith [sq_nonneg v.core.P, mul_le_mul_of_nonneg_left he (sq_nonneg v.core.P)]
    have hb := historyAverage_le (clockEnergy_contDiff v.core).continuous hinit hy
      (fun t ht ↦ clockEnergy_le_envelope v.core ht.1 (ht.2.trans hyT))
    have hp := mul_le_mul hss hb (averagedClockEnergy_nonneg v.core hy) zero_le_one
    rw [one_mul] at hp
    exact hp
  have hB0 : 0 ≤ averagedEnergy v.core y η :=
    mul_nonneg (sq_nonneg _) (averagedClockEnergy_nonneg v.core hy)
  have hC := pressureBound_pos.le
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> nlinarith [(sq_le_one_iff_abs_le_one _).mpr hη, sq_nonneg η]
  have hA : 0 ≤ 4 * A v.h ∧ 4 * A v.h ≤ 3 := by
    unfold A
    constructor <;> linarith [v.h_pos]
  have hcoef := pressure_coefficient_bound v.h_pos.le hh1 hη
  have hp' := hp.1.trans (mul_le_mul_of_nonneg_left hEE hC)
  have hg' := hp.2.1.trans (mul_le_mul_of_nonneg_left hEE (mul_nonneg hC (abs_nonneg η)))
  unfold pressureAxialLag
  calc
    _ ≤ |-(2 * v.h * η + d η * shapeGradient η) * averagedEnergy v.core y η| +
        |4 * A v.h * η * entrancePressure v y η| + |d η * pressureGradient v y η| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |2 * v.h * η + d η * shapeGradient η| * averagedEnergy v.core y η +
        (4 * A v.h * |η|) * |entrancePressure v y η| + d η * |pressureGradient v y η| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hB0, abs_of_nonneg hd.1]
      rw [← abs_mul 4 (A v.h), abs_of_nonneg hA.1]
    _ ≤ (3 * |η|) * energyEnvelope v.core.P T +
        (3 * |η|) * (pressureBound * energyEnvelope v.core.P T) +
        pressureBound * |η| * energyEnvelope v.core.P T := by
      apply add_le_add
      · exact add_le_add (mul_le_mul hcoef hB hB0 (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_right hA.2 (abs_nonneg η)) hp'
            (abs_nonneg _) (by positivity))
      · simpa only [one_mul] using mul_le_mul hd.2 hg' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by ring

/-- The bound on `|w|` up to the entrance time, depending only on `P` and `m`. -/
noncomputable def entranceRatioBound (P m : ℝ) : ℝ :=
  (64 + (3 + 4 * pressureBound) * energyEnvelope P (entranceTime m)) /
    ((P * Real.exp (-entranceTime m) / 2) * (coneFloor * Real.exp (-entranceTime m)))

/-- A bound on the direction ratio on the first ramp, the drop and the shaped-wait entrance. It
depends only on the already fixed `P, m`. -/
private theorem directionRatio_entrance_bound (v : TailData) {y η : ℝ} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hhT : v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8) :
    |directionRatio v y η| ≤ entranceRatioBound v.core.P v.core.m := by
  have hN : |axialLag v y η| ≤
      64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart := by
    have hg := geometricAxialLag_bound v.core v.h_pos.le hh1 hy hη
    have hp := pressureAxialLag_le_envelope v hh1 hy hyT (hyT.trans (coreEndpoint_ge_hold v)) hη
    have hK : 0 ≤ (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart := by
      have := pressureBound_pos
      unfold energyEnvelope
      positivity
    unfold axialLag
    apply (abs_add_le _ _).trans
    have hp1 := mul_le_mul_of_nonneg_left hη hK
    nlinarith
  have hE := angular_lower_envelope v.core hy hyT hη
  have hQ := angularLag_lower v.core v.h_pos.le hh1 hy hyT hη hhT
  have hQ' : coneFloor * Real.exp (-v.core.holdStart) ≤ angularLag v.core v.h η y := by
    have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hyT)) coneFloor_pos.le
    nlinarith [mul_nonneg coneFloor_pos.le (sq_nonneg η)]
  have hden := mul_le_mul hE hQ' (mul_pos coneFloor_pos (Real.exp_pos _)).le
    (angular_pos v.core.P_pos v.core.dropLength v.core.lam (y, η)).le
  have hlo : 0 < (v.core.P * Real.exp (-v.core.holdStart) / 2) *
      (coneFloor * Real.exp (-v.core.holdStart)) := by
    have := v.core.P_pos
    have := coneFloor_pos
    positivity
  have hD : 0 < angular v.core.P v.core.dropLength v.core.lam (y, η) * angularLag v.core v.h η y :=
    hlo.trans_le hden
  have hnum : 0 ≤ 64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart := by
    grind
  unfold directionRatio
  rw [abs_div, abs_of_pos hD]
  calc
    _ ≤ (64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart) /
        (angular v.core.P v.core.dropLength v.core.lam (y, η) * angularLag v.core v.h η y) :=
      div_le_div_of_nonneg_right hN hD.le
    _ ≤ (64 + (3 + 4 * pressureBound) * energyEnvelope v.core.P v.core.holdStart) /
        ((v.core.P * Real.exp (-v.core.holdStart) / 2) *
            (coneFloor * Real.exp (-v.core.holdStart))) :=
      div_le_div_of_nonneg_left hnum hlo hden
    _ = _ := by rw [holdStart_eq_entranceTime]; rfl

/-! ## Identification with the canonical, incoming-history fields -/

/-- A solution of `f' = b - r f` with `f(0) = q₀` is the linear lag. -/
theorem linearLag_eq_of_solution {r b f : ℝ → ℝ} (hr : Continuous r)
    (hb : Continuous b) {q₀ y : ℝ} (hf₀ : f 0 = q₀)
    (hf : ∀ t ∈ uIcc (0 : ℝ) y, HasDerivAt f (b t - r t * f t) t) :
    f y = linearLag r b q₀ y := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) y,
      HasDerivAt (fun t ↦ Real.exp (primitive r t) * f t)
        (Real.exp (primitive r t) * b t) t := by
    intro t ht
    convert! ((hasDerivAt_primitive hr t).exp.mul (hf t ht)) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_exp.comp (PDE.Analysis.continuous_primitive hr)).mul
      hb).intervalIntegrable 0 y)
  simp only [primitive, intervalIntegral.integral_same, Real.exp_zero,
    one_mul, hf₀] at hi
  change (∫ t in (0 : ℝ)..y, Real.exp (primitive r t) * b t) =
    Real.exp (primitive r y) * f y - q₀ at hi
  unfold linearLag
  change f y = Real.exp (-primitive r y) *
    (q₀ + ∫ t in (0 : ℝ)..y, Real.exp (primitive r t) * b t)
  rw [hi, add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Before the pulse `Ū` is the averaged axial coefficient times `η`. -/
private theorem canonical_Ubar_before (v : TailData) (Amp : ℝ → ℝ) {y : ℝ}
    (hy : y ≤ v.core.pulseStart) (η : ℝ) :
    OutgoingHistories.Ubar v Amp (y, η) = averagedDrop v.core y * η :=
  averagedDrop_is_mass_history v.core Amp η hy

/-- Before the pulse `W` is the scheduled transport field. -/
private theorem canonical_W_before (v : TailData) {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp)
    {y : ℝ} (hy : y ≤ v.core.pulseStart) (η : ℝ) :
    OutgoingHistories.W v Amp (y, η) = transportW v.core v.h y η := by
  have hU : (fun η ↦ OutgoingHistories.Ubar v Amp (y, η)) =
      fun η ↦ averagedDrop v.core y * η := funext (canonical_Ubar_before v Amp hy)
  have hd : OutgoingHistories.dEta (OutgoingHistories.Ubar v Amp) (y, η) =
      averagedDrop v.core y := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.Ubar_smooth v ha), hU]
    simp
  rw [OutgoingHistories.W_formula v, canonical_Ubar_before v Amp hy, hd]
  simp only [transportW, L, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor]
  ring

/-- Before the core endpoint `∂_y H / H` is the slope `l`. -/
private theorem canonical_H_radial_ratio {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {y : ℝ} (hy : y < v.core.endpoint) (η : ℝ) :
    OutgoingHistories.dY (OutgoingHistories.H w) (y, η) /
      OutgoingHistories.H w (y, η) = slope v.core.dropLength v.core.lam y := by
  have he : (fun t ↦ OutgoingHistories.H w (t, η)) =ᶠ[𝓝 y]
      (fun t ↦ Real.exp (t / 2) *
          (radialAmplitude v.core.P v.core.dropLength v.core.lam t * shape η)) := by
    filter_upwards [Iio_mem_nhds hy] with t ht
    simp only [OutgoingHistories.H, OutgoingHistories.E_before w η ht.le, angular]
  have hd := (((hasDerivAt_id y).div_const 2).exp).mul
    ((radialAmplitude_hasDerivAt v.core.P v.core.dropLength v.core.lam y).mul_const (shape η))
  have hd' := hd.congr_of_eventuallyEq he
  have hx := (OutgoingHistories.dY_hasDerivAt (OutgoingHistories.H_smooth w) (y, η)).unique hd'
  have hp : OutgoingHistories.dY (OutgoingHistories.H w) (y, η) =
      slope v.core.dropLength v.core.lam y * OutgoingHistories.H w (y, η) := by
    rw [hx, OutgoingHistories.H, OutgoingHistories.E_before w η hy.le]
    simp only [angular, id_eq]
    ring
  rw [hp, mul_div_cancel_right₀ _ (OutgoingHistories.H_pos w (y, η)).ne']

/-- Before the pulse `S_q` is the scheduled angular source. -/
private theorem canonical_Sq_before {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) {y : ℝ} (hy : y ≤ v.core.pulseStart) (η : ℝ) :
    OutgoingHistories.Sq w Amp (y, η) = angularSource v.core v.h η y := by
  have hyend : y < v.core.endpoint := hy.trans_lt v.core.pulseStart_lt_endpoint
  -- `∂_η E / E = -shapeGradient η`
  have hE : OutgoingHistories.dEta (OutgoingHistories.E w) (y, η) /
      OutgoingHistories.E w (y, η) = -shapeGradient η := by
    have he : (fun η ↦ OutgoingHistories.E w (y, η)) =
        fun η ↦ radialAmplitude v.core.P v.core.dropLength v.core.lam y * shape η :=
      funext (fun η ↦ OutgoingHistories.E_before w η hyend.le)
    have hd := (shape_hasDerivAt η).const_mul
      (radialAmplitude v.core.P v.core.dropLength v.core.lam y)
    have he' : OutgoingHistories.dEta (OutgoingHistories.E w) (y, η) =
        -shapeGradient η * OutgoingHistories.E w (y, η) := by
      rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.E_smooth w), he, hd.deriv,
        OutgoingHistories.E_before w η hyend.le]
      simp only [angular]
      ring
    rw [he', mul_div_cancel_right₀ _ (OutgoingHistories.E_pos w (y, η)).ne']
  rw [OutgoingHistories.Sq_formula, canonical_W_before v ha hy,
    canonical_H_radial_ratio w hyend, OutgoingHistories.U_before_pulse v Amp η hy, hE]
  simp only [angularSource, StressAlgebra.axialExponent, StressAlgebra.coordinateFactor, D, d]
  ring

/-- Up to the pulse start `Q_s` of the histories is the scheduled angular lag. No positivity or
cone assumption enters. -/
theorem canonical_Qs_before {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) {y : ℝ} (hy : y ≤ v.core.pulseStart) (η : ℝ) :
    OutgoingHistories.Qs w Amp (y, η) = angularLag v.core v.h η y := by
  unfold angularLag
  apply linearLag_eq_of_solution (f := fun t ↦ OutgoingHistories.Qs w Amp (t, η))
    (angularRate_contDiff v.core).continuous (angularSource_contDiff v.core v.h η).continuous
  · rw [OutgoingHistories.Qs_initial w ha]
    simp only [idealAngularLag, idealAngularSource, L, D, d, shapeGradient,
      StressAlgebra.axialExponent, StressAlgebra.coordinateFactor]
  · intro t ht
    have ht' : t ≤ v.core.pulseStart := ht.2.trans (max_le v.core.pulseStart_pos.le hy)
    have hd := OutgoingHistories.Qs_hasDerivAt w ha (t, η)
    rwa [canonical_Sq_before w ha ht',
      canonical_H_radial_ratio w (ht'.trans_lt v.core.pulseStart_lt_endpoint)] at hd

/-- A linear lag positive at `a` stays positive while its source is nonnegative. -/
private theorem linearLag_pos_after {r b : ℝ → ℝ} (hr : Continuous r) (hb : Continuous b)
    {q₀ a y : ℝ} (hay : a ≤ y) (ha : 0 < linearLag r b q₀ a)
    (hs : ∀ t ∈ Icc a y, 0 ≤ b t) : 0 < linearLag r b q₀ y := by
  let F := fun t ↦ Real.exp (primitive r t) * b t
  have hF : Continuous F :=
      (Real.continuous_exp.comp (PDE.Analysis.continuous_primitive hr)).mul hb
  have hinit : 0 < q₀ + primitive F a :=
    (mul_pos_iff_of_pos_left (Real.exp_pos (-primitive r a))).mp ha
  have hi : 0 ≤ ∫ t in a..y, F t := intervalIntegral.integral_nonneg hay
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hs t ht))
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable 0 a) (hF.intervalIntegrable a y)
  have hfin : 0 < q₀ + primitive F y := by
    unfold primitive at hinit ⊢
    linarith
  exact mul_pos (Real.exp_pos _) hfin

/-- `Q_s` is positive at the pulse start: it is positive at the hold start and its source is
positive on the hold. -/
theorem canonical_Qs_pos_at_pulseStart {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (hh1 : v.h ≤ 1 / 100)
    (hhT : v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8)
    {η : ℝ} (hη : |η| ≤ 1) :
    0 < OutgoingHistories.Qs w Amp (v.core.pulseStart, η) := by
  rw [canonical_Qs_before w ha le_rfl]
  apply linearLag_pos_after (angularRate_contDiff v.core).continuous
    (angularSource_contDiff v.core v.h η).continuous v.core.pulseStart_ge_hold
    (angularLag_pos v.core v.h_pos.le hh1 v.core.holdStart_pos.le le_rfl hη hhT)
  intro t ht
  have ht' : v.core.dropLength + 2 ≤ t := ht.1
  have hk : dropCoefficient v.core.m t = 0 :=
    dropCoefficient_late v.core.m_pos (by dsimp [Parameters.dropLength] at ht'; linarith)
  have hW := transportW_second_ramp v.core (y := t) v.h_pos.le hh1 (by linarith) hη
  have hD : 0 ≤ D v.h := by unfold D; linarith [v.h_pos]
  have hJ : 0 ≤ η * shapeGradient η := (sq_nonneg η).trans (eta_shapeGradient_bounds hη).1
  rw [angularSource, slope_hold (lam := v.core.lam) v.core.dropLength_pos.le ht', hk]
  simp only [mul_zero, add_zero, neg_neg]
  nlinarith [mul_le_mul_of_nonneg_left hW v.core.lam_pos.le, mul_nonneg hD hJ, v.h_small]

/-- Before the pulse `S/X` is the normalized energy history. -/
private theorem canonical_S_before {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (Amp : ℝ → ℝ) {y : ℝ}
    (hy : y ≤ v.core.pulseStart) (η : ℝ) :
    OutgoingHistories.S w Amp (y, η) / Real.exp y = normalizedEnergyHistory v.core y η := by
  have hk : IntervalIntegrable (fun t ↦ Real.exp t * dropCoefficient v.core.m t ^ 2) volume 0 y :=
    (Real.continuous_exp.fun_mul
        ((dropCoefficient_contDiff v.core.m_pos).continuous.pow 2)).intervalIntegrable 0 y
  have he : IntervalIntegrable (fun t ↦ Real.exp t * clockEnergy v.core t) volume 0 y :=
    (Real.continuous_exp.fun_mul (clockEnergy_contDiff v.core).continuous).intervalIntegrable 0 y
  have hi : (∫ t in (0 : ℝ)..y, OutgoingHistories.energyWeight w Amp (t, η)) =
      η ^ 2 * (∫ t in (0 : ℝ)..y, Real.exp t * dropCoefficient v.core.m t ^ 2) -
        (shape η ^ 2 / 2) * ∫ t in (0 : ℝ)..y, Real.exp t * clockEnergy v.core t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hk.const_mul _) (he.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ v.core.pulseStart :=
      ht.2.trans (max_le v.core.pulseStart_pos.le hy)
    have htend : t ≤ v.core.endpoint := ht'.trans v.core.pulseStart_lt_endpoint.le
    simp only [OutgoingHistories.energyWeight, OutgoingHistories.energyDensity,
      OutgoingHistories.X, OutgoingHistories.U_before_pulse v Amp η ht',
      OutgoingHistories.E_before w η htend, angular, clockEnergy]
    ring
  change (OutgoingHistories.initialS v η +
    (∫ t in (0 : ℝ)..y, OutgoingHistories.energyWeight w Amp (t, η))) / Real.exp y = _
  rw [hi]
  unfold normalizedEnergyHistory averagedDropSquare averagedEnergy averagedClockEnergy
  rw [historyAverage_formula, historyAverage_formula]
  unfold OutgoingHistories.initialS
  rw [Real.exp_neg]
  ring

/-- Before the pulse `N_s` of the histories is the scheduled axial lag. -/
theorem canonical_Ns_before {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) {y : ℝ} (hy : y ≤ v.core.pulseStart) (η : ℝ) :
    OutgoingHistories.Ns w Amp (y, η) = axialLag v y η := by
  have hyend : y ≤ v.core.endpoint := hy.trans v.core.pulseStart_lt_endpoint.le
  -- `M = X Ū η`
  have hMe (η : ℝ) : OutgoingHistories.M v Amp (y, η) = Real.exp y * (averagedDrop v.core y *
      η) := by
    have he := canonical_Ubar_before v Amp hy η
    change OutgoingHistories.M v Amp (y, η) / Real.exp y = _ at he
    exact (div_eq_iff (Real.exp_pos y).ne').mp he |>.trans (by ring)
  -- `Π` is the entrance pressure
  have hPi (η : ℝ) : OutgoingHistories.Pi w (y, η) = entrancePressure v y η := by
    have hi : (∫ t in (0 : ℝ)..y, OutgoingHistories.pressureWeight w (t, η)) =
        (shape η ^ 2 / 2) * ∫ t in (0 : ℝ)..y, clockEnergy v.core t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ≤ v.core.endpoint :=
        ht.2.trans (max_le (SchedulePressure.endpoint_pos v).le hyend)
      simp only [OutgoingHistories.pressureWeight, OutgoingHistories.E_before w η ht',
        angular, clockEnergy]
      ring
    change OutgoingHistories.initialPi v η +
      (∫ t in (0 : ℝ)..y, OutgoingHistories.pressureWeight w (t, η)) = _
    rw [hi]
    unfold OutgoingHistories.initialPi entrancePressure pressureClock primitive
    ring
  have hM : (fun η ↦ OutgoingHistories.M v Amp (y, η)) =
      fun η ↦ Real.exp y * (averagedDrop v.core y * η) := funext hMe
  have hMd : OutgoingHistories.dEta (OutgoingHistories.M v Amp) (y, η) =
      Real.exp y * averagedDrop v.core y := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.M_smooth v ha), hM]
    simp
  have hS : (fun η ↦ OutgoingHistories.S w Amp (y, η)) =
      fun η ↦ Real.exp y * normalizedEnergyHistory v.core y η := by
    funext η
    have hs := (div_eq_iff (Real.exp_pos y).ne').mp (canonical_S_before w Amp hy η)
    exact hs.trans (by ring)
  have hSd : OutgoingHistories.dEta (OutgoingHistories.S w Amp) (y, η) =
      Real.exp y * deriv (normalizedEnergyHistory v.core y) η := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.S_smooth w ha), hS,
      ((normalizedEnergyHistory_hasDerivAt_eta v.core y η).const_mul (Real.exp y)).deriv,
      (normalizedEnergyHistory_hasDerivAt_eta v.core y η).deriv]
  have hP : (fun η ↦ OutgoingHistories.Pi w (y, η)) = entrancePressure v y :=
    funext hPi
  have hPd : OutgoingHistories.dEta (OutgoingHistories.Pi w) (y, η) =
      deriv (entrancePressure v y) η := by
    rw [OutgoingHistories.dEta_eq_deriv (OutgoingHistories.Pi_smooth w), hP]
  rw [OutgoingHistories.Ns_integrated, canonical_W_before v ha hy,
    OutgoingHistories.U_before_pulse v Amp η hy, hMe η,
    hMd, congrFun hS η, hSd, hPi η, hPd,
    axialLag_integrated_history]
  simp only [OutgoingHistories.X, StressAlgebra.axialExponent,
    StressAlgebra.coordinateFactor, StressAlgebra.velocityExponent, d, A]
  field_simp [(Real.exp_pos y).ne']; ring

/-! ## The first and last preliminary ramps -/

/-- `k' = 0` for `y > e^m`. -/
theorem dropCoefficient_deriv_late {m y : ℝ} (hm : 0 < m) (hy : Real.exp m < y) :
    deriv (dropCoefficient m) y = 0 := by
  have hf : dropCoefficient m =ᶠ[𝓝 y] (fun _ ↦ 0) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact dropCoefficient_late hm ht.le
  exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hf).deriv

/-- The shear vanishes on the first ramp, where `k = 4`. -/
private theorem shear_early (c : Parameters) {y : ℝ} (hy : y ≤ 1) (η : ℝ) : shear c y η = 0 := by
  have he : Set.EqOn (deriv (dropCoefficient c.m)) (fun _ ↦ 0) (Iio 1) := by
    intro t ht
    have hf : dropCoefficient c.m =ᶠ[𝓝 t] (fun _ ↦ 4) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact dropCoefficient_early c.m hx.le
    exact ((hasDerivAt_const t (4 : ℝ)).congr_of_eventuallyEq hf).deriv
  have hk : deriv (dropCoefficient c.m) y = 0 :=
    he.closure ((dropCoefficient_contDiff c.m_pos).continuous_deriv (by simp)) continuous_const
      (by rw [closure_Iio]; exact hy)
  simp only [shear, hk, mul_zero, zero_mul, zero_div]

/-- `4/5 ≤ a ≤ 11/5`. -/
theorem radialA_bounds (c : Parameters) (y : ℝ) : (4 / 5 : ℝ) ≤ radialA c y ∧ radialA c y ≤
    11 / 5 := by
  have hb := angularRate_bounds c y
  unfold angularRate at hb
  unfold radialA
  constructor <;> linarith

/-! ## Uniform pressure-source estimates -/

/-- The constant `10 pressureBound + 10` for the pressure source. -/
noncomputable def pressureSourceBound : ℝ := 10 * pressureBound + 10

/-- The pressure-source constant is positive. -/
theorem pressureSourceBound_pos : 0 < pressureSourceBound := by
  unfold pressureSourceBound
  linarith [pressureBound_pos]

/-- `|pressureAxialSource| ≤ pressureSourceBound · |η| E²`. -/
theorem pressureAxialSource_bound (v : TailData) {y η : ℝ} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyend : y ≤ v.core.endpoint) (hη : |η| ≤ 1) :
    |pressureAxialSource v y η| ≤ pressureSourceBound * |η| *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  have hp := entrancePressure_bounds v hy hyend hη
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> nlinarith [sq_nonneg η, (sq_le_one_iff_abs_le_one _).mpr hη]
  have hA : 0 ≤ 4 * A v.h ∧ 4 * A v.h ≤ 3 := by
    unfold A
    constructor <;> linarith [v.h_pos]
  have hfirst : |-d η * pressureGradient v y η| ≤
      pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hd.1]
    simpa only [one_mul] using mul_le_mul hd.2 hp.2.1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hsecond : |4 * A v.h * η * entrancePressure v y η| ≤
      3 * pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hA.1]
    have hb := mul_le_mul (mul_le_mul_of_nonneg_right hA.2 (abs_nonneg η)) hp.1
      (abs_nonneg _) (by positivity : 0 ≤ 3 * |η|)
    nlinarith
  have hthird : |η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2| =
      |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by norm_num
  unfold pressureAxialSource
  have hs : |-d η * pressureGradient v y η + 4 * A v.h * η * entrancePressure v y η +
      η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2| ≤
      |-d η * pressureGradient v y η| + |4 * A v.h * η * entrancePressure v y η| +
        |η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [hthird] at hs
  unfold pressureSourceBound
  have hn :=
      mul_nonneg (abs_nonneg η) (sq_nonneg (angular v.core.P v.core.dropLength v.core.lam (y, η)))
  nlinarith [mul_nonneg pressureBound_pos.le hn]

/-! ## A single ordered choice of the preliminary parameters -/

/-- Largest admissible drop speed. -/
noncomputable def dropThreshold : ℝ := min (1 / 8) (coneFloor / (16 * axialBound))
/-- Smallest admissible prefix amplitude, chosen after `m`. -/
noncomputable def amplitudeThreshold (m : ℝ) : ℝ := Real.exp (Real.exp m + 11) + 1
/-- Largest admissible `λ`, chosen after `P, m`. -/
noncomputable def lambdaThreshold (P m : ℝ) : ℝ :=
  min (1 / 20) (1 / (4 * (entranceRatioBound P m ^ 2 + 1)))
/-- Largest admissible `h`, chosen after `m, λ`. -/
noncomputable def heightThreshold (m lam : ℝ) : ℝ :=
  min (1 / 100) (min (lam / 4) (Real.exp (-(entranceTime m + 3 / 5)) / 8))

/-- The drop threshold is positive. -/
theorem dropThreshold_pos : 0 < dropThreshold :=
  lt_min (by norm_num) (div_pos coneFloor_pos (mul_pos (by norm_num) axialBound_pos))
/-- The amplitude threshold is positive. -/
theorem amplitudeThreshold_pos (m : ℝ) : 0 < amplitudeThreshold m := by cas
/-- The `λ` threshold is positive. -/
theorem lambdaThreshold_pos (P m : ℝ) : 0 < lambdaThreshold P m := by cas
/-- The height threshold is positive for `λ > 0`. -/
theorem heightThreshold_pos (m : ℝ) {lam : ℝ} (hlam : 0 < lam) : 0 < heightThreshold m lam := by cas

/-- Cone margins on the whole preliminary window `[0, holdStart]`. -/
private theorem preliminary_cone_margins (v : TailData) {y η : ℝ}
    (hh1 : v.h ≤ 1 / 100) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hP : Real.exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8)
    (he : dropSpeed v.core.m ≤ dropThreshold)
    (hlam : v.core.lam * entranceRatioBound v.core.P v.core.m ^ 2 ≤ 1 / 4) :
    (4 / 5 : ℝ) ≤ radialA v.core y - shear v.core y η * directionRatio v y η ∧
      2 * shear v.core y η * directionRatio v y η + shear v.core y η ^ 2 / radialA v.core y +
        (radialA v.core y - 2) * directionRatio v y η ^ 2 ≤ 5 / 8 := by
  by_cases hfirst : y ≤ 1
  · -- the first ramp: `b_s = 0` and `a ≤ 2`
    have ha : radialA v.core y ≤ 2 := by
      have hs := slope_nonneg_before_dropEnd v.core
        (hfirst.trans (by linarith [v.core.dropLength_pos]))
      unfold radialA
      linarith
    rw [shear_early v.core hfirst]
    simp only [zero_mul, mul_zero, sub_zero, zero_pow two_ne_zero, zero_div, zero_add, add_zero]
    exact ⟨(radialA_bounds v.core y).1,
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sq_nonneg _)).trans (by norm_num)⟩
  by_cases hdrop : y ≤ v.core.dropLength + 1
  · have hm := drop_cone_margins v hh1 (le_of_not_ge hfirst) hdrop hη hP hhT he
    exact ⟨(by norm_num : (4 / 5 : ℝ) ≤ 7 / 4).trans hm.1, hm.2⟩
  -- the second ramp: `b_s = 0`, `2 ≤ a ≤ 2 + 2λ`, and `λ w² ≤ 1/4`
  have hy : v.core.dropLength + 1 ≤ y := le_of_not_ge hdrop
  have hy1 : 1 ≤ y := by linarith [v.core.dropLength_pos]
  have hs := slope_nonpos_after_first_ramp v.core hy1
  have ha : radialA v.core y ≤ 2 + 2 * v.core.lam := by
    have hs' : slope v.core.dropLength v.core.lam y =
        -v.core.lam * sigma (y - (v.core.dropLength + 1)) := by
      simp [OutgoingSchedule.slope, sigma_one hy1]
    unfold radialA
    rw [hs']
    nlinarith [sigma_le_one (y - (v.core.dropLength + 1)), v.core.lam_pos]
  have hw2 : directionRatio v y η ^ 2 ≤ entranceRatioBound v.core.P v.core.m ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (directionRatio_entrance_bound v hh1 (by linarith) hyT hη hhT) 2
  have hk : deriv (dropCoefficient v.core.m) y = 0 :=
    dropCoefficient_deriv_late v.core.m_pos (by dsimp [Parameters.dropLength] at hy; linarith)
  simp only [shear, hk, mul_zero, zero_mul, zero_div, sub_zero, zero_pow two_ne_zero, zero_add,
    add_zero]
  have hmul := mul_le_mul (show radialA v.core y - 2 ≤ 2 * v.core.lam by linarith)
    hw2 (sq_nonneg _) (by linarith [v.core.lam_pos])
  exact ⟨by unfold radialA; linarith, by nlinarith⟩

/-- The ordered choice `m`, then `P`, then `λ`, then `h` gives the hypotheses on `P`, `λ` and `h`
of `preliminary_cone_margins`. -/
theorem chosen_parameters_bounds (v : TailData)
    (hP : amplitudeThreshold v.core.m ≤ v.core.P)
    (hlam : v.core.lam ≤ lambdaThreshold v.core.P v.core.m)
    (hh : v.h ≤ heightThreshold v.core.m v.core.lam) :
    Real.exp (v.core.dropLength + 1) ≤ v.core.P ^ 2 ∧
      v.core.lam * entranceRatioBound v.core.P v.core.m ^ 2 ≤ 1 / 4 ∧
      v.h ≤ 1 / 100 ∧ v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8 := by
  have hp : Real.exp (Real.exp v.core.m + 11) + 1 ≤ v.core.P := hP
  have hp' : Real.exp (v.core.dropLength + 1) ≤ v.core.P ^ 2 := by
    have he := Real.exp_pos (Real.exp v.core.m + 11)
    have harg : v.core.dropLength + 1 = Real.exp v.core.m + 11 := by
      simp only [Parameters.dropLength]
      ring
    rw [harg]
    nlinarith
  have hl : v.core.lam ≤ 1 / (4 * (entranceRatioBound v.core.P v.core.m ^ 2 + 1)) :=
    hlam.trans (min_le_right _ _)
  have hl' :=
      (le_div_iff₀ (show 0 < 4 * (entranceRatioBound v.core.P v.core.m ^ 2 + 1) by positivity)).mp
        hl
  refine ⟨hp', (by nlinarith [v.core.lam_pos]), hh.trans (min_le_left _ _), ?_⟩
  rw [holdStart_eq_entranceTime]
  exact hh.trans ((min_le_right _ _).trans (min_le_right _ _))

/-! ## The stress-cone fields -/

/-- The radial coefficient `a = 2 - 2 ∂_y H / H` of (4.11). -/
@[expose] noncomputable def coneA {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (p : ℝ × ℝ) : ℝ :=
  2 - 2 * (OutgoingHistories.dY (OutgoingHistories.H w) p / OutgoingHistories.H w p)

/-- The shear `b_s = 2 ∂_y U / E` of (4.11). -/
@[expose] noncomputable def coneB {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (Amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * OutgoingHistories.dY (OutgoingHistories.U v Amp) p / OutgoingHistories.E w p

/-- The direction ratio `w = N_s / (E Q_s)`. -/
@[expose] noncomputable def coneRatio {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (Amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  OutgoingHistories.Ns w Amp p / (OutgoingHistories.E w p * OutgoingHistories.Qs w Amp p)

/-- The preliminary window `[0, holdStart] × [-1, 1]`. -/
@[expose] noncomputable def preliminaryWindow (v : TailData) : Set (ℝ × ℝ) :=
  Icc 0 v.core.holdStart ×ˢ Icc (-1) 1

/-- Before the core endpoint `a` is the scheduled radial coefficient. -/
theorem coneA_before {v : TailData} {K : ℝ} (w : UniformAngularReset.ResetWitness v K)
    {y : ℝ} (hy : y < v.core.endpoint) (η : ℝ) : coneA w (y, η) = radialA v.core y := by
  unfold coneA radialA
  rw [canonical_H_radial_ratio w hy]

/-- Before the pulse `b_s` is the scheduled shear. -/
private theorem coneB_before {v : TailData} {K : ℝ} (w : UniformAngularReset.ResetWitness v K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) {y : ℝ} (hy : y < v.core.pulseStart) (η : ℝ) :
    coneB w Amp (y, η) = shear v.core y η := by
  rw [coneB, OutgoingHistories.dY_eq_deriv (OutgoingHistories.U_smooth v ha),
    OutgoingHistories.E_before w η (hy.le.trans v.core.pulseStart_lt_endpoint.le)]
  exact (shear_eq_axial_ratio v.core Amp hy η).symm

/-- On the preliminary window `Q_s > 0`. -/
theorem canonical_Qs_pos {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) {y η : ℝ} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hyT : y ≤ v.core.holdStart) (hη : |η| ≤ 1)
    (hhT : v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8) :
    0 < OutgoingHistories.Qs w Amp (y, η) := by
  rw [canonical_Qs_before w ha (hyT.trans v.core.pulseStart_ge_hold)]
  exact angularLag_pos v.core v.h_pos.le hh1 hy hyT hη hhT

/-- `a` is continuous. -/
theorem coneA_continuous {v : TailData} {K : ℝ} (w : UniformAngularReset.ResetWitness v K) :
    Continuous (coneA w) :=
  continuous_const.sub (continuous_const.mul
    ((OutgoingHistories.dY_smooth (OutgoingHistories.H_smooth w)).continuous.div
      (OutgoingHistories.H_smooth w).continuous (fun p ↦ (OutgoingHistories.H_pos w p).ne')))

/-- `b_s` is continuous. -/
theorem coneB_continuous {v : TailData} {K : ℝ} (w : UniformAngularReset.ResetWitness v K)
    {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) : Continuous (coneB w Amp) :=
  (continuous_const.mul (OutgoingHistories.dY_smooth (OutgoingHistories.U_smooth v
      ha)).continuous).div
    (OutgoingHistories.E_smooth w).continuous (fun p ↦ (OutgoingHistories.E_pos w p).ne')

/-- The cone margins `a - b_s w ≥ 4/5` and `2 b_s w + b_s²/a + (a - 2) w² ≤ 5/8` on the preliminary
window. -/
theorem preliminary_window_margins {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (hh1 : v.h ≤ 1 / 100)
    (hP : Real.exp (v.core.dropLength + 1) ≤ v.core.P ^ 2)
    (hhT : v.h ≤ Real.exp (-(v.core.holdStart + 3 / 5)) / 8)
    (he : dropSpeed v.core.m ≤ dropThreshold)
    (hlam : v.core.lam * entranceRatioBound v.core.P v.core.m ^ 2 ≤ 1 / 4)
    {p : ℝ × ℝ} (hp : p ∈ preliminaryWindow v) :
    (4 / 5 : ℝ) ≤ coneA w p - coneB w Amp p * coneRatio w Amp p ∧
      2 * coneB w Amp p * coneRatio w Amp p + coneB w Amp p ^ 2 / coneA w p +
        (coneA w p - 2) * coneRatio w Amp p ^ 2 ≤ 5 / 8 := by
  rcases p with ⟨y, η⟩
  rcases hp with ⟨hy, hη⟩
  have hyp : y < v.core.pulseStart := by
    dsimp [Parameters.pulseStart]
    linarith [hy.2, v.core.wait_gt]
  have hye : y < v.core.endpoint := hyp.trans v.core.pulseStart_lt_endpoint
  have hr : coneRatio w Amp (y, η) = directionRatio v y η := by
    rw [coneRatio, canonical_Ns_before w ha hyp.le, canonical_Qs_before w ha hyp.le,
      OutgoingHistories.E_before w η hye.le]
    rfl
  rw [coneA_before w hye, coneB_before w ha hyp, hr]
  exact preliminary_cone_margins v hh1 hy.2 (abs_le.mpr hη) hP hhT he hlam

/-- On the ideal past `Q_s` is the ideal angular lag. -/
theorem canonical_Qs_ideal {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) {y : ℝ} (hy : y ≤ 0) (η : ℝ) :
    OutgoingHistories.Qs w Amp (y, η) = idealAngularLag v.h η := by
  rw [canonical_Qs_before w ha (hy.trans v.core.pulseStart_pos.le),
      angularLag_ideal v.core v.h η hy]

/-- On the ideal past `Q_s ≥ 1`. -/
theorem canonical_Qs_ideal_lower {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) (hh1 : v.h ≤ 1 / 100) {y η : ℝ} (hy : y ≤ 0) (hη : |η| ≤ 1) :
    1 ≤ OutgoingHistories.Qs w Amp (y, η) := by
  rw [canonical_Qs_ideal w ha hy]
  exact idealAngularLag_lower v.h_pos.le hh1 hη

/-- On the ideal past `a = 4/5`, `b_s = 0`, and the cone test holds. -/
theorem ideal_cone_margins {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) {Amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ Amp) {y : ℝ} (hy : y ≤ 0) (η : ℝ) :
    coneA w (y, η) = 4 / 5 ∧ coneB w Amp (y, η) = 0 ∧
      0 < coneA w (y, η) - coneB w Amp (y, η) * coneRatio w Amp (y, η) ∧
      2 * coneB w Amp (y, η) * coneRatio w Amp (y, η) +
        coneB w Amp (y, η) ^ 2 / coneA w (y, η) +
          (coneA w (y, η) - 2) * coneRatio w Amp (y, η) ^ 2 ≤ 0 := by
  have hpulse : y < v.core.pulseStart := hy.trans_lt v.core.pulseStart_pos
  have hend : y < v.core.endpoint := hpulse.trans v.core.pulseStart_lt_endpoint
  have hA : coneA w (y, η) = 4 / 5 := by
    rw [coneA_before w hend]
    norm_num [radialA, slope_ideal v.core.dropLength_pos.le hy]
  have hB : coneB w Amp (y, η) = 0 := by
    rw [coneB_before w ha hpulse, shear_early v.core (by linarith)]
  rw [hA, hB]
  norm_num
  nlinarith [sq_nonneg (coneRatio w Amp (y, η))]

/-- `a = 1 - 2 ∂_y E / E`, the logarithmic derivative of the angular field `E`. -/
theorem coneA_eq_E_derivative {v : TailData} {K : ℝ}
    (w : UniformAngularReset.ResetWitness v K) (p : ℝ × ℝ) :
    coneA w p =
        1 - 2 * OutgoingHistories.dY (OutgoingHistories.E w) p / OutgoingHistories.E w p := by
  rcases p with ⟨y, η⟩
  have hd := (((hasDerivAt_id y).div_const 2).exp).mul
    (OutgoingHistories.dY_hasDerivAt (OutgoingHistories.E_smooth w) (y, η))
  have hh := (OutgoingHistories.dY_hasDerivAt (OutgoingHistories.H_smooth w) (y, η)).unique hd
  unfold coneA
  rw [hh]
  simp only [OutgoingHistories.H, id_eq]
  field_simp [(Real.exp_pos (y / 2)).ne', (OutgoingHistories.E_pos w (y, η)).ne']; ring

end NavierStokes.OutgoingEntranceCone
