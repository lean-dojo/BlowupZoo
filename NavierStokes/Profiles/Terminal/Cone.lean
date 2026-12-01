/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Heat.HeatedOutgoing
import NavierStokes.Profiles.Terminal.EdgeFactor

/-!
# The admissible stress cone on the switched terminal interval

Once the heat switch is complete, the terminal profile on the remaining logarithmic interval
`0 < δ ≤ 5/2` from the edge is written in the edge-factor coordinates of `TerminalEdgeFactor`.
The heat slope `-zH'/H` is at most `h/4` for small `z`, including `z = 0`, so the speed stays in
`(2 + h, 2 + 2h]` (A.56). Under the smallness `SmallTail` of `h`, which depends only on the core
schedule, the angular backward stress is positive and dominates the axial one. This gives the
admissible stress cone of Proposition A.10 on the closed band `η ∈ [-1, 1]`, using the smooth
extension of the heat factor, for every compensation witness and every `X_R` above an explicit
threshold.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition A.10: the admissible stress cone on the terminal interval, with (A.56).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.TerminalCone

/-- The clock `y_tail + 1/2` at which the heat switch is complete. -/
noncomputable def terminalStart (d : OutgoingTail.TailData) : ℝ := OutgoingTail.tailStart d + 1 / 2

/-- The heat normalization `C` released at the switch radius `X_s` of `F` with outer scale `X_R`,
so that the terminal carrier matches the outgoing profile. -/
noncomputable def _root_.NavierStokes.TerminalHistoryBridge.normalization
    (F : OutgoingProfile.Profile) (XR : ℝ) : ℝ :=
  TerminalPressure.releasedNormalization F.data (OutgoingDilation.switchRadius F XR)

open TerminalHistoryBridge (normalization)

/-- The logarithmic shift `log X_switch - 1/5` between the tail clock and the edge-factor clock. -/
noncomputable def shift (F : OutgoingProfile.Profile) (XR : ℝ) : ℝ :=
  Real.log (OutgoingDilation.switchRadius F XR) - 1 / 5

/-- The distance `δ = y_end - y` to the terminal edge of the tail. -/
noncomputable def edgeDistance (F : OutgoingProfile.Profile) (y : ℝ) : ℝ :=
  OutgoingTail.tailEnd F.data - y

/-- The edge-factor coordinates `(η, δ)` of the tail clock `y`. -/
noncomputable def profilePoint (F : OutgoingProfile.Profile) (y eta : ℝ) : ℝ × ℝ :=
  (eta, edgeDistance F y)

/-- The release time, determined by the core schedule before the terminal exponent `h` is chosen. -/
noncomputable def releaseTime (c : OutgoingSchedule.Parameters) : ℝ :=
  c.endpoint + OutgoingTail.flattenLength + 30 * Real.log (1 / c.lam)

/-- Half the radial amplitude at the release time. -/
noncomputable def releaseAmplitude (c : OutgoingSchedule.Parameters) : ℝ :=
  OutgoingSchedule.radialAmplitude c.P c.dropLength c.lam (releaseTime c) / 2

/-- The ratio `e³` of the outer to inner squared radius of the terminal annulus, from the width `3`
of the terminal interval. -/
noncomputable def annulusRatio : ℝ := Real.exp 3

/-- The constant `16 e³(e³ - 1)` times the release amplitude that bounds the axial stress against
the angular stress. -/
noncomputable def releaseBudget (c : OutgoingSchedule.Parameters) : ℝ :=
  16 * annulusRatio * (annulusRatio - 1) * releaseAmplitude c

/-- The smallness of `h` used on the terminal interval: `h ≤ 1/4` and `h ≤ 1/(1 + releaseBudget)`,
a condition on the core schedule and `h`. -/
def SmallTail (d : OutgoingTail.TailData) : Prop :=
  d.h ≤ 1 / 4 ∧ d.h ≤ 1 / (1 + releaseBudget d.core)

/-- The normalization is positive. -/
theorem normalization_pos (F : OutgoingProfile.Profile) {XR : ℝ} (hXR : 0 < XR) :
    0 < normalization F XR := TerminalPressure.releasedNormalization_pos F.data
      (OutgoingDilation.switchRadius_pos F XR hXR)

/-- On the switched part of the tail, `0 < δ ≤ 5/2`. -/
private theorem edgeDistance_bounds (F : OutgoingProfile.Profile) {y : ℝ}
    (hy : terminalStart F.data ≤ y) (hy' : y < OutgoingTail.tailEnd F.data) :
    0 < edgeDistance F y ∧ edgeDistance F y ≤ 5 / 2 := by
  dsimp [terminalStart, edgeDistance, OutgoingTail.tailEnd] at *
  constructor <;> linarith

/-- In edge-factor coordinates the similarity variable is `X_R e^y`. -/
theorem profileS_clock (F : OutgoingProfile.Profile) {XR : ℝ} (hXR : 0 < XR) (y : ℝ) :
    TerminalEdgeFactor.profileS (shift F XR) (edgeDistance F y) = XR * Real.exp y := by
  rw [show shift F XR = Real.log XR + OutgoingTail.tailStart F.data by
    rw [shift, OutgoingDilation.switchRadius_eq, Real.log_mul hXR.ne' (Real.exp_ne_zero _),
      Real.log_exp]
    ring]
  unfold TerminalEdgeFactor.profileS edgeDistance OutgoingTail.tailEnd
  rw [show Real.log XR + OutgoingTail.tailStart F.data + 3 -
      (OutgoingTail.tailStart F.data + 3 - y) = Real.log XR + y by ring,
    Real.exp_add, Real.exp_log hXR]

/-- For `δ ≤ 5/2` the similarity variable is at least the switch radius `K`. -/
private theorem profileS_ge_switch {K δ : ℝ} (hK : 0 < K) (hδ : δ ≤ 5 / 2) :
    K ≤ TerminalEdgeFactor.profileS (Real.log K - 1 / 5) δ := by
  rw [TerminalEdgeFactor.profileS,
    show Real.log K - 1 / 5 + 3 - δ = Real.log K + (14 / 5 - δ) by ring,
    Real.exp_add, Real.exp_log hK]
  exact le_mul_of_one_le_right hK.le (Real.one_le_exp (by linarith))

/-- The profile radius decreases with the edge distance. -/
private theorem profileRadius_le_outer (y0 : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    TerminalEdgeFactor.profileRadius y0 δ ≤ TerminalEdgeFactor.profileRadius y0 0 := by
  unfold TerminalEdgeFactor.profileRadius
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

/-- An inequality between continuous functions on `(-1, 1)` extends to `[-1, 1]`. -/
private theorem le_on_closed_band {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ eta ∈ Ioo (-1 : ℝ) 1, f eta ≤ g eta) {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) :
    f eta ≤ g eta := by
  apply le_on_closure h hf.continuousOn hg.continuousOn
  simpa only [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] using heta

/-- `η² < 1` on the open band. -/
theorem eta_sq_lt_one {eta : ℝ} (heta : eta ∈ Ioo (-1 : ℝ) 1) : eta ^ 2 < 1 := by
  nlinarith [mul_pos (show 0 < eta + 1 by linarith [heta.1])
    (show 0 < 1 - eta by linarith [heta.2])]

/-! ## Uniform small-argument heat slope, including zero diffusion -/

/-- The heat slope `-z H'(z)/H(z)` of the smooth extension of the heat factor. -/
private noncomputable def heatSlope (d : OutgoingTail.TailData) (z : ℝ) : ℝ :=
  -z * deriv (HeatProfileExtension.extension (1 + d.h)) z /
    HeatProfileExtension.extension (1 + d.h) z

/-- For `K ≥ 32` and `δ ≤ 5/2` the speed lies in `(2 + h, 2 + 2h]`, compare (A.56). The speed is
`2 + 2h - 2(heat slope) - 2 f'/f`, the heat argument `Z = 2d/X` lies in `[0, 1/16]`, and there
`0 ≤ -zH'/H ≤ h/4`, including `z = 0`, where the diffusion vanishes. -/
private theorem profileSpeed_bounds {C : ℝ} (hC : 0 < C) (d : OutgoingTail.TailData)
    (hh : d.h ≤ 1 / 4) {K δ eta : ℝ} (hK : 32 ≤ K) (hδ : δ ≤ 5 / 2) (heta : eta ^ 2 ≤ 1) :
    2 + d.h < TerminalEdgeFactor.profileSpeed C d (Real.log K - 1 / 5) (eta, δ) ∧
      TerminalEdgeFactor.profileSpeed C d (Real.log K - 1 / 5) (eta, δ) ≤ 2 + 2 * d.h := by
  have hz1 : TerminalEdgeFactor.profileZ (Real.log K - 1 / 5) (eta, δ) ≤ 1 / 16 := by
    have hS := profileS_ge_switch (by linarith : (0 : ℝ) < K) hδ
    unfold TerminalEdgeFactor.profileZ
    apply (div_le_iff₀ (TerminalEdgeFactor.profileS_pos _ _)).mpr
    dsimp only
    nlinarith [sq_nonneg eta]
  have hslope (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1 / 16) :
      0 ≤ heatSlope d z ∧ heatSlope d z ≤ d.h / 4 := by
    have hH := HeatProfileExtension.extension_pos (a := 1 + d.h) (by linarith [d.h_pos]) hz
    have hder := RadialHeatProfile.profile_first_derivative_bound (a := 1 + d.h)
      (by linarith [d.h_pos]) hz
    have hneg := RadialHeatProfile.profile_derivWithin_neg (a := 1 + d.h) (by linarith [d.h_pos]) hz
    have hd : deriv (HeatProfileExtension.extension (1 + d.h)) z =
        derivWithin (RadialHeatProfile.profile (1 + d.h)) (Ici 0) z := by
      rw [← iteratedDeriv_one, HeatProfileExtension.iteratedDeriv_extension_eq_profileJet
        (by linarith [d.h_pos]) 1 hz, ← RadialHeatProfile.iteratedDerivWithin_profile
          (by linarith [d.h_pos]) 1 hz, iteratedDerivWithin_one]
    rw [← hd] at hder hneg
    have hdev := RadialHeatProfile.profile_h_sub_one_bound d.h_pos hz
    rw [← HeatProfileExtension.extension_eq_profile (1 + d.h) hz] at hdev
    have hdh : (1 + d.h) * d.h ≤ 2 * d.h := by nlinarith [d.h_pos]
    have hn : -deriv (HeatProfileExtension.extension (1 + d.h)) z ≤ 2 * d.h := by grind
    have hprod : 2 * d.h * z ≤ d.h / 8 := by nlinarith [d.h_pos]
    have hhprod : d.h * (1 + d.h) * z ≤ d.h / 8 :=
      (mul_le_mul_of_nonneg_right (by nlinarith : d.h * (1 + d.h) ≤ 2 * d.h) hz).trans hprod
    have hHhalf : 1 / 2 ≤ HeatProfileExtension.extension (1 + d.h) z := by grind
    unfold heatSlope
    constructor
    · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hz) hneg.le) hH.le
    · apply (div_le_iff₀ hH).mpr
      have hnprod := mul_le_mul_of_nonneg_left hn hz
      nlinarith [mul_le_mul_of_nonneg_left hHhalf
          (div_nonneg d.h_pos.le (by norm_num : (0 : ℝ) ≤ 4))]
  have hspeed (y0 : ℝ) : TerminalEdgeFactor.profileSpeed C d y0 (eta, δ) =
      2 + 2 * d.h - 2 * heatSlope d (TerminalEdgeFactor.profileZ y0 (eta, δ)) -
        2 * OutgoingTail.tailShapeDeriv d (3 - δ) / OutgoingTail.tailShape d (3 - δ) := by
    have hs := TerminalEdgeFactor.profileS_pos y0 δ
    have hH := HeatProfileExtension.extension_pos (a := 1 + d.h) (by linarith [d.h_pos])
      (TerminalEdgeFactor.profileZ_nonneg y0 (y := (eta, δ)) heta)
    unfold TerminalEdgeFactor.profileSpeed TerminalEdgeFactor.profileCarrierRadial
      TerminalEdgeFactor.profileCarrier heatSlope
    dsimp only
    rw [Real.rpow_sub hs, Real.rpow_one]
    have := OutgoingTail.tailShape_pos d (3 - δ)
    unfold RadialHeatProfile.spatialExponent
    cas using [TerminalEdgeFactor.profileRadius_square y0 δ]
  have hheat := hslope _ (TerminalEdgeFactor.profileZ_nonneg _ heta) hz1
  have hf := OutgoingTail.tail_taper_log_derivative d (3 - δ)
  rw [hspeed, mul_div_assoc]
  constructor <;> linarith

/-! ## Physical-section identities and extension to the closed band -/

/-- In edge-factor coordinates the similarity variable of the physical point is `profileS`. -/
private theorem normalized_X (d : OutgoingTail.TailData) (y0 δ : ℝ) {eta : ℝ} (heta : eta ^ 2 < 1) :
    SimilarityProfile.X d.h (TerminalStress.radiusPoint (eta ^ 2)
      (TerminalEdgeFactor.profileRadius y0 δ) eta) = TerminalEdgeFactor.profileS y0 δ := by
  rw [show TerminalStress.radiusPoint (eta ^ 2) (TerminalEdgeFactor.profileRadius y0 δ) eta =
      PhysicalHeatCoordinates.normalizedSection (TerminalEdgeFactor.profileRadius y0 δ ^ 2 / 2)
          eta by rfl,
    PhysicalHeatCoordinates.X_normalizedSection d.h_pos d.h_lt_half heta,
    TerminalEdgeFactor.profileRadius_square]
  ring

/-- `log X = y₀ + 3 - δ`. -/
private theorem normalized_logX (d : OutgoingTail.TailData) (y0 δ : ℝ) {eta : ℝ}
    (heta : eta ^ 2 < 1) :
    Real.log (SimilarityProfile.X d.h (TerminalStress.radiusPoint (eta ^ 2)
      (TerminalEdgeFactor.profileRadius y0 δ) eta)) = y0 + 3 - δ := by
  rw [normalized_X d y0 δ heta, TerminalEdgeFactor.profileS, Real.log_exp]

/-- The physical angular backward stress is the edge-factor angular stress. -/
theorem normalized_angularStress (C : ℝ) (d : OutgoingTail.TailData) (y0 δ : ℝ) {eta : ℝ}
    (heta : eta ^ 2 < 1) :
    TerminalStress.terminalStress C d.h (TerminalPressure.outgoingTaper d y0)
      (eta ^ 2) eta (TerminalEdgeFactor.profileRadius y0 δ) =
        TerminalEdgeFactor.profileAngularStress C d y0 (eta, δ) := by
  have he := TerminalEdgeFactor.angularStress_normalizedParam C d y0 δ heta
  change TerminalStress.terminalStress C d.h (TerminalPressure.outgoingTaper d y0)
    (TerminalEdgeFactor.timeOf (TerminalEdgeFactor.normalizedParam eta)) eta
    (TerminalEdgeFactor.radius d y0 (TerminalEdgeFactor.normalizedParam eta, δ)) = _ at he
  rwa [TerminalEdgeFactor.timeOf_normalizedParam heta,
    TerminalEdgeFactor.radius_normalizedParam d y0 δ heta] at he

/-- The physical axial backward stress is the edge-factor axial stress. -/
theorem normalized_axialStress (C : ℝ) (d : OutgoingTail.TailData) (y0 δ : ℝ) {eta : ℝ}
    (heta : eta ^ 2 < 1) :
    TerminalPressure.axialBackwardStress C d.h (TerminalPressure.outgoingTaper d y0)
      (eta ^ 2) eta (TerminalEdgeFactor.profileRadius y0 δ) =
        TerminalEdgeFactor.profileAxialStress C d y0 (eta, δ) := by
  have he := TerminalEdgeFactor.axialStress_normalizedParam C d y0 δ heta
  change TerminalPressure.axialBackwardStress C d.h (TerminalPressure.outgoingTaper d y0)
    (TerminalEdgeFactor.timeOf (TerminalEdgeFactor.normalizedParam eta)) eta
    (TerminalEdgeFactor.radius d y0 (TerminalEdgeFactor.normalizedParam eta, δ)) = _ at he
  rwa [TerminalEdgeFactor.timeOf_normalizedParam heta,
    TerminalEdgeFactor.radius_normalizedParam d y0 δ heta] at he

/-- The lower bound for the angular stress coming from the mass `1 - f(3 - δ)` removed by the taper.
-/
private noncomputable def profileMass (C : ℝ) (d : OutgoingTail.TailData) (y0 δ eta : ℝ) : ℝ :=
  (TerminalEdgeFactor.profileRadius y0 δ * TerminalEdgeFactor.profileCarrier C d y0 (eta, 0) /
    (2 * TerminalEdgeFactor.profileL d eta)) * (1 - OutgoingTail.tailShape d (3 - δ))

/-- For `δ > 0` the angular stress is positive on the closed band, as in (A.48). -/
private theorem profileAngularStress_pos {C : ℝ} (hC : 0 < C) (d : OutgoingTail.TailData) (y0 : ℝ)
    {δ eta : ℝ} (hδ : 0 < δ) (heta : eta ∈ Icc (-1 : ℝ) 1) :
    0 < TerminalEdgeFactor.profileAngularStress C d y0 (eta, δ) := by
  have hmass : profileMass C d y0 δ eta ≤
      TerminalEdgeFactor.profileAngularStress C d y0 (eta, δ) := by
    apply le_on_closed_band (((continuous_const.mul
      ((TerminalEdgeFactor.profileCarrier_contDiff C d y0).continuous.comp
        (continuous_id.prodMk continuous_const))).div
          (continuous_const.mul (TerminalEdgeFactor.profileL_contDiff d).continuous)
          fun eta ↦ mul_ne_zero (by norm_num) (TerminalEdgeFactor.profileL_pos d eta).ne').mul
        continuous_const)
      (((TerminalEdgeFactor.profileStress_contDiff C d y0).continuous.comp
        (continuous_id.prodMk continuous_const)).fst) _ heta
    intro e he
    have he2 := eta_sq_lt_one he
    have hR : y0 + 3 ≤ Real.log (SimilarityProfile.X d.h (TerminalStress.radiusPoint (e ^ 2)
        (TerminalEdgeFactor.profileRadius y0 0) e)) :=
      (sub_zero _).ge.trans_eq (normalized_logX d y0 0 he2).symm
    have hm := TerminalPressure.terminalStress_ge_mass hC d.h_pos d.h_lt_half he2
      (TerminalEdgeFactor.profileRadius_pos y0 δ) (profileRadius_le_outer y0 hδ.le)
      (TerminalPressure.outgoingTaper_contDiff d y0)
          (TerminalPressure.outgoingTaper_deriv_nonneg d y0)
      (TerminalPressure.outgoingTaper_plateau d y0) hR
    have hcar :
        TerminalStress.heatAmplitude C (1 + d.h) (e ^ 2) (TerminalEdgeFactor.profileRadius y0 0) =
        TerminalEdgeFactor.profileCarrier C d y0 (e, 0) := by
      simpa only [TerminalEdgeFactor.carrier_eq, TerminalEdgeFactor.timeOf_normalizedParam he2,
        TerminalEdgeFactor.radius_normalizedParam d y0 0 he2] using
        TerminalEdgeFactor.carrier_normalizedParam C d y0 0 he2
    have hden : TerminalStress.timeDenominator d.h (e ^ 2) e = TerminalEdgeFactor.profileL d e := by
      have hL := TerminalEdgeFactor.denominator_normalizedParam d he2
      change TerminalStress.timeDenominator d.h
        (TerminalEdgeFactor.timeOf (TerminalEdgeFactor.normalizedParam e)) e = _ at hL
      rwa [TerminalEdgeFactor.timeOf_normalizedParam he2] at hL
    rwa [hcar, hden, normalized_angularStress C d y0 δ he2, TerminalPressure.outgoingTaper,
      normalized_logX d y0 δ he2, show y0 + 3 - δ - y0 = 3 - δ by ring] at hm
  apply lt_of_lt_of_le _ hmass
  have ht : OutgoingTail.tailShape d (3 - δ) < 1 := by
    simpa only [TerminalPressure.outgoingTaper, sub_zero] using
      TerminalPressure.outgoingTaper_lt_one d (y0 := 0) (y := 3 - δ) (by linarith)
  unfold profileMass
  exact mul_pos (div_pos (mul_pos (TerminalEdgeFactor.profileRadius_pos y0 δ)
    (TerminalEdgeFactor.profileCarrier_pos hC d y0 (y := (eta, 0))
      (TerminalEdgeFactor.eta_sq_le_one heta)))
      (mul_pos (by norm_num) (TerminalEdgeFactor.profileL_pos d eta))) (sub_pos.mpr ht)

/-- The release amplitude is positive. -/
private theorem releaseAmplitude_pos (c : OutgoingSchedule.Parameters) :
    0 < releaseAmplitude c := by
  unfold releaseAmplitude OutgoingSchedule.radialAmplitude
  exact div_pos (mul_pos c.P_pos (Real.exp_pos _)) (by norm_num)

/-- `e³ > 1`. -/
private theorem annulusRatio_gt_one : 1 < annulusRatio := Real.one_lt_exp_iff.mpr (by norm_num)

/-- The release budget is nonnegative. -/
theorem releaseBudget_nonneg (c : OutgoingSchedule.Parameters) : 0 ≤ releaseBudget c := by
  unfold releaseBudget
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_lt_one.trans annulusRatio_gt_one).le)
    (sub_nonneg.mpr annulusRatio_gt_one.le)) (releaseAmplitude_pos c).le

/-- Under `SmallTail`, `|T_z| ≤ T_θ` on the switched interval and the closed band. -/
private theorem profileAxialStress_le_angular (d : OutgoingTail.TailData) (hsmall : SmallTail d)
    {K δ eta : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 5 / 2)
    (heta : eta ∈ Icc (-1 : ℝ) 1) :
    |TerminalEdgeFactor.profileAxialStress (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ)| ≤
    TerminalEdgeFactor.profileAngularStress (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ) := by
  let C := TerminalPressure.releasedNormalization d K
  let y0 := Real.log K - 1 / 5
  apply le_on_closed_band
    (((TerminalEdgeFactor.profileStress_contDiff C d y0).continuous.comp
      (continuous_id.prodMk continuous_const)).snd.abs)
    (((TerminalEdgeFactor.profileStress_contDiff C d y0).continuous.comp
      (continuous_id.prodMk continuous_const)).fst) _ heta
  intro e he
  have he2 := eta_sq_lt_one he
  have hX : K ≤ SimilarityProfile.X d.h (TerminalStress.radiusPoint (e ^ 2)
      (TerminalEdgeFactor.profileRadius y0 δ) e) :=
    (normalized_X d y0 δ he2).symm ▸ profileS_ge_switch hK hδ'
  have hR : y0 + 3 ≤ Real.log (SimilarityProfile.X d.h (TerminalStress.radiusPoint (e ^ 2)
      (TerminalEdgeFactor.profileRadius y0 0) e)) :=
    (sub_zero _).ge.trans_eq (normalized_logX d y0 0 he2).symm
  have hins : Real.log (SimilarityProfile.X d.h (TerminalStress.radiusPoint (e ^ 2)
      (TerminalEdgeFactor.profileRadius y0 δ) e)) < y0 + 3 := by
    rw [normalized_logX d y0 δ he2]
    linarith
  have hb := TerminalPressure.released_terminal_tilt d hK hsmall.1 he2
    (TerminalEdgeFactor.profileRadius_pos y0 δ) (profileRadius_le_outer y0 hδ.le)
    annulusRatio_gt_one.le (by
      rw [TerminalEdgeFactor.profileRadius_square, TerminalEdgeFactor.profileRadius_square]
      unfold TerminalEdgeFactor.profileS annulusRatio
      have he : Real.exp (y0 + 3 - 0) ≤ Real.exp 3 * Real.exp (y0 + 3 - δ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      nlinarith) hX hR hins
  rw [normalized_angularStress C d y0 δ he2, normalized_axialStress C d y0 δ he2] at hb
  have hb' : |TerminalEdgeFactor.profileAxialStress C d y0 (e, δ)| /
      TerminalEdgeFactor.profileAngularStress C d y0 (e, δ) ≤ releaseBudget d.core * d.h ^ 4 := by
    have hA : releaseAmplitude d.core = OutgoingTail.finalAngular d (d.releaseStart, 0) := by
      rw [OutgoingTail.finalAngular_uniform_wait d 0
        (OutgoingTail.releaseStart_gt_flattenEnd d).le le_rfl]
      rfl
    simpa only [releaseBudget, hA] using hb.2
  have hsm : releaseBudget d.core * d.h ^ 4 ≤ 1 := by
    have hB := releaseBudget_nonneg d.core
    have hhpow : d.h ^ 4 ≤ d.h := pow_le_of_le_one d.h_pos.le (by linarith [hsmall.1]) (by norm_num)
    have hs := (le_div_iff₀ (show 0 < 1 + releaseBudget d.core by linarith)).mp hsmall.2
    nlinarith [mul_le_mul_of_nonneg_left hhpow hB, d.h_pos]
  exact (div_le_one hb.1).mp (hb'.trans hsm)

/-! ## Uniform cone margin up to the terminal edge -/

/-- Under `SmallTail` the tilt `T_z/T_θ` has absolute value at most one. -/
private theorem profileTilt_abs_le_one (d : OutgoingTail.TailData) (hsmall : SmallTail d)
    {K δ eta : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 5 / 2)
    (heta : eta ∈ Icc (-1 : ℝ) 1) :
    |TerminalEdgeFactor.profileTilt (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ)| ≤ 1 := by
  rcases hδ.eq_or_lt with hzero | hpos
  · rw [← hzero, TerminalEdgeFactor.profileTilt_zero]
    norm_num
  · have hT := profileAngularStress_pos (TerminalPressure.releasedNormalization_pos d hK)
      d (Real.log K - 1 / 5) hpos heta
    rw [← TerminalEdgeFactor.profileTilt_eq_ratio _ d _ eta hpos, abs_div, abs_of_pos hT]
    exact (div_le_one hT).mpr (profileAxialStress_le_angular d hsmall hK hpos hδ' heta)

/-- A numerical direction margin on the entire remaining interval, including
both closed parameter endpoints and the stress-free terminal edge. -/
theorem profile_cone_margin (d : OutgoingTail.TailData) (hsmall : SmallTail d)
    {K δ eta : ℝ} (hK : 32 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 5 / 2)
    (heta : eta ∈ Icc (-1 : ℝ) 1) :
    2 + d.h < TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ) ∧
    TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ) ≤ 2 + 2 * d.h ∧
    3 / 2 ≤ TerminalEdgeFactor.profileConeGap (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ) := by
  have hKp : 0 < K := by linarith
  have hs := profileSpeed_bounds (TerminalPressure.releasedNormalization_pos d hKp) d
    hsmall.1 hK hδ' (TerminalEdgeFactor.eta_sq_le_one heta)
  have ht := profileTilt_abs_le_one d hsmall hKp hδ hδ' heta
  refine ⟨hs.1, hs.2, ?_⟩
  have ht2 : TerminalEdgeFactor.profileTilt (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ) ^ 2 ≤ 1 := by cega
  have hv : 0 ≤ TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
      (Real.log K - 1 / 5) (eta, δ) - 2 := by linarith [d.h_pos]
  have hm := mul_le_mul_of_nonneg_left ht2 hv
  unfold TerminalEdgeFactor.profileConeGap
  nlinarith [hsmall.1]

/-- The admissible cone in root form for the heat and taper backward stress, with
`P-a=Tθ/F` and `J=Tz/F`, on the full switched interval. -/
private theorem profile_admissible_cone (d : OutgoingTail.TailData) (hsmall : SmallTail d)
    {K δ eta : ℝ} (hK : 32 ≤ K) (hδ : 0 < δ) (hδ' : δ ≤ 5 / 2)
    (heta : eta ∈ Icc (-1 : ℝ) 1) :
    let C := TerminalPressure.releasedNormalization d K
    let y0 := Real.log K - 1 / 5
    2 < TerminalEdgeFactor.profileP C d y0 (eta, δ) ∧
    TerminalEdgeFactor.profileSpeed C d y0 (eta, δ) <
      ConeAlgebra.coneBound (TerminalEdgeFactor.profileP C d y0 (eta, δ))
        (TerminalEdgeFactor.profileJ C d y0 (eta, δ)) := by
  dsimp only
  have hKp : 0 < K := by linarith
  obtain ⟨hT, hv, hm⟩ : 0 < TerminalEdgeFactor.profileAngularStress
        (TerminalPressure.releasedNormalization d K) d (Real.log K - 1 / 5) (eta, δ) ∧
      2 < TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
        (Real.log K - 1 / 5) (eta, δ) ∧
      (TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
        (Real.log K - 1 / 5) (eta, δ) - 2) *
        TerminalEdgeFactor.profileAxialStress (TerminalPressure.releasedNormalization d K) d
          (Real.log K - 1 / 5) (eta, δ) ^ 2 <
        2 * TerminalEdgeFactor.profileAngularStress (TerminalPressure.releasedNormalization d K) d
          (Real.log K - 1 / 5) (eta, δ) ^ 2 := by
    have hT := profileAngularStress_pos (TerminalPressure.releasedNormalization_pos d hKp)
      d (Real.log K - 1 / 5) hδ heta
    obtain ⟨hs, _, hg⟩ := profile_cone_margin d hsmall hK hδ.le hδ' heta
    refine ⟨hT, by linarith [d.h_pos], ?_⟩
    have hnorm : (TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
        (Real.log K - 1 / 5) (eta, δ) - 2) *
        (TerminalEdgeFactor.profileAxialStress (TerminalPressure.releasedNormalization d K) d
            (Real.log K - 1 / 5) (eta, δ) /
          TerminalEdgeFactor.profileAngularStress (TerminalPressure.releasedNormalization d K) d
            (Real.log K - 1 / 5) (eta, δ)) ^ 2 < 2 := by
      rw [TerminalEdgeFactor.profileTilt_eq_ratio _ d _ eta hδ]
      unfold TerminalEdgeFactor.profileConeGap at hg
      linarith
    apply (div_lt_iff₀ (sq_pos_of_pos hT)).mp
    simpa only [div_pow, mul_div_assoc] using hnorm
  have hF := TerminalEdgeFactor.profileSwirlCoefficient_pos
    (TerminalPressure.releasedNormalization_pos d hKp) d (Real.log K - 1 / 5)
    (y := (eta, δ)) heta
  apply (ConeAlgebra.true_cone_iff hv).mpr
  constructor
  · exact lt_add_of_pos_right _ (div_pos hT hF)
  · have hd := div_lt_div_of_pos_right hm (sq_pos_of_pos hF)
    simp only [TerminalEdgeFactor.profileP, TerminalEdgeFactor.profileJ,
      add_sub_cancel_left, div_pow]
    simpa only [mul_div_assoc] using hd

/-! ## The identical compensated outgoing field and the ordered radius choice -/

/-- The tail clock of the physical radius `X_R e^y` is `y - y_tail`. -/
theorem tailTime_clock (F : OutgoingProfile.Profile) {XR : ℝ} (hXR : 0 < XR) (y : ℝ) :
    Real.log ((XR * Real.exp y) / OutgoingDilation.switchRadius F XR) + 1 / 5 =
      y - OutgoingTail.tailStart F.data := by
  have hc := OutgoingDilation.clock_center XR (OutgoingDilation.radius XR y)
    (HeatTailEdit.switchStart F.data) hXR (OutgoingDilation.radius_pos XR y hXR)
  rw [OutgoingDilation.clock_radius XR y hXR] at hc
  change OutgoingTail.tailStart F.data + 1 / 5 +
    Real.log ((XR * Real.exp y) / OutgoingDilation.switchRadius F XR) = y at hc
  linarith

/-- After the heat switch the compensated outgoing field `E` is the edge-factor angular velocity,
whatever the compensation coefficients. -/
theorem E_eq_profileAngularVelocity (F : OutgoingProfile.Profile) {XR : ℝ}
    (c : ℝ → TerminalCompensation.Coeff) (hXR : 0 < XR) {y eta : ℝ}
    (hy : terminalStart F.data ≤ y) (heta : eta ∈ Icc (-1 : ℝ) 1) :
    HeatedOutgoing.E F XR c (XR * Real.exp y, eta) =
      TerminalEdgeFactor.profileAngularVelocity (normalization F XR) F.data (shift F XR)
        (profilePoint F y eta) := by
  have hX := mul_pos hXR (Real.exp_pos y)
  have hfull : 1 / 2 ≤
      Real.log ((XR * Real.exp y) / OutgoingDilation.switchRadius F XR) + 1 / 5 := by
    rw [tailTime_clock F hXR y]
    dsimp only [terminalStart] at hy
    linarith
  rw [HeatedOutgoing.E_full_switch F XR c eta (XR * Real.exp y) hXR hX hfull,
    tailTime_clock F hXR y]
  simp only [TerminalEdgeFactor.profileAngularVelocity, TerminalEdgeFactor.profileCarrier,
    TerminalEdgeFactor.profileZ, profilePoint, profileS_clock F hXR y]
  have hz : 0 ≤ 2 * (1 - eta ^ 2) / (XR * Real.exp y) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (TerminalEdgeFactor.eta_sq_le_one heta)))
        hX.le
  rw [HeatProfileExtension.extension_eq_profile (1 + F.data.h) hz,
    show 3 - edgeDistance F y = y - OutgoingTail.tailStart F.data by
      unfold edgeDistance OutgoingTail.tailEnd
      ring]
  simp only [normalization, TerminalPressure.releasedNormalization,
      OutgoingDilation.carrierAmplitude, TerminalPressure.amplitudeExponent, HeatTailEdit.exponent,
      RadialHeatProfile.spatialProfile, ParametricHeatTail.diffusion]
  ring

/-- The lower bound for `X_R` that makes the switch radius at least `32`, namely `32` divided by the
exponential of the switch start time. -/
noncomputable def radiusThreshold (F : OutgoingProfile.Profile) : ℝ :=
  32 / Real.exp (HeatTailEdit.switchStart F.data)

/-- Above the threshold the switch radius is at least `32`. -/
private theorem switchRadius_ge_32 (F : OutgoingProfile.Profile) {XR : ℝ}
    (hXR : radiusThreshold F ≤ XR) : 32 ≤ OutgoingDilation.switchRadius F XR :=
  (div_le_iff₀ (Real.exp_pos (HeatTailEdit.switchStart F.data))).mp hXR

/-- The admissible stress cone holds on the whole switched interval `[y_tail + 1/2, y_end)` and the
closed band, once `X_R` exceeds the threshold. -/
theorem full_interval_admissible_cone (F : OutgoingProfile.Profile) {XR y eta : ℝ}
    (hsmall : SmallTail F.data) (hXR : radiusThreshold F ≤ XR)
    (hy : terminalStart F.data ≤ y) (hy' : y < OutgoingTail.tailEnd F.data)
    (heta : eta ∈ Icc (-1 : ℝ) 1) :
    2 <
        TerminalEdgeFactor.profileP (normalization F XR) F.data (shift F XR)
        (profilePoint F y eta) ∧
    TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
        (profilePoint F y eta) <
      ConeAlgebra.coneBound
        (TerminalEdgeFactor.profileP (normalization F XR) F.data (shift F XR)
            (profilePoint F y eta))
        (TerminalEdgeFactor.profileJ (normalization F XR) F.data (shift F XR)
            (profilePoint F y eta)) := by
  have hδ := edgeDistance_bounds F hy hy'
  exact profile_admissible_cone F.data hsmall (switchRadius_ge_32 F hXR) hδ.1 hδ.2 heta

/-- The speed bounds `2 + h < v ≤ 2 + 2h` and the cone gap `≥ 3/2` hold up to and including the
terminal edge. -/
theorem full_interval_direction_margin (F : OutgoingProfile.Profile) {XR y eta : ℝ}
    (hsmall : SmallTail F.data) (hXR : radiusThreshold F ≤ XR)
    (hy : terminalStart F.data ≤ y) (hy' : y ≤ OutgoingTail.tailEnd F.data)
    (heta : eta ∈ Icc (-1 : ℝ) 1) :
    2 + F.data.h < TerminalEdgeFactor.profileSpeed (normalization F XR) F.data
      (shift F XR) (profilePoint F y eta) ∧
    TerminalEdgeFactor.profileSpeed (normalization F XR) F.data
      (shift F XR) (profilePoint F y eta) ≤ 2 + 2 * F.data.h ∧
    3 / 2 ≤ TerminalEdgeFactor.profileConeGap (normalization F XR) F.data
      (shift F XR) (profilePoint F y eta) := by
  have hδ : 0 ≤ edgeDistance F y := sub_nonneg.mpr hy'
  have hδ' : edgeDistance F y ≤ 5 / 2 := by
    dsimp only [terminalStart] at hy
    dsimp only [edgeDistance, OutgoingTail.tailEnd]
    linarith
  exact profile_cone_margin F.data hsmall (switchRadius_ge_32 F hXR) hδ hδ' heta

end NavierStokes.TerminalCone
