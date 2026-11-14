/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Schedule.Basic

/-!
# Flattening, release, and terminal power tail

After the pulse of the outgoing core the profile is interpolated to a uniform one and then
carried to the exterior power law, as in Section A.3. The log slope `l` passes from `-λ` to
`-1`, stays at `-1` for `4 log(1/h)` log units (the hold of (A.17)), and then moves to `-h`.
The angular lag starts from `Q_s = (λ - h)/(1 - λ)` and is solved by an integrating factor;
a hold at slope `-h` of computed length brings it to the terminal debt, and on the terminal
interval the lag is the exact solution (A.16). The pressure-neutral angular moment edit is a
separate operation: its release datum initializes the lag ODE and is not claimed to be the
unedited angular history.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections A.2 and A.3: the profile interpolation, the transition to the exterior power law and the
  terminal tail, with the lag (A.16).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule
open PDE.Analysis (hasDerivAt_primitive primitive)

namespace NavierStokes.OutgoingTail

/-! ## A fixed bound on the step derivative -/

/-- The smooth step `σ` is nondecreasing. -/
theorem sigma_derivative_nonneg (x : ℝ) : 0 ≤ deriv sigma x := by
  have ha := FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 1) x
  have hb : HasDerivAt (fun y : ℝ ↦ FlatCutoff.edge 1 (1 - y))
      (-(2 * FlatCutoff.edge 1 (1 - x) / (1 - x) ^ 3)) x := by
    convert! (FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 1) (1 - x)).comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) using 1; ring
  have he (x : ℝ) : 0 ≤ 2 * FlatCutoff.edge 1 x / x ^ 3 := by
    by_cases hx : 0 < x
    · exact div_nonneg (mul_nonneg (by norm_num) (FlatCutoff.edge_nonneg 1 x)) (pow_nonneg hx.le 3)
    · simp [FlatCutoff.edge_of_nonpos 1 (le_of_not_gt hx)]
  have hq := ha.div (ha.fun_add hb) (sigma_denom_pos x).ne'
  change HasDerivAt sigma _ x at hq
  rw [hq.deriv]
  apply div_nonneg
  · nlinarith [mul_nonneg (he x) (FlatCutoff.edge_nonneg 1 (1 - x)),
      mul_nonneg (FlatCutoff.edge_nonneg 1 x) (he (1 - x))]
  · positivity

/-- The derivative of `σ` has an upper bound at least `1`. -/
theorem exists_sigma_derivative_bound :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ x : ℝ, deriv sigma x ≤ S := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (sigma_contDiff.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (le_abs_self _).trans ((by simpa using hC x hx : |deriv sigma x| ≤ C).trans
      (le_max_left _ _))
  · have hx' : x < 0 ∨ 1 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hx' with hx' | hx'
    · rw [sigma_deriv_zero_left hx']
      exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
    · rw [sigma_deriv_zero_right hx']
      exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)

/-- A fixed upper bound for `σ'`, at least `1`. -/
def stepBound : ℝ := Classical.choose exists_sigma_derivative_bound

/-- The step bound is at least `1`. -/
theorem stepBound_ge_one : 1 ≤ stepBound :=
  (Classical.choose_spec exists_sigma_derivative_bound).1

/-- `σ' ≤ stepBound` everywhere. -/
theorem sigma_derivative_le (x : ℝ) : deriv sigma x ≤ stepBound :=
  (Classical.choose_spec exists_sigma_derivative_bound).2 x

/-- The length `10 (stepBound + 1) log 2 + 1` of the profile interpolation. -/
def flattenLength : ℝ := 10 * (stepBound + 1) * Real.log 2 + 1

/-- The interpolation length is positive. -/
theorem flattenLength_pos : 0 < flattenLength := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold flattenLength
  nlinarith [stepBound_ge_one]

/-- The terminal taper coefficient `e^{-5} / (16 (stepBound + 1))`. -/
def tailCoefficient : ℝ := Real.exp (-5) / (16 * (stepBound + 1))

/-- The taper coefficient is positive. -/
theorem tailCoefficient_pos : 0 < tailCoefficient := by
  apply div_pos (Real.exp_pos _)
  nlinarith [stepBound_ge_one]

/-- The taper coefficient is at most `e^{-5}/16`. -/
private theorem tailCoefficient_le : tailCoefficient ≤ Real.exp (-5) / 16 := by
  unfold tailCoefficient
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
  nlinarith [stepBound_ge_one]

/-- Outgoing core parameters together with an exterior exponent `h` with `0 < 2h < λ`. -/
structure TailData where
  /-- The parameters of the outgoing core. -/
  core : OutgoingSchedule.Parameters
  /-- The exterior exponent `h`. -/
  h : ℝ
  /-- The exterior exponent is positive. -/
  h_pos : 0 < h
  /-- Twice the exterior exponent is smaller than the waiting slope of the outgoing core. -/
  h_small : 2 * h < core.lam

namespace TailData

/-- `h < 1/2`. -/
theorem h_lt_half (d : TailData) : d.h < 1 / 2 := by
  linarith [d.h_small, d.core.lam_lt]

/-- `1 - h > 0`. -/
theorem one_sub_h_pos (d : TailData) : 0 < 1 - d.h := by
  linarith [d.h_lt_half]

/-- End of the profile interpolation. -/
@[expose] def flattenEnd (d : TailData) : ℝ := d.core.endpoint + flattenLength
/-- The uniform wait `30 log(1/λ)` after the interpolation. -/
@[expose] def uniformWait (d : TailData) : ℝ := 30 * Real.log (1 / d.core.lam)
/-- Start of the exterior transition. -/
@[expose] def releaseStart (d : TailData) : ℝ := d.flattenEnd + d.uniformWait

/-- The uniform wait is positive. -/
theorem uniformWait_pos (d : TailData) : 0 < d.uniformWait := by
  unfold uniformWait
  apply mul_pos (by norm_num)
  apply Real.log_pos
  apply (lt_div_iff₀ d.core.lam_pos).mpr
  linarith [d.core.lam_lt]

/-- The length `4 log(1/h)` of the constant-slope interval with `l = -1`. -/
@[expose] def longHold (d : TailData) : ℝ := 4 * Real.log (1 / d.h)
/-- The start of the second slope transition. -/
@[expose] def secondRampStart (d : TailData) : ℝ := 1 + d.longHold
/-- The end of both slope transitions. -/
@[expose] def rampEnd (d : TailData) : ℝ := d.secondRampStart + 1

/-- The hold length is positive. -/
theorem longHold_pos (d : TailData) : 0 < d.longHold := by
  unfold longHold
  apply mul_pos (by norm_num)
  apply Real.log_pos
  apply (lt_div_iff₀ d.h_pos).mpr
  linarith [d.h_lt_half]

/-- The transitions end at a positive clock. -/
theorem rampEnd_pos (d : TailData) : 0 < d.rampEnd := by
  dsimp [rampEnd, secondRampStart]
  linarith [d.longHold_pos]

/-- The taper depth `ρ = c h` with `c` the taper coefficient. -/
@[expose] def rho (d : TailData) : ℝ := tailCoefficient * d.h

/-- `ρ > 0`. -/
theorem rho_pos (d : TailData) : 0 < d.rho := mul_pos tailCoefficient_pos d.h_pos

/-- `ρ < 1/2`. -/
theorem rho_lt_half (d : TailData) : d.rho < 1 / 2 := by
  have hr : d.rho < d.h := by
    unfold rho
    have he : Real.exp (-5 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have ht : tailCoefficient < 1 := by linarith [tailCoefficient_le]
    nlinarith [d.h_pos]
  exact hr.trans d.h_lt_half

end TailData

/-! ## The fixed terminal taper and its positive weighted debt -/

/-- The terminal taper `1 - ρ + ρ σ((t - 1)/2)`, rising from `1 - ρ` to `1` on `[1, 3]`. -/
@[expose] def tailShape (d : TailData) (t : ℝ) : ℝ :=
  1 - d.rho + d.rho * sigma ((t - 1) / 2)

/-- The derivative of the terminal taper. -/
@[expose] def tailShapeDeriv (d : TailData) (t : ℝ) : ℝ :=
  (d.rho / 2) * deriv sigma ((t - 1) / 2)

/-- The taper is smooth. -/
theorem tailShape_contDiff (d : TailData) : ContDiff ℝ ∞ (tailShape d) :=
  contDiff_const.add (contDiff_const.mul
    (sigma_contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)))

/-- The taper derivative is smooth. -/
theorem tailShapeDeriv_contDiff (d : TailData) : ContDiff ℝ ∞ (tailShapeDeriv d) :=
  contDiff_const.mul (((contDiff_infty_iff_deriv.mp sigma_contDiff).2).comp
    ((contDiff_id.sub contDiff_const).div_const 2))

/-- The taper has derivative `tailShapeDeriv`. -/
theorem tailShape_hasDerivAt (d : TailData) (t : ℝ) :
    HasDerivAt (tailShape d) (tailShapeDeriv d t) t := by
  have hs := (sigma_contDiff.differentiable (by simp) ((t - 1) / 2)).hasDerivAt
  have hm := (hs.comp t (((hasDerivAt_id t).sub_const 1).div_const 2)).const_mul d.rho
  convert! hm.const_add (1 - d.rho) using 1; simp [tailShapeDeriv]; ring

/-- The taper is `1 - ρ` for `t ≤ 1`. -/
theorem tailShape_early (d : TailData) {t : ℝ} (ht : t ≤ 1) :
    tailShape d t = 1 - d.rho := by
  simp [tailShape, sigma_zero (by linarith : (t - 1) / 2 ≤ 0)]

/-- The taper is `1` for `t ≥ 3`. -/
theorem tailShape_late (d : TailData) {t : ℝ} (ht : 3 ≤ t) : tailShape d t = 1 := by
  rw [tailShape, sigma_one (by linarith : 1 ≤ (t - 1) / 2)]
  ring

/-- The taper lies in `[1 - ρ, 1]`. -/
theorem tailShape_bounds (d : TailData) (t : ℝ) :
    1 - d.rho ≤ tailShape d t ∧ tailShape d t ≤ 1 := by
  have hlo := mul_nonneg d.rho_pos.le (sigma_nonneg ((t - 1) / 2))
  have hhi := mul_le_mul_of_nonneg_left (sigma_le_one ((t - 1) / 2)) d.rho_pos.le
  unfold tailShape
  constructor <;> linarith

/-- The taper is positive. -/
theorem tailShape_pos (d : TailData) (t : ℝ) : 0 < tailShape d t := by
  linarith [(tailShape_bounds d t).1, d.rho_lt_half]

/-- The taper is nondecreasing. -/
theorem tailShapeDeriv_nonneg (d : TailData) (t : ℝ) : 0 ≤ tailShapeDeriv d t :=
  mul_nonneg (by exact div_nonneg d.rho_pos.le (by norm_num)) (sigma_derivative_nonneg _)

/-- The log slope `-h + f'/f` on the terminal interval. -/
@[expose] def tailLogSlope (d : TailData) (t : ℝ) : ℝ := -d.h + tailShapeDeriv d t / tailShape d t

/-- The terminal debt `∫_0^3 e^{(1-h)t} f'(t) dt / (1 - ρ)`, the lag needed at the tail start. -/
@[expose] def tailDebt (d : TailData) : ℝ :=
  (∫ t in (0 : ℝ)..3, Real.exp ((1 - d.h) * t) * tailShapeDeriv d t) / (1 - d.rho)

/-- `ρ/(1 - ρ) ≤ debt ≤ e^3 ρ/(1 - ρ)`. -/
theorem tailDebt_bounds (d : TailData) :
    d.rho / (1 - d.rho) ≤ tailDebt d ∧
      tailDebt d ≤ Real.exp 3 * d.rho / (1 - d.rho) := by
  have hden : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
  -- the taper rises by `ρ` over `[0, 3]`
  have hint : (∫ t in (0 : ℝ)..3, tailShapeDeriv d t) = d.rho := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ tailShape_hasDerivAt d t)
      ((tailShapeDeriv_contDiff d).continuous.intervalIntegrable 0 3)
    rw [tailShape_late d (by norm_num), tailShape_early d (by norm_num)] at h
    linarith
  have hc : Continuous (fun t ↦ Real.exp ((1 - d.h) * t) * tailShapeDeriv d t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (tailShapeDeriv_contDiff d).continuous
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 3)
    (by norm_num) ((tailShapeDeriv_contDiff d).continuous.intervalIntegrable 0 3)
    (hc.intervalIntegrable 0 3) (fun t ht ↦ by
      have he : 1 ≤ Real.exp ((1 - d.h) * t) :=
        Real.one_le_exp_iff.mpr (mul_nonneg d.one_sub_h_pos.le ht.1)
      nlinarith [mul_le_mul_of_nonneg_right he (tailShapeDeriv_nonneg d t)])
  have hhi := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 3)
    (g := fun t ↦ Real.exp 3 * tailShapeDeriv d t)
    (by norm_num) (hc.intervalIntegrable 0 3)
    ((continuous_const.mul (tailShapeDeriv_contDiff d).continuous).intervalIntegrable 0 3)
    (fun t ht ↦ by
      have he : Real.exp ((1 - d.h) * t) ≤ Real.exp 3 := by
        apply Real.exp_le_exp.mpr
        nlinarith [d.h_pos, ht.1, ht.2]
      exact mul_le_mul_of_nonneg_right he (tailShapeDeriv_nonneg d t))
  rw [hint] at hlo
  rw [intervalIntegral.integral_const_mul, hint] at hhi
  exact ⟨(div_le_div_iff_of_pos_right hden).mpr hlo,
    (div_le_div_iff_of_pos_right hden).mpr hhi⟩

/-- The terminal debt is positive. -/
theorem tailDebt_pos (d : TailData) : 0 < tailDebt d :=
  (div_pos d.rho_pos (by linarith [d.rho_lt_half])).trans_le (tailDebt_bounds d).1

/-- The taper log derivative lies in `[0, h/4)`. -/
theorem tail_taper_log_derivative (d : TailData) (t : ℝ) :
    0 ≤ tailShapeDeriv d t / tailShape d t ∧
      tailShapeDeriv d t / tailShape d t < d.h / 4 := by
  have hS : 0 ≤ stepBound := le_trans (by norm_num) stepBound_ge_one
  have hcoef : tailCoefficient * stepBound ≤ 1 / 16 := by
    unfold tailCoefficient
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 16 * (stepBound + 1) by nlinarith)).mpr
    have he : Real.exp (-5 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right he hS]
  have hder : tailShapeDeriv d t ≤ d.rho / 2 * stepBound :=
    mul_le_mul_of_nonneg_left (sigma_derivative_le _)
        (by exact div_nonneg d.rho_pos.le (by norm_num))
  have hrS : d.rho * stepBound ≤ d.h / 16 := by
    have h := mul_le_mul_of_nonneg_right hcoef d.h_pos.le
    unfold TailData.rho
    nlinarith
  have hhalf : 1 / 2 ≤ tailShape d t := by
    linarith [(tailShape_bounds d t).1, d.rho_lt_half]
  have hratio : tailShapeDeriv d t / tailShape d t ≤ d.rho * stepBound := by
    apply (div_le_iff₀ (tailShape_pos d t)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhalf (mul_nonneg d.rho_pos.le hS)]
  exact ⟨div_nonneg (tailShapeDeriv_nonneg d t) (tailShape_pos d t).le,
    hratio.trans_lt (by linarith [d.h_pos])⟩

/-! ## Release coefficient and the integrating-factor solution -/

/-- The exterior log slope `l`: `-λ`, then `-1` on the hold, then `-h`. -/
def releaseSlope (d : TailData) (t : ℝ) : ℝ :=
  -d.core.lam - (1 - d.core.lam) * sigma t +
    (1 - d.h) * sigma (t - d.secondRampStart)

/-- The exterior slope is smooth. -/
theorem releaseSlope_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseSlope d) :=
  (contDiff_const.sub (contDiff_const.mul sigma_contDiff)).add
    (contDiff_const.mul (sigma_contDiff.comp (contDiff_id.sub contDiff_const)))

/-- `l = -1` on the hold. -/
theorem releaseSlope_plateau (d : TailData) {t : ℝ} (ht : 1 ≤ t)
    (ht' : t ≤ d.secondRampStart) : releaseSlope d t = -1 := by
  rw [releaseSlope, sigma_one ht, sigma_zero (by linarith : t - d.secondRampStart ≤ 0)]
  ring

/-- `l = -h` after both transitions. -/
theorem releaseSlope_late (d : TailData) {t : ℝ} (ht : d.rampEnd ≤ t) :
    releaseSlope d t = -d.h := by
  have h1 : 1 ≤ t := by
    dsimp [TailData.rampEnd, TailData.secondRampStart] at ht
    linarith [d.longHold_pos]
  have h2 : 1 ≤ t - d.secondRampStart := by dsimp [TailData.rampEnd] at ht; linarith
  rw [releaseSlope, sigma_one h1, sigma_one h2]
  ring

/-- `-1 ≤ l ≤ -h` throughout. -/
theorem releaseSlope_bounds (d : TailData) (t : ℝ) :
    -1 ≤ releaseSlope d t ∧ releaseSlope d t ≤ -d.h := by
  have ha1 := sigma_le_one t
  have hb0 := sigma_nonneg (t - d.secondRampStart)
  have hab : sigma (t - d.secondRampStart) ≤ sigma t := by
    apply sigma_monotone
    dsimp [TailData.secondRampStart]
    linarith [d.longHold_pos]
  have hl : 0 ≤ 1 - d.core.lam := by linarith [d.core.lam_lt]
  have hh : 0 ≤ 1 - d.h := d.one_sub_h_pos.le
  have hla := mul_le_mul_of_nonneg_left ha1 hl
  have hhb := mul_nonneg hh hb0
  have hba := mul_le_mul_of_nonneg_left hab hh
  have hgap := mul_le_mul_of_nonneg_left ha1 (by linarith [d.h_small, d.h_pos] : 0 ≤ d.core.lam -
      d.h)
  unfold releaseSlope
  constructor <;> nlinarith

/-- The lag ODE rate `1 + l`. -/
@[expose] def releaseRate (d : TailData) (t : ℝ) : ℝ := 1 + releaseSlope d t
/-- The lag ODE source `-l - h`. -/
@[expose] def releaseSource (d : TailData) (t : ℝ) : ℝ := -releaseSlope d t - d.h
/-- The initial lag `(λ - h)/(1 - λ)` at the start of the exterior transition. -/
@[expose] def initialLag (d : TailData) : ℝ := (d.core.lam - d.h) / (1 - d.core.lam)

/-- The initial lag exceeds `h`. -/
theorem initialLag_gt_h (d : TailData) : d.h < initialLag d := by
  apply (lt_div_iff₀ (show 0 < 1 - d.core.lam by linarith [d.core.lam_lt])).mpr
  nlinarith [d.h_small, mul_pos d.h_pos d.core.lam_pos]

/-- The rate is smooth. -/
theorem releaseRate_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseRate d) :=
  contDiff_const.add (releaseSlope_contDiff d)

/-- The source is smooth. -/
theorem releaseSource_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseSource d) :=
  (releaseSlope_contDiff d).neg.sub contDiff_const

/-- Solution of `q' = b - a q` with `q(0) = q_0` by an integrating factor. It is LeanPDE's
`scalarLinearSolution a b 0 q`, written with the schedule primitive. -/
@[expose] def linearLag (a b : ℝ → ℝ) (q : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-primitive a t) *
    (q + primitive (fun v ↦ Real.exp (primitive a v) * b v) t)

/-- The angular lag `Q_s` across the exterior transition. -/
@[expose] def releaseLag (d : TailData) : ℝ → ℝ :=
  linearLag (releaseRate d) (releaseSource d) (initialLag d)

/-- The release lag starts at the initial lag. -/
theorem releaseLag_initial (d : TailData) : releaseLag d 0 = initialLag d := by
  simp [releaseLag, linearLag, primitive]

/-- The source `-l - h` is nonnegative. -/
theorem release_source_nonneg (d : TailData) (t : ℝ) : 0 ≤ releaseSource d t := by
  dsimp [releaseSource]
  linarith [(releaseSlope_bounds d t).2]

/-- The rate `1 + l` lies in `[0, 1]`. -/
theorem release_rate_bounds (d : TailData) (t : ℝ) :
    0 ≤ releaseRate d t ∧ releaseRate d t ≤ 1 := by
  dsimp [releaseRate]
  constructor <;> linarith [(releaseSlope_bounds d t).1, (releaseSlope_bounds d t).2, d.h_pos]

/-- The rate integrates to at most `2` over the transitions. -/
theorem release_rate_integral_bound (d : TailData) :
    primitive (releaseRate d) d.rampEnd ≤ 2 := by
  have hc := (releaseRate_contDiff d).continuous
  have h1 : (∫ t in (0 : ℝ)..1, releaseRate d t) ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
      (g := fun _ ↦ (1 : ℝ)) (by norm_num) (hc.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun t _ ↦ (release_rate_bounds d t).2)
    simpa using h
  have hm : (∫ t in (1 : ℝ)..d.secondRampStart, releaseRate d t) = 0 := by
    calc
      _ = ∫ _t in (1 : ℝ)..d.secondRampStart, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' := uIcc_of_le (show 1 ≤ d.secondRampStart by
          dsimp [TailData.secondRampStart]; linarith [d.longHold_pos]) ▸ ht
        dsimp [releaseRate]
        rw [releaseSlope_plateau d ht'.1 ht'.2]
        norm_num
      _ = 0 := by simp
  have h2 : (∫ t in d.secondRampStart..d.rampEnd, releaseRate d t) ≤ 1 := by
    have hle : d.secondRampStart ≤ d.rampEnd := by dsimp [TailData.rampEnd]; linarith
    have h := intervalIntegral.integral_mono_on (μ := volume) hle
      (g := fun _ ↦ (1 : ℝ)) (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t _ ↦ (release_rate_bounds d t).2)
    simpa [TailData.rampEnd] using h
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 d.secondRampStart)
  have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 d.secondRampStart) (hc.intervalIntegrable d.secondRampStart d.rampEnd)
  unfold primitive
  linarith

/-- At the end of the transitions the lag exceeds the terminal debt: the debt is below
`e^{-2} h`, and the lag keeps at least `e^{-2}` of its initial value, which exceeds `h`. -/
theorem releaseLag_gt_tailDebt (d : TailData) : tailDebt d < releaseLag d d.rampEnd := by
  have hsmall : tailDebt d < Real.exp (-2) * d.h := by
    have hden : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
    have hp : 0 ≤ Real.exp 3 * d.rho := mul_nonneg (Real.exp_pos _).le d.rho_pos.le
    have hdiv : Real.exp 3 * d.rho / (1 - d.rho) ≤ 2 * Real.exp 3 * d.rho := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg hp (show 0 ≤ 1 - 2 * d.rho by linarith [d.rho_lt_half])]
    have hr : d.rho ≤ (Real.exp (-5) / 16) * d.h :=
      mul_le_mul_of_nonneg_right tailCoefficient_le d.h_pos.le
    have hb : tailDebt d ≤ Real.exp (-2) * d.h / 8 := by
      calc
        tailDebt d ≤ Real.exp 3 * d.rho / (1 - d.rho) := (tailDebt_bounds d).2
        _ ≤ 2 * Real.exp 3 * d.rho := hdiv
        _ ≤ 2 * Real.exp 3 * ((Real.exp (-5) / 16) * d.h) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
        _ = Real.exp (-2) * d.h / 8 := by cas
    exact hb.trans_lt (by nlinarith [mul_pos (Real.exp_pos (-2)) d.h_pos])
  have hlow : Real.exp (-2) * initialLag d ≤ releaseLag d d.rampEnd := by
    have hsource : 0 ≤ primitive
        (fun t ↦ Real.exp (primitive (releaseRate d) t) * releaseSource d t) d.rampEnd :=
      intervalIntegral.integral_nonneg d.rampEnd_pos.le
        (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (release_source_nonneg d t))
    have he : Real.exp (-2) ≤ Real.exp (-primitive (releaseRate d) d.rampEnd) :=
      Real.exp_le_exp.mpr (by linarith [release_rate_integral_bound d])
    have hq : 0 ≤ initialLag d := d.h_pos.le.trans (initialLag_gt_h d).le
    unfold releaseLag linearLag
    nlinarith [mul_nonneg (Real.exp_pos (-primitive (releaseRate d) d.rampEnd)).le hsource,
      mul_le_mul_of_nonneg_right he hq]
  have h := mul_lt_mul_of_pos_left (initialLag_gt_h d) (Real.exp_pos (-2))
  exact hsmall.trans (h.trans_le hlow)

/-- Length of the hold at slope `-h` that decays the lag to the terminal debt. -/
def decayHold (d : TailData) : ℝ :=
  Real.log (releaseLag d d.rampEnd / tailDebt d) / (1 - d.h)

/-- The decay hold is positive. -/
theorem decayHold_pos (d : TailData) : 0 < decayHold d := by
  apply div_pos _ d.one_sub_h_pos
  apply Real.log_pos
  exact (one_lt_div (tailDebt_pos d)).mpr (releaseLag_gt_tailDebt d)

/-- The decay hold takes the lag exactly to the terminal debt. -/
theorem decayHold_hits_target (d : TailData) :
    releaseLag d d.rampEnd * Real.exp (-(1 - d.h) * decayHold d) = tailDebt d := by
  have hq : 0 < releaseLag d d.rampEnd := (tailDebt_pos d).trans (releaseLag_gt_tailDebt d)
  have hd := tailDebt_pos d
  have he : -(1 - d.h) * decayHold d = -Real.log (releaseLag d d.rampEnd / tailDebt d) := by
    unfold decayHold
    field_simp [d.one_sub_h_pos.ne']
  rw [he, Real.exp_neg, Real.exp_log (div_pos hq hd)]
  field_simp

/-! ## One globally smooth positive angular profile -/

/-- The logarithm `log (1 + η^2)` of the inverse angular shape. -/
@[expose] def logShape (eta : ℝ) : ℝ := Real.log (1 + eta ^ 2)

/-- Factor that interpolates the angular shape `f(η)` to the uniform value `1/2`. -/
@[expose] def flattenFactor (d : TailData) (p : ℝ × ℝ) : ℝ :=
  Real.exp (sigma ((p.1 - d.core.endpoint) / flattenLength) * (logShape p.2 - Real.log 2))

/-- The angular profile after interpolation to the uniform shape. -/
@[expose] def flattened (d : TailData) (p : ℝ × ℝ) : ℝ :=
  angular d.core.P d.core.dropLength d.core.lam p * flattenFactor d p

/-- The interpolated profile is smooth. -/
theorem flattened_contDiff (d : TailData) : ContDiff ℝ ∞ (flattened d) :=
  (angular_contDiff _ _ _).mul
    ((sigma_contDiff.comp ((contDiff_fst.sub contDiff_const).div_const flattenLength)).mul
      ((((contDiff_const.add (contDiff_id.pow 2)).log (fun eta ↦ by positivity)).comp
        contDiff_snd).sub contDiff_const)).exp

/-- The interpolated profile is positive. -/
theorem flattened_pos (d : TailData) (p : ℝ × ℝ) : 0 < flattened d p :=
  mul_pos (angular_pos d.core.P_pos _ _ _) (Real.exp_pos _)

/-- After the interpolation the profile is uniform, half the radial amplitude. -/
theorem flattened_uniform (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) :
    flattened d (y, eta) = radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  have hs : 1 ≤ (y - d.core.endpoint) / flattenLength := by
    apply (le_div_iff₀ flattenLength_pos).mpr
    dsimp [TailData.flattenEnd] at hy
    linarith
  have hp : 0 < 1 + eta ^ 2 := by positivity
  simp only [flattened, angular, flattenFactor, sigma_one hs, one_mul, logShape,
    Real.exp_sub, Real.exp_log hp, Real.exp_log (by norm_num : (0 : ℝ) < 2), shape]
  field_simp

/-- The accumulated change `∫_0^t (l + λ)` of the log amplitude. -/
@[expose] def releaseAdjustment (d : TailData) : ℝ → ℝ :=
  primitive (fun t ↦ releaseSlope d t + d.core.lam)

/-- The log amplitude change vanishes before the transition. -/
private theorem releaseAdjustment_early (d : TailData) {t : ℝ} (ht : t ≤ 0) :
    releaseAdjustment d t = 0 := by
  unfold releaseAdjustment primitive
  calc
    _ = ∫ _v in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      have hv' := (uIcc_of_ge ht ▸ hv).2
      have hv'' : v - d.secondRampStart ≤ 0 := by
        dsimp [TailData.secondRampStart]
        linarith [d.longHold_pos]
      simp [releaseSlope, sigma_zero hv', sigma_zero hv'']
    _ = 0 := by simp

/-- Start of the terminal interval. -/
@[expose] def tailStart (d : TailData) : ℝ := d.releaseStart + d.rampEnd + decayHold d
/-- End of the terminal interval, three log units later. -/
@[expose] def tailEnd (d : TailData) : ℝ := tailStart d + 3

/-- The exterior transition starts after the interpolation. -/
theorem releaseStart_gt_flattenEnd (d : TailData) : d.flattenEnd < d.releaseStart := by
  dsimp [TailData.releaseStart]
  linarith [d.uniformWait_pos]

/-- The interpolation ends after the core endpoint. -/
theorem flattenEnd_gt_core (d : TailData) : d.core.endpoint < d.flattenEnd := by
  dsimp [TailData.flattenEnd]
  linarith [flattenLength_pos]

/-- The terminal interval starts after the exterior transition starts. -/
theorem tailStart_gt_release (d : TailData) : d.releaseStart < tailStart d := by
  dsimp [tailStart]
  linarith [d.rampEnd_pos, decayHold_pos d]

/-- The final angular profile: interpolated, released and tapered. -/
@[expose] def finalAngular (d : TailData) (p : ℝ × ℝ) : ℝ :=
  flattened d p * Real.exp (releaseAdjustment d (p.1 - d.releaseStart)) *
    (tailShape d (p.1 - tailStart d) / (1 - d.rho))

/-- The final angular profile is smooth. -/
theorem finalAngular_contDiff (d : TailData) : ContDiff ℝ ∞ (finalAngular d) :=
  ((flattened_contDiff d).mul ((primitive_contDiff ((releaseSlope_contDiff d).add
      contDiff_const)).comp
    (contDiff_fst.sub contDiff_const)).exp).mul
    (((tailShape_contDiff d).comp (contDiff_fst.sub contDiff_const)).div_const _)

/-- The final angular profile is positive. -/
theorem finalAngular_pos (d : TailData) (p : ℝ × ℝ) : 0 < finalAngular d p :=
  mul_pos (mul_pos (flattened_pos d p) (Real.exp_pos _))
    (div_pos (tailShape_pos d _) (by linarith [d.rho_lt_half]))

/-- Before the release start the final angular profile is the flattened profile. -/
theorem finalAngular_before_release (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : y ≤ d.releaseStart) : finalAngular d (y, eta) = flattened d (y, eta) := by
  have ht : y - tailStart d ≤ 1 := by linarith [tailStart_gt_release d]
  have hn : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  simp [finalAngular, releaseAdjustment_early d (sub_nonpos.mpr hy), tailShape_early d ht, hn]

/-- Up to the core endpoint the final profile is the core angular profile. -/
theorem finalAngular_before (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : y ≤ d.core.endpoint) :
    finalAngular d (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) := by
  have hrel : y - d.releaseStart ≤ 0 := by
    linarith [flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]
  have htail : y - tailStart d ≤ 1 := by linarith [tailStart_gt_release d]
  have hden : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  have hs : (y - d.core.endpoint) / flattenLength ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) flattenLength_pos.le
  simp [finalAngular, flattened, flattenFactor, sigma_zero hs, releaseAdjustment_early d hrel,
    tailShape_early d htail, hden]

/-- The `η`-independent carrier of the final profile after interpolation. -/
@[expose] def carrier (d : TailData) (y : ℝ) : ℝ :=
  (radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2) *
    Real.exp (releaseAdjustment d (y - d.releaseStart))

/-- After interpolation the final profile is the carrier times the normalized taper. -/
theorem finalAngular_uniform (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) :
    finalAngular d (y, eta) = carrier d y * (tailShape d (y - tailStart d) / (1 - d.rho)) := by
  rw [finalAngular, flattened_uniform d eta hy]
  rfl

/-- After interpolation the final profile does not depend on `η`. -/
theorem finalAngular_eta_independent (d : TailData) (eta eta' : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) : finalAngular d (y, eta) = finalAngular d (y, eta') := by
  rw [finalAngular_uniform d eta hy, finalAngular_uniform d eta' hy]

/-- During the uniform wait the final profile is half the radial amplitude. -/
theorem finalAngular_uniform_wait (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) (hy' : y ≤ d.releaseStart) :
    finalAngular d (y, eta) = radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  have htail : y - tailStart d ≤ 1 := by linarith [tailStart_gt_release d]
  have hden : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  rw [finalAngular_uniform d eta hy]
  simp [carrier, releaseAdjustment_early d (by linarith : y - d.releaseStart ≤ 0),
    tailShape_early d htail, hden]

/-- The core endpoint is past the hold start. -/
theorem coreEndpoint_ge_hold (d : TailData) : d.core.holdStart ≤ d.core.endpoint := by
  have h := d.core.pulseStart_ge_hold
  dsimp [OutgoingSchedule.Parameters.endpoint]
  linarith [d.core.pulseLength_pos]

/-- After both transitions the carrier decays like `e^{-(1/2 + h) y}`. -/
private theorem carrier_late_scaling (d : TailData) {a y : ℝ}
    (ha : d.releaseStart + d.rampEnd ≤ a) (hay : a ≤ y) :
    carrier d y = carrier d a * Real.exp (-(1 / 2 + d.h) * (y - a)) := by
  have har : d.rampEnd ≤ a - d.releaseStart := by linarith
  have hat : a - d.releaseStart ≤ y - d.releaseStart := by linarith
  have hahold : d.core.holdStart ≤ a := by
    linarith [coreEndpoint_ge_hold d, flattenEnd_gt_core d, releaseStart_gt_flattenEnd d,
      d.rampEnd_pos]
  have hE := radialAmplitude_hold d.core.dropLength_pos.le hahold hay
    (P := d.core.P) (lam := d.core.lam)
  have hG : releaseAdjustment d (y - d.releaseStart) = releaseAdjustment d (a - d.releaseStart) +
      (d.core.lam - d.h) * ((y - d.releaseStart) - (a - d.releaseStart)) := by
    have h := primitive_increment (g := fun v ↦ releaseSlope d v + d.core.lam)
      ((releaseSlope_contDiff d).continuous.add continuous_const) (a - d.releaseStart)
      (y - d.releaseStart) (d.core.lam - d.h) ?_
    · simpa only [releaseAdjustment, mul_comm (y - d.releaseStart - (a - d.releaseStart))] using h
    · intro v hv
      rw [releaseSlope_late d (har.trans (uIcc_of_le hat ▸ hv).1)]
      ring
  unfold carrier
  rw [hE, hG]
  cas

/-- The exterior power constant. -/
@[expose] def powerConstant (d : TailData) : ℝ :=
  carrier d (tailStart d) * Real.exp ((1 / 2 + d.h) * tailStart d) / (1 - d.rho)

/-- The power constant is positive. -/
theorem powerConstant_pos (d : TailData) : 0 < powerConstant d :=
  div_pos (mul_pos (mul_pos (div_pos (mul_pos d.core.P_pos (Real.exp_pos _)) two_pos)
    (Real.exp_pos _)) (Real.exp_pos _)) (by linarith [d.rho_lt_half])

/-- On the terminal interval the final profile is the power law times the taper. -/
theorem finalAngular_tail (d : TailData) (eta : ℝ) {y : ℝ} (hy : tailStart d ≤ y) :
    finalAngular d (y, eta) =
      powerConstant d * Real.exp (-(1 / 2 + d.h) * y) * tailShape d (y - tailStart d) := by
  have hflat : d.flattenEnd ≤ y := by
    linarith [tailStart_gt_release d, releaseStart_gt_flattenEnd d]
  have hstart : d.releaseStart + d.rampEnd ≤ tailStart d := by
    dsimp [tailStart]
    linarith [decayHold_pos d]
  rw [finalAngular_uniform d eta hflat, carrier_late_scaling d hstart hy]
  have he : Real.exp (-(1 / 2 + d.h) * (y - tailStart d)) =
      Real.exp ((1 / 2 + d.h) * tailStart d) * Real.exp (-(1 / 2 + d.h) * y) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  unfold powerConstant
  ring

/-- Past the tail end the final profile is the power law `C e^{-(1/2 + h) y}`. -/
theorem finalAngular_eventual_power (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : tailEnd d ≤ y) :
    finalAngular d (y, eta) = powerConstant d * Real.exp (-(1 / 2 + d.h) * y) := by
  have hy' : tailStart d ≤ y := by dsimp [tailEnd] at hy; linarith
  have ht : 3 ≤ y - tailStart d := by dsimp [tailEnd] at hy; linarith
  rw [finalAngular_tail d eta hy', tailShape_late d ht, mul_one]

/-! ## The prescribed taper solves the backward lag equation -/

/-- The terminal lag rate `1 + l`. -/
@[expose] def tailRate (d : TailData) (t : ℝ) : ℝ := 1 + tailLogSlope d t

/-- The weighted taper derivative `e^{(1-h)t} f'(t)`. -/
@[expose] def weightedTailDerivative (d : TailData) (t : ℝ) : ℝ :=
  Real.exp ((1 - d.h) * t) * tailShapeDeriv d t

/-- The weighted taper derivative is smooth. -/
theorem weightedTailDerivative_contDiff (d : TailData) :
    ContDiff ℝ ∞ (weightedTailDerivative d) :=
  (contDiff_const.mul contDiff_id).exp.mul (tailShapeDeriv_contDiff d)

/-- Numerator of the terminal lag. -/
@[expose] def tailNumerator (d : TailData) (t : ℝ) : ℝ :=
  Real.exp (-(1 - d.h) * t) *
    (primitive (weightedTailDerivative d) 3 - primitive (weightedTailDerivative d) t)

/-- The terminal lag (A.16), vanishing at the tail end. -/
@[expose] def tailLag (d : TailData) (t : ℝ) : ℝ := tailNumerator d t / tailShape d t

/-- The terminal lag solves the lag ODE with source `-f'/f`. -/
theorem tailLag_hasDerivAt (d : TailData) (t : ℝ) :
    HasDerivAt (tailLag d)
      (-tailRate d t * tailLag d t - tailShapeDeriv d t / tailShape d t) t := by
  have hn : HasDerivAt (tailNumerator d)
      (-(1 - d.h) * tailNumerator d t - tailShapeDeriv d t) t := by
    have h := (((hasDerivAt_id t).const_mul (-(1 - d.h))).exp).mul
      ((hasDerivAt_const t (primitive (weightedTailDerivative d) 3)).sub
        (hasDerivAt_primitive (weightedTailDerivative_contDiff d).continuous t))
    have he : Real.exp (-(1 - d.h) * t) * Real.exp ((1 - d.h) * t) = 1 := by cas
    convert! h using 1
    dsimp [tailNumerator, weightedTailDerivative]
    nlinarith [congrArg (fun x : ℝ ↦ x * tailShapeDeriv d t) he]
  have h := hn.div (tailShape_hasDerivAt d t)
    (tailShape_pos d t).ne'
  have hf := (tailShape_pos d t).ne'
  convert! h using 1
  dsimp [tailLag, tailRate, tailLogSlope]
  field_simp [hf]; ring

/-- The lag on the hold at slope `-h`, decaying at rate `1 - h`. -/
@[expose] def holdLag (d : TailData) (t : ℝ) : ℝ :=
  releaseLag d d.rampEnd * Real.exp (-(1 - d.h) * t)

/-- The hold lag decays at rate `1 - h`. -/
theorem holdLag_hasDerivAt (d : TailData) (t : ℝ) :
    HasDerivAt (holdLag d) (-(1 - d.h) * holdLag d t) t := by
  unfold holdLag
  generalize releaseLag d d.rampEnd = q
  cas

/-- The hold lag joins the release lag and the terminal lag. -/
theorem holdLag_matches (d : TailData) :
    holdLag d 0 = releaseLag d d.rampEnd ∧ holdLag d (decayHold d) = tailLag d 0 := by
  constructor
  · simp [holdLag]
  · rw [holdLag, decayHold_hits_target d]
    simp [tailLag, tailNumerator, weightedTailDerivative, primitive, tailDebt,
      tailShape_early d (show (0 : ℝ) ≤ 1 by norm_num)]

/-! ## The exact flattening slope and the unchanged axial histories -/

/-- The log slope of the interpolated profile. -/
def flatteningSlope (d : TailData) (y eta : ℝ) : ℝ :=
  -d.core.lam + (deriv sigma ((y - d.core.endpoint) / flattenLength) / flattenLength) *
    (logShape eta - Real.log 2)

/-- The interpolation slope lies in `[-λ - 1/10, -λ]`. -/
theorem flatteningSlope_bounds (d : TailData) (y eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    -d.core.lam - 1 / 10 ≤ flatteningSlope d y eta ∧
      flatteningSlope d y eta ≤ -d.core.lam := by
  have hJ0 : 0 ≤ logShape eta := Real.log_nonneg (by nlinarith [sq_nonneg eta])
  have hJ1 : logShape eta ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hD0 := sigma_derivative_nonneg ((y - d.core.endpoint) / flattenLength)
  have hD1 := sigma_derivative_le ((y - d.core.endpoint) / flattenLength)
  have hS : 0 ≤ stepBound := le_trans (by norm_num) stepBound_ge_one
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod : deriv sigma ((y - d.core.endpoint) / flattenLength) *
      (Real.log 2 - logShape eta) ≤ stepBound * Real.log 2 := by nlinarith
  have hlen : stepBound * Real.log 2 ≤ flattenLength / 10 := by cas
  have hquot : (deriv sigma ((y - d.core.endpoint) / flattenLength) *
      (Real.log 2 - logShape eta)) / flattenLength ≤ 1 / 10 := by
    apply (div_le_iff₀ flattenLength_pos).mpr
    linarith
  have hid : (deriv sigma ((y - d.core.endpoint) / flattenLength) / flattenLength) *
      (logShape eta - Real.log 2) =
      -(deriv sigma ((y - d.core.endpoint) / flattenLength) *
        (Real.log 2 - logShape eta) / flattenLength) := by ring
  have hsign := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg hD0 flattenLength_pos.le) (sub_nonpos.mpr hJ1)
  unfold flatteningSlope
  constructor
  · rw [hid]
    linarith
  · linarith

/-- Derivative of the interpolated profile. -/
theorem flattened_hasDerivAt (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.core.endpoint ≤ y) :
    HasDerivAt (fun t ↦ flattened d (t, eta))
      (flattened d (y, eta) * (flatteningSlope d y eta - 1 / 2)) y := by
  have hbase :=
      (radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y).mul_const (shape eta)
  have hs := (sigma_contDiff.differentiable (by simp)
    ((y - d.core.endpoint) / flattenLength)).hasDerivAt
  have hstep := hs.comp y (((hasDerivAt_id y).sub_const d.core.endpoint).div_const flattenLength)
  have hf := (hstep.mul_const (logShape eta - Real.log 2)).exp
  have hhold : d.core.dropLength + 2 ≤ y := (coreEndpoint_ge_hold d).trans hy
  have hl := slope_hold d.core.dropLength_pos.le hhold (lam := d.core.lam)
  convert! hbase.mul hf using 1
  dsimp [flattened, angular, flattenFactor, flatteningSlope]
  rw [hl]
  ring

/-- The log slope `l` of the final profile on and after the exterior transition. -/
@[expose] def profileSlope (d : TailData) (y : ℝ) : ℝ :=
  releaseSlope d (y - d.releaseStart) + tailShapeDeriv d (y - tailStart d) /
      tailShape d (y - tailStart d)

/-- Derivative of the final profile on the exterior transition. -/
theorem finalAngular_hasDerivAt_on_release (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    HasDerivAt (fun t ↦ finalAngular d (t, eta))
      (finalAngular d (y, eta) * (profileSlope d y - 1 / 2)) y := by
  have hflat : d.flattenEnd < y := (releaseStart_gt_flattenEnd d).trans_le hy
  have hshape := ((tailShape_hasDerivAt d (y - tailStart d)).comp y
    ((hasDerivAt_id y).sub_const (tailStart d))).div_const (1 - d.rho)
  have hcarrier : HasDerivAt (carrier d)
      (carrier d y * (releaseSlope d (y - d.releaseStart) - 1 / 2)) y := by
    have hbase := (radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y).div_const 2
    have hprim := hasDerivAt_primitive (f := fun t ↦ releaseSlope d t + d.core.lam)
      ((releaseSlope_contDiff d).continuous.add continuous_const) (y - d.releaseStart)
    have h := hbase.mul (hprim.comp y ((hasDerivAt_id y).sub_const d.releaseStart)).exp
    have hhold : d.core.dropLength + 2 ≤ y := by
      have h0 := coreEndpoint_ge_hold d
      dsimp [OutgoingSchedule.Parameters.holdStart] at h0
      linarith [flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]
    convert! h using 1
    dsimp [carrier, releaseAdjustment]
    rw [slope_hold d.core.dropLength_pos.le hhold (lam := d.core.lam)]
    ring
  have hprod := hcarrier.mul hshape
  have heq : (fun t ↦ finalAngular d (t, eta)) =ᶠ[𝓝 y]
      (fun t ↦ carrier d t * (tailShape d (t - tailStart d) / (1 - d.rho))) := by
    filter_upwards [lt_mem_nhds hflat] with t ht
    exact finalAngular_uniform d eta ht.le
  have h' := hprod.congr_of_eventuallyEq heq
  convert! h' using 1
  rw [finalAngular_uniform d eta hflat.le]
  dsimp [profileSlope]
  have hf := (tailShape_pos d (y - tailStart d)).ne'
  have hd : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  field_simp [hf, hd]; ring

/-- Log derivative of the final profile on the exterior transition. -/
theorem finalAngular_log_hasDerivAt_on_release (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart ≤ y) :
    HasDerivAt (fun t ↦ Real.log (finalAngular d (t, eta)))
      (profileSlope d y - 1 / 2) y := by
  have hp := (finalAngular_pos d (y, eta)).ne'
  convert! (finalAngular_hasDerivAt_on_release d eta hy).log hp using 1
  field_simp

/-- On the terminal interval the profile slope is the terminal log slope. -/
theorem profileSlope_tail (d : TailData) {y : ℝ} (hy : tailStart d ≤ y) :
    profileSlope d y = tailLogSlope d (y - tailStart d) := by
  have ht : d.rampEnd ≤ y - d.releaseStart := by
    dsimp [tailStart] at hy
    linarith [decayHold_pos d]
  unfold profileSlope tailLogSlope
  rw [releaseSlope_late d ht]

/-- The last four log units are available for the separate angular reset. -/
theorem uniformWait_gt_twentyseven (d : TailData) : 27 < d.uniformWait := by
  have h := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr d.core.lam_pos)
  simp only [one_div, inv_inv] at h
  dsimp [TailData.uniformWait]
  simp only [one_div]
  nlinarith [d.core.lam_lt]


end NavierStokes.OutgoingTail
