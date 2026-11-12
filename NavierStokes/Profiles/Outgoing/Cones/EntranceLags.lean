/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Profiles.Outgoing.PulseBounds
public import NavierStokes.Profiles.Pressure.Future
import CAS.ExactTactic
import PDE.Analysis.Evolution.ODE.Linear.Scalar.Barrier
import CAS.CEGA
public import NavierStokes.Profiles.Axis.Natural.Data.Basic

/-!
# Scheduled lags through the axial drop

Before the pulse the corrected outgoing profile of Proposition A.4 has the explicit form
`U = k(y) η` and `E = E_*(y) f(η)`, so the lags `Q_s, N_s` of (4.9) reduce to scalar
exponential averages of the schedule. Each average starts from the integral of the ideal
incoming history of (A.7), so the lags satisfy (4.16) with the full past included and no cone
estimate is assumed. The angular lag stays above `coneFloor · (η² + e^{-y})` up to the hold,
uniformly in `P, λ, h, m`. The axial lag is bounded by `axialBound · |η| (1 + y) E²` on the
drop, using the future pressure bounds for `Π` and its `η` derivatives. The exponential
identities are closed by SymLean's `cas`, and the derivative of the shape by `cas`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5, the reference inner profile and the axial transition: the lower bound (A.26) for
  `Q_s` and the bound for `N_s`.
-/

public section

noncomputable section

open PDE.Analysis (hasDerivAt_primitive primitive)

namespace NavierStokes.OutgoingEntranceCone

open Set Filter MeasureTheory
open scoped Topology ContDiff
open OutgoingSchedule OutgoingTail NaturalAxisData
open PDE.Analysis.Evolution (contDiff_scalarLinearSolution hasDerivAt_scalarLinearSolution
  scalarLinearSolution_lower_barrier)

/-- Exponential average `e^{-y}(b₀ + ∫_0^y e^t b)`, where `b₀` is the integral of the ideal incoming
history. -/
@[expose] noncomputable def historyAverage (b : ℝ → ℝ) (b₀ y : ℝ) : ℝ :=
  linearLag (fun _ ↦ 1) b b₀ y

/-- Closed form of `historyAverage`. -/
theorem historyAverage_formula (b : ℝ → ℝ) (b₀ y : ℝ) :
    historyAverage b b₀ y = Real.exp (-y) *
      (b₀ + ∫ t in (0 : ℝ)..y, Real.exp t * b t) := by
  simp [historyAverage, linearLag, primitive]

/-- The history average solves `A' = b - A`. -/
private theorem historyAverage_hasDerivAt {b : ℝ → ℝ} (hb : Continuous b) (b₀ y : ℝ) :
    HasDerivAt (historyAverage b b₀) (b y - historyAverage b b₀ y) y := by
  have h := hasDerivAt_scalarLinearSolution (a := fun _ ↦ 1) continuous_const hb 0 b₀ y
  rwa [one_mul] at h

/-- `∫_0^y e^{R} r = e^{R(y)} - 1` for the primitive `R` of `r`. -/
private theorem integral_integratingFactor_rate {r : ℝ → ℝ} (hr : Continuous r) (y : ℝ) :
    (∫ t in (0 : ℝ)..y, Real.exp (primitive r t) * r t) =
      Real.exp (primitive r y) - 1 := by
  have hd : ∀ t, HasDerivAt (fun x ↦ Real.exp (primitive r x))
      (Real.exp (primitive r t) * r t) t := by
    intro t
    exact (hasDerivAt_primitive hr t).exp
  simpa [primitive] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t)
        (((Real.continuous_exp.comp (PDE.Analysis.continuous_primitive hr)).mul
          hr).intervalIntegrable 0 y)

/-- A linear lag whose source is the rate times the initial value stays constant. -/
private theorem linearLag_constant {r b : ℝ → ℝ} (hr : Continuous r) {q₀ y : ℝ}
    (hb : ∀ t ∈ uIcc (0 : ℝ) y, b t = r t * q₀) : linearLag r b q₀ y = q₀ := by
  have hi : (∫ t in (0 : ℝ)..y, Real.exp (primitive r t) * b t) =
      (Real.exp (primitive r y) - 1) * q₀ := by
    calc
      _ = ∫ t in (0 : ℝ)..y, (Real.exp (primitive r t) * r t) * q₀ := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [hb t ht]
        ring
      _ = _ := by rw [intervalIntegral.integral_mul_const, integral_integratingFactor_rate hr]
  unfold linearLag
  change Real.exp (-primitive r y) *
    (q₀ + (∫ t in (0 : ℝ)..y, Real.exp (primitive r t) * b t)) = q₀
  rw [hi]
  cas

/-- Nonnegative data and incoming value give a nonnegative history average. -/
private theorem historyAverage_nonneg {b : ℝ → ℝ} {b₀ y : ℝ}
    (h₀ : 0 ≤ b₀) (hy : 0 ≤ y) (hb : ∀ t ∈ Icc (0 : ℝ) y, 0 ≤ b t) :
    0 ≤ historyAverage b b₀ y := by
  rw [historyAverage_formula]
  apply mul_nonneg (Real.exp_pos _).le
  exact add_nonneg h₀ (intervalIntegral.integral_nonneg hy
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hb t ht)))

/-- Data and incoming value bounded by `K` give a history average bounded by `K`. -/
theorem historyAverage_le {b : ℝ → ℝ} (hbc : Continuous b) {b₀ K y : ℝ}
    (h₀ : b₀ ≤ K) (hy : 0 ≤ y) (hb : ∀ t ∈ Icc (0 : ℝ) y, b t ≤ K) :
    historyAverage b b₀ y ≤ K := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hy
    ((Real.continuous_exp.fun_mul hbc).intervalIntegrable 0 y)
    ((Real.continuous_exp.fun_mul continuous_const).intervalIntegrable 0 y)
    (fun t ht ↦ mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_mul_const, integral_exp] at hi
  simp only [Real.exp_zero] at hi
  rw [historyAverage_formula]
  calc
    _ ≤ Real.exp (-y) * (K + (Real.exp y - 1) * K) := by gcongr
    _ = K := by cas

/-- After the data vanish the history average decays like `e^{-(y-a)}`. -/
theorem historyAverage_late {b : ℝ → ℝ} (hbc : Continuous b) {b₀ a y : ℝ}
    (hay : a ≤ y) (hb : ∀ t, a ≤ t → b t = 0) :
    historyAverage b b₀ y = Real.exp (-(y - a)) * historyAverage b b₀ a := by
  have hi := integral_stops (Real.continuous_exp.fun_mul hbc) hay
    (fun t ht ↦ by rw [hb t ht, mul_zero])
  rw [historyAverage_formula, hi, historyAverage_formula, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The averaged axial coefficient `M/(X η)`; the incoming value integrates `k = 4`. -/
@[expose] noncomputable def averagedDrop (c : Parameters) : ℝ → ℝ :=
  historyAverage (dropCoefficient c.m) 4

/-- The averaged squared axial coefficient; the incoming value integrates `k² = 16`. -/
@[expose] noncomputable def averagedDropSquare (c : Parameters) : ℝ → ℝ :=
  historyAverage (fun y ↦ dropCoefficient c.m y ^ 2) 16

/-- Before the drop starts the averaged axial coefficient is `4`. -/
private theorem averagedDrop_early (c : Parameters) {y : ℝ} (hy : y ≤ 1) :
    averagedDrop c y = 4 :=
  linearLag_constant continuous_const fun t ht ↦ by
    simpa using dropCoefficient_early c.m (ht.2.trans (max_le (by norm_num) hy))

/-- On `y ≥ 0` the averaged axial coefficient lies in `[0, 4]`. -/
theorem averagedDrop_bounds (c : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ averagedDrop c y ∧ averagedDrop c y ≤ 4 := by
  exact ⟨historyAverage_nonneg (by norm_num) hy (fun t _ ↦ (dropCoefficient_bounds c.m t).1),
    historyAverage_le (dropCoefficient_contDiff c.m_pos).continuous le_rfl hy
      (fun t _ ↦ (dropCoefficient_bounds c.m t).2)⟩

/-- On `y ≥ 0` the averaged squared coefficient lies in `[0, 16]`. -/
private theorem averagedDropSquare_bounds (c : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ averagedDropSquare c y ∧ averagedDropSquare c y ≤ 16 := by
  refine ⟨historyAverage_nonneg (by norm_num) hy (fun t _ ↦ sq_nonneg _),
    historyAverage_le ((dropCoefficient_contDiff c.m_pos).pow 2).continuous le_rfl hy ?_⟩
  intro t _
  nlinarith [(dropCoefficient_bounds c.m t).1, (dropCoefficient_bounds c.m t).2]

/-- Before the pulse `M/X` is the averaged axial coefficient times `η`. -/
theorem averagedDrop_is_mass_history (c : Parameters) (amp : ℝ → ℝ) (η : ℝ)
    {y : ℝ} (hy : y ≤ c.pulseStart) :
    massMoment c amp η y / Real.exp y = averagedDrop c y * η := by
  have hi : (∫ t in (0 : ℝ)..y, Real.exp t * axial c amp (t, η)) =
      (∫ t in (0 : ℝ)..y, Real.exp t * dropCoefficient c.m t) * η := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [axial_before_pulse c amp η (ht.2.trans (max_le c.pulseStart_pos.le hy))]
    ring
  rw [massMoment, hi, averagedDrop, historyAverage_formula, Real.exp_neg]
  ring

/-- On the second ramp the averaged axial coefficient is at most `1/2`. -/
private theorem averagedDrop_small_on_second_ramp (c : Parameters) {y : ℝ}
    (hy : c.dropLength + 1 ≤ y) : averagedDrop c y ≤ 1 / 2 := by
  have he : Real.exp c.m ≤ y := by dsimp [Parameters.dropLength] at hy; linarith
  have hlate := historyAverage_late (dropCoefficient_contDiff c.m_pos).continuous he
    (fun t ht ↦ dropCoefficient_late c.m_pos ht) (b₀ := (4 : ℝ))
  change averagedDrop c y = Real.exp (-(y - Real.exp c.m)) * averagedDrop c (Real.exp c.m) at hlate
  rw [hlate]
  have hbar := (averagedDrop_bounds c (Real.exp_pos c.m).le).2
  have hex : Real.exp (-(y - Real.exp c.m)) ≤ (1 / 8 : ℝ) := by
    rw [Real.exp_neg]
    rw [← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hlin := Real.add_one_le_exp (y - Real.exp c.m)
    dsimp [Parameters.dropLength] at hy
    norm_num
    linarith
  nlinarith [Real.exp_pos (-(y - Real.exp c.m))]

/-- The rate `2η / (1 + η²)`, so that `f'(η) = -shapeGradient η · f(η)`. -/
@[expose] noncomputable def shapeGradient (η : ℝ) : ℝ := 2 * η / (1 + η ^ 2)

/-- `shapeGradient` is smooth. -/
theorem shapeGradient_contDiff : ContDiff ℝ ∞ shapeGradient :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    (fun η ↦ by positivity)

/-- For `|η| ≤ 1`, `η² ≤ η · shapeGradient η ≤ 1`. -/
theorem eta_shapeGradient_bounds {η : ℝ} (hη : |η| ≤ 1) :
    η ^ 2 ≤ η * shapeGradient η ∧ η * shapeGradient η ≤ 1 := by
  have hsq := (sq_le_one_iff_abs_le_one _).mpr hη
  have hp : 0 < 1 + η ^ 2 := by positivity
  unfold shapeGradient
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg η, mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hsq)]
  · apply (div_le_one hp).mpr
    nlinarith

/-- `|shapeGradient η| ≤ 2|η|`. -/
theorem abs_shapeGradient_le (η : ℝ) : |shapeGradient η| ≤ 2 * |η| := by
  rw [shapeGradient, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (by positivity : 0 < 1 + η ^ 2)]
  exact div_le_self (by positivity) (by nlinarith [sq_nonneg η])

/-- Derivative of the axial coefficient `4(1 - σ(log y / m))` for `y > 0`. -/
private theorem dropCoefficient_hasDerivAt {m y : ℝ} (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (dropCoefficient m)
      (-(4 * deriv sigma (Real.log y / m) / (m * y))) y := by
  have hd := ((sigma_contDiff.differentiable (by simp) (Real.log y / m)).hasDerivAt.comp y
    ((Real.hasDerivAt_log hy.ne').div_const m)).const_sub 1
  have he : dropCoefficient m =ᶠ[𝓝 y] (fun t ↦ 4 * (1 - sigma (Real.log t / m))) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact dropCoefficient_eq hm ht
  convert! (hd.const_mul 4).congr_of_eventuallyEq he using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The speed `4 σ_max / m` of the axial drop. -/
noncomputable def dropSpeed (m : ℝ) : ℝ := 4 * stepBound / m

/-- The drop speed is positive. -/
theorem dropSpeed_pos {m : ℝ} (hm : 0 < m) : 0 < dropSpeed m := by
  unfold dropSpeed
  have := stepBound_ge_one
  positivity

/-- `|k'(y)| ≤ dropSpeed m / y`. -/
theorem dropCoefficient_deriv_bound {m y : ℝ} (hm : 0 < m) (hy : 0 < y) :
    |deriv (dropCoefficient m) y| ≤ dropSpeed m / y := by
  rw [(dropCoefficient_hasDerivAt hm hy).deriv, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sigma_derivative_nonneg _))
      (mul_pos hm hy).le)]
  unfold dropSpeed
  rw [div_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sigma_derivative_le _) (by norm_num)) (mul_pos hm hy).le

/-- A long enough drop has arbitrarily small speed. -/
theorem exists_small_dropSpeed {e : ℝ} (he : 0 < e) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℝ, M ≤ m → dropSpeed m ≤ e := by
  refine ⟨4 * stepBound / e + 1, by have := stepBound_ge_one; positivity, ?_⟩
  intro m hm
  have hM : 0 < 4 * stepBound / e := by have := stepBound_ge_one; positivity
  have hmp : 0 < m := by linarith
  apply (div_le_iff₀ hmp).mpr
  have hh := (div_le_iff₀ he).mp (show 4 * stepBound / e ≤ m by linarith)
  linarith

/-! ## The angular source and its ideal incoming lag -/

/-- The transport field `W = 1 - L Ū` before the pulse, with `Ū` the averaged axial coefficient. -/
@[expose] noncomputable def transportW (c : Parameters) (h y η : ℝ) : ℝ :=
  1 - L h η * averagedDrop c y

/-- The angular rate `1 + l` in the lag equation (4.9). -/
@[expose] noncomputable def angularRate (c : Parameters) (y : ℝ) : ℝ :=
  1 + slope c.dropLength c.lam y

/-- The angular source `S_q` of (4.9) for the scheduled profile before the pulse. -/
@[expose] noncomputable def angularSource (c : Parameters) (h η y : ℝ) : ℝ :=
  -slope c.dropLength c.lam y * transportW c h y η -
    h * (1 - 2 * dropCoefficient c.m y * η ^ 2) +
      (D h + d η * dropCoefficient c.m y) * η * shapeGradient η

/-- The angular source on the ideal past `y ≤ 0`. -/
@[expose] noncomputable def idealAngularSource (h η : ℝ) : ℝ :=
  (3 / 5) * (4 * L h η - 1) - h * (1 - 8 * η ^ 2) +
    (D h + 4 * d η) * η * shapeGradient η

/-- The ideal incoming angular lag, the constant solution for the ideal source and rate `8/5`. -/
@[expose] noncomputable def idealAngularLag (h η : ℝ) : ℝ := idealAngularSource h η / (8 / 5)

/-- The angular lag `Q_s`, the solution of (4.9) with the ideal incoming value at `y = 0`. -/
@[expose] noncomputable def angularLag (c : Parameters) (h η : ℝ) : ℝ → ℝ :=
  linearLag (angularRate c) (angularSource c h η) (idealAngularLag h η)

/-- The angular rate is smooth. -/
theorem angularRate_contDiff (c : Parameters) : ContDiff ℝ ∞ (angularRate c) :=
  contDiff_const.add (slope_contDiff _ _)

/-- The angular source is smooth. -/
theorem angularSource_contDiff (c : Parameters) (h η : ℝ) :
    ContDiff ℝ ∞ (angularSource c h η) := by
  unfold angularSource transportW
  have hk := dropCoefficient_contDiff c.m_pos
  have hb : ContDiff ℝ ∞ (averagedDrop c) := contDiff_scalarLinearSolution contDiff_const hk 0 4
  exact (((slope_contDiff _ _).neg.mul
    (contDiff_const.sub (contDiff_const.mul hb))).sub
    (contDiff_const.mul (contDiff_const.sub
      ((contDiff_const.mul hk).mul contDiff_const)))).add
    (((contDiff_const.add (contDiff_const.mul hk)).mul contDiff_const).mul contDiff_const)

/-- The angular lag solves `Q_s' = S_q - (1 + l) Q_s`. -/
theorem angularLag_hasDerivAt (c : Parameters) (h η y : ℝ) :
    HasDerivAt (angularLag c h η)
      (angularSource c h η y - angularRate c y * angularLag c h η y) y :=
  hasDerivAt_scalarLinearSolution (angularRate_contDiff c).continuous
    (angularSource_contDiff c h η).continuous 0 (idealAngularLag h η) y

/-- On the ideal past the angular source is the ideal source. -/
theorem angularSource_ideal (c : Parameters) (h η : ℝ) {y : ℝ} (hy : y ≤ 0) :
    angularSource c h η y = idealAngularSource h η := by
  simp only [angularSource, transportW, slope_ideal c.dropLength_pos.le hy,
    averagedDrop_early c (show y ≤ 1 by linarith),
    dropCoefficient_early c.m (show y ≤ 1 by linarith), idealAngularSource]
  ring

/-- For `h ≤ 1/100` and `|η| ≤ 1`, `49/50 ≤ L ≤ 1`. -/
theorem natural_L_bounds {h η : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100) (hη : |η| ≤ 1) :
    49 / 50 ≤ L h η ∧ L h η ≤ 1 := by
  have hs := (sq_le_one_iff_abs_le_one _).mpr hη
  unfold L
  constructor <;> nlinarith [mul_nonneg hh (sq_nonneg η),
    mul_nonneg hh (sub_nonneg.mpr hs)]

/-- The ideal incoming angular lag is at least `1`. -/
theorem idealAngularLag_lower {h η : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100)
    (hη : |η| ≤ 1) : 1 ≤ idealAngularLag h η := by
  have hL := (natural_L_bounds hh hh1 hη).1
  have hJ := (eta_shapeGradient_bounds hη).1
  have hpos : 0 ≤ (D h + 4 * d η) * (η * shapeGradient η) := by
    have hd : 0 ≤ d η := by unfold d; linarith [(sq_le_one_iff_abs_le_one _).mpr hη]
    have hD : 0 ≤ D h := by unfold D; linarith
    exact mul_nonneg (by positivity) (le_trans (sq_nonneg η) hJ)
  unfold idealAngularLag idealAngularSource
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8 / 5)).mpr
  nlinarith [mul_nonneg hh (sq_nonneg η)]

/-- The angular rate lies in `[9/10, 8/5]`. -/
theorem angularRate_bounds (c : Parameters) (y : ℝ) :
    9 / 10 ≤ angularRate c y ∧ angularRate c y ≤ 8 / 5 := by
  unfold angularRate
  have hb := OutgoingPulseBounds.slope_bounds c y
  constructor <;> linarith [c.lam_lt]

/-- The slope is nonnegative up to the end of the drop. -/
theorem slope_nonneg_before_dropEnd (c : Parameters) {y : ℝ}
    (hy : y ≤ c.dropLength + 1) : 0 ≤ slope c.dropLength c.lam y := by
  simp only [OutgoingSchedule.slope, sigma_zero (show y - (c.dropLength + 1) ≤ 0 by linarith),
    mul_zero, sub_zero]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (sigma_le_one y))

/-- The slope is nonpositive after the first ramp. -/
theorem slope_nonpos_after_first_ramp (c : Parameters) {y : ℝ}
    (hy : 1 ≤ y) : slope c.dropLength c.lam y ≤ 0 := by
  simp only [OutgoingSchedule.slope, sigma_one hy, sub_self, mul_zero, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg c.lam_pos.le (sigma_nonneg _))

/-- The transport field lies in `[-3, 1]`. -/
theorem transportW_bounds (c : Parameters) {h y η : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100)
    (hη : |η| ≤ 1) : -3 ≤ transportW c h y η ∧ transportW c h y η ≤ 1 := by
  have hL := natural_L_bounds hh hh1 hη
  have hk : 0 ≤ averagedDrop c y ∧ averagedDrop c y ≤ 4 := by
    rcases le_or_gt 0 y with hy | hy
    · exact averagedDrop_bounds c hy
    · rw [averagedDrop_early c (by linarith)]; norm_num
  unfold transportW
  constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ L h η) hk.1,
    mul_le_mul hL.2 hk.2 hk.1 (by norm_num : (0 : ℝ) ≤ 1)]

/-- On the second ramp the transport field is at least `1/2`. -/
theorem transportW_second_ramp (c : Parameters) {h y η : ℝ} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : c.dropLength + 1 ≤ y) (hη : |η| ≤ 1) :
    1 / 2 ≤ transportW c h y η := by
  have hL := (natural_L_bounds hh hh1 hη).2
  have hk0 := (averagedDrop_bounds c (y := y) (by linarith [c.dropLength_pos])).1
  have hk := averagedDrop_small_on_second_ramp c hy
  unfold transportW
  nlinarith [mul_le_mul_of_nonneg_right hL hk0]

/-- The angular source is at least `(49/100) η² - h`. -/
private theorem angularSource_lower (c : Parameters) {h η y : ℝ} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hη : |η| ≤ 1) :
    (49 / 100) * η ^ 2 - h ≤ angularSource c h η y := by
  have hlW : 0 ≤ -slope c.dropLength c.lam y * transportW c h y η := by
    by_cases hy1 : y ≤ 1
    · have hW : transportW c h y η ≤ 0 := by
        rw [transportW, averagedDrop_early c hy1]
        linarith [(natural_L_bounds hh hh1 hη).1]
      have hl := slope_nonneg_before_dropEnd c (hy1.trans (by linarith [c.dropLength_pos]))
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl) hW
    · by_cases hy2 : y ≤ c.dropLength + 1
      · rw [slope_drop (by linarith) hy2, neg_zero, zero_mul]
      · exact mul_nonneg (neg_nonneg.mpr (slope_nonpos_after_first_ramp c (by linarith)))
          (by linarith [transportW_second_ramp c hh hh1 (le_of_not_ge hy2) hη])
  have hk := dropCoefficient_bounds c.m y
  have hd : 0 ≤ d η := by unfold d; linarith [(sq_le_one_iff_abs_le_one _).mpr hη]
  have hJ := (eta_shapeGradient_bounds hη).1
  have hD : 49 / 100 ≤ D h := by unfold D; linarith
  have hDJ : (49 / 100) * η ^ 2 ≤ (D h + d η * dropCoefficient c.m y) * (η * shapeGradient η) :=
    mul_le_mul (by nlinarith [mul_nonneg hd hk.1]) hJ (sq_nonneg η)
      (by nlinarith [mul_nonneg hd hk.1])
  unfold angularSource
  nlinarith [mul_nonneg hh (mul_nonneg hk.1 (sq_nonneg η))]

/-- On the ideal past the angular lag is the ideal lag. -/
theorem angularLag_ideal (c : Parameters) (h η : ℝ) {y : ℝ} (hy : y ≤ 0) :
    angularLag c h η y = idealAngularLag h η := by
  apply linearLag_constant (angularRate_contDiff c).continuous
  intro t ht
  have ht0 : t ≤ 0 := ht.2.trans (max_le le_rfl hy)
  rw [angularSource_ideal c h η ht0]
  simp only [angularRate, slope_ideal c.dropLength_pos.le ht0, idealAngularLag]
  ring

/-- Barrier for linear lags: a source above `r β` keeps the lag above `β + κ e^{-R}`. -/
theorem linearLag_lower_barrier {r b : ℝ → ℝ} (hr : Continuous r) (hb : Continuous b)
    {q₀ β κ y : ℝ} (hy : 0 ≤ y) (hq : β + κ ≤ q₀)
    (hsource : ∀ t ∈ Icc (0 : ℝ) y, r t * β ≤ b t) :
    β + κ * Real.exp (-primitive r y) ≤ linearLag r b q₀ y :=
  scalarLinearSolution_lower_barrier hr hb hy hq (fun t ht ↦ hsource t (Ico_subset_Icc_self ht))
    y ⟨hy, le_rfl⟩

/-- The primitive of the slope on `[0, y]` is at most `3/5`. -/
private theorem slope_integral_upper (c : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    primitive (slope c.dropLength c.lam) y ≤ 3 / 5 := by
  have hc := (slope_contDiff c.dropLength c.lam).continuous
  have hlocal : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (∫ t in (0 : ℝ)..z, slope c.dropLength c.lam t) ≤ 3 / 5 := by
    intro z hz hz1
    have hi := intervalIntegral.integral_mono_on (μ := volume) hz
      (hc.intervalIntegrable 0 z) (continuous_const.intervalIntegrable 0 z)
      (fun t _ ↦ (OutgoingPulseBounds.slope_bounds c t).2)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    linarith
  by_cases hy1 : y ≤ 1
  · exact hlocal y hy hy1
  · have h1y : 1 ≤ y := le_of_not_ge hy1
    have hi := intervalIntegral.integral_mono_on (μ := volume) h1y
      (hc.intervalIntegrable 1 y) (continuous_const.intervalIntegrable 1 y)
      (fun t ht ↦ slope_nonpos_after_first_ramp c ht.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hi
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 y)
    have h0 := hlocal 1 (by norm_num) le_rfl
    change (∫ t in (0 : ℝ)..y, slope c.dropLength c.lam t) ≤ 3 / 5
    linarith

/-- The primitive of the angular rate, `y` plus the primitive of the slope, is at most `y + 3/5`. -/
private theorem angularRate_primitive_upper (c : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    primitive (angularRate c) y ≤ y + 3 / 5 := by
  have hs := slope_integral_upper c hy
  unfold primitive angularRate at *
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 y)
    ((slope_contDiff c.dropLength c.lam).continuous.intervalIntegrable 0 y)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  linarith

/-- The angular lag is at least `η²/4 - 2h + e^{-(y + 3/5)}/2`. -/
private theorem angularLag_barrier (c : Parameters) {h η y : ℝ} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hη : |η| ≤ 1) :
    η ^ 2 / 4 - 2 * h + (1 / 2) * Real.exp (-(y + 3 / 5)) ≤ angularLag c h η y := by
  have hinit : η ^ 2 / 4 - 2 * h + (1 / 2 : ℝ) ≤ idealAngularLag h η := by
    have hq := idealAngularLag_lower hh hh1 hη
    have hs := (sq_le_one_iff_abs_le_one _).mpr hη
    linarith
  have hq := linearLag_lower_barrier (angularRate_contDiff c).continuous
    (angularSource_contDiff c h η).continuous hy hinit fun t _ ↦ by
      have hr := angularRate_bounds c t
      have hs := angularSource_lower c hh hh1 hη (y := t)
      have h₁ := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg η)
      have h₂ := mul_le_mul_of_nonneg_right hr.1 hh
      nlinarith [sq_nonneg η]
  have he := Real.exp_le_exp.mpr (neg_le_neg (angularRate_primitive_upper c hy))
  exact (by linarith : η ^ 2 / 4 - 2 * h + (1 / 2) * Real.exp (-(y + 3 / 5)) ≤
    η ^ 2 / 4 - 2 * h + (1 / 2) * Real.exp (-primitive (angularRate c) y)).trans hq

/-- The absolute floor `e^{-3/5}/4` of the angular lag. -/
noncomputable def coneFloor : ℝ := Real.exp (-(3 / 5 : ℝ)) / 4

/-- The floor is positive. -/
theorem coneFloor_pos : 0 < coneFloor := div_pos (Real.exp_pos _) (by norm_num)

/-- The floor is at most `1/4`. -/
private theorem coneFloor_le_quarter : coneFloor ≤ 1 / 4 := by cas

/-- The angular lag is at least `coneFloor · (η² + e^{-y})` up to `T` when `h ≤ e^{-(T+3/5)}/8`. The
constant is uniform in `P, λ, h, m`. -/
theorem angularLag_lower (c : Parameters) {h η y T : ℝ} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hyT : y ≤ T) (hη : |η| ≤ 1)
    (hhT : h ≤ Real.exp (-(T + 3 / 5)) / 8) :
    coneFloor * (η ^ 2 + Real.exp (-y)) ≤ angularLag c h η y := by
  have hq := angularLag_barrier c hh hh1 hy hη
  have hT : Real.exp (-(T + 3 / 5)) ≤ Real.exp (-(y + 3 / 5)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (-(y + 3 / 5)) = Real.exp (-(3 / 5 : ℝ)) * Real.exp (-y) := by cas
  have hηc := mul_le_mul_of_nonneg_right coneFloor_le_quarter (sq_nonneg η)
  rw [he] at hq hT
  unfold coneFloor at hηc ⊢
  nlinarith

/-- Under the same smallness of `h` the angular lag is positive. -/
theorem angularLag_pos (c : Parameters) {h η y T : ℝ} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hyT : y ≤ T) (hη : |η| ≤ 1)
    (hhT : h ≤ Real.exp (-(T + 3 / 5)) / 8) : 0 < angularLag c h η y :=
  (mul_pos coneFloor_pos (add_pos_of_nonneg_of_pos (sq_nonneg η) (Real.exp_pos _))).trans_le
    (angularLag_lower c hh hh1 hy hyT hη hhT)

/-! ## The angular-energy history -/

/-- The squared radial amplitude of the scheduled angular field. -/
@[expose] noncomputable def clockEnergy (c : Parameters) (y : ℝ) : ℝ :=
  radialAmplitude c.P c.dropLength c.lam y ^ 2

/-- `e^y` times the squared radial amplitude. -/
noncomputable def weightedClockEnergy (c : Parameters) (y : ℝ) : ℝ :=
  Real.exp y * clockEnergy c y

/-- History average of the squared amplitude; the incoming value integrates the ideal past to
`(5/6) P²`. -/
@[expose] noncomputable def averagedClockEnergy (c : Parameters) : ℝ → ℝ :=
  historyAverage (clockEnergy c) ((5 / 6) * c.P ^ 2)

/-- The averaged angular energy `f(η)²` times the averaged squared amplitude. -/
@[expose] noncomputable def averagedEnergy (c : Parameters) (y η : ℝ) : ℝ :=
  shape η ^ 2 * averagedClockEnergy c y

/-- The squared amplitude is smooth. -/
theorem clockEnergy_contDiff (c : Parameters) : ContDiff ℝ ∞ (clockEnergy c) :=
  (radialAmplitude_contDiff _ _ _).pow 2

/-- The squared amplitude is positive. -/
private theorem clockEnergy_pos (c : Parameters) (y : ℝ) : 0 < clockEnergy c y :=
  sq_pos_of_pos (mul_pos c.P_pos (Real.exp_pos _))

/-- At `y = 0` the squared amplitude is `P²`. -/
private theorem clockEnergy_initial (c : Parameters) : clockEnergy c 0 = c.P ^ 2 := by
  simp [clockEnergy, radialAmplitude, logAmplitude, primitive]

/-- The weighted squared amplitude solves `F' = 2 l F`, so it is monotone up to the end of the drop.
-/
private theorem weightedClockEnergy_monotone (c : Parameters) :
    MonotoneOn (weightedClockEnergy c) (Iic (c.dropLength + 1)) := by
  have hd (y : ℝ) : HasDerivAt (weightedClockEnergy c)
      (2 * slope c.dropLength c.lam y * weightedClockEnergy c y) y := by
    convert! (Real.hasDerivAt_exp y).mul
      ((radialAmplitude_hasDerivAt c.P c.dropLength c.lam y).pow 2) using 1
    simp only [weightedClockEnergy, clockEnergy, Pi.pow_apply]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
    ((Real.continuous_exp.fun_mul (clockEnergy_contDiff c).continuous).continuousOn)
    (fun y _ ↦ (hd y).hasDerivWithinAt)
  intro y hy
  have hy' : y ∈ Iic (c.dropLength + 1) := interior_subset hy
  have hs := slope_nonneg_before_dropEnd c hy'
  exact mul_nonneg (mul_nonneg (by norm_num) hs)
    (mul_nonneg (Real.exp_pos y).le (clockEnergy_pos c y).le)

/-- Up to the end of the drop the squared amplitude is at least `P² e^{-y}`. -/
private theorem clockEnergy_lower (c : Parameters) {y : ℝ} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) : c.P ^ 2 * Real.exp (-y) ≤ clockEnergy c y := by
  have hm := weightedClockEnergy_monotone c
    (show (0 : ℝ) ≤ c.dropLength + 1 by linarith [c.dropLength_pos]) hy' hy
  simp only [weightedClockEnergy, Real.exp_zero, one_mul, clockEnergy_initial] at hm
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
  linarith

/-- The averaged squared amplitude is nonnegative on `y ≥ 0`. -/
theorem averagedClockEnergy_nonneg (c : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ averagedClockEnergy c y :=
  historyAverage_nonneg (by positivity) hy (fun t _ ↦ (clockEnergy_pos c t).le)

/-- Up to the end of the drop the averaged squared amplitude is at most `(y + 5/6)` times the
squared amplitude. -/
private theorem averagedClockEnergy_upper (c : Parameters) {y : ℝ} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) :
    averagedClockEnergy c y ≤ (y + 5 / 6) * clockEnergy c y := by
  have hw := weightedClockEnergy_monotone c
  have hzero := hw (show (0 : ℝ) ≤ c.dropLength + 1 by linarith [c.dropLength_pos]) hy' hy
  simp only [weightedClockEnergy, Real.exp_zero, one_mul, clockEnergy_initial] at hzero
  have hi := intervalIntegral.integral_mono_on (μ := volume) hy
    ((Real.continuous_exp.fun_mul (clockEnergy_contDiff c).continuous).intervalIntegrable 0 y)
    (continuous_const.intervalIntegrable 0 y)
    (fun t ht ↦ hw (ht.2.trans hy') hy' ht.2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, weightedClockEnergy] at hi
  rw [averagedClockEnergy, historyAverage_formula]
  calc
    _ ≤ Real.exp (-y) * ((5 / 6) * (Real.exp y * clockEnergy c y) +
        y * (Real.exp y * clockEnergy c y)) := by gcongr
    _ = _ := by cas

/-- The same bound for the averaged angular energy against `E²`. -/
private theorem averagedEnergy_upper (c : Parameters) {y : ℝ} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) (η : ℝ) :
    averagedEnergy c y η ≤ (y + 5 / 6) * angular c.P c.dropLength c.lam (y, η) ^ 2 := by
  have hb := mul_le_mul_of_nonneg_left (averagedClockEnergy_upper c hy hy') (sq_nonneg (shape η))
  simpa only [averagedEnergy, angular, clockEnergy, mul_pow, mul_comm, mul_left_comm, mul_assoc]
      using hb

/-- Up to the end of the drop `E² ≥ (P²/4) e^{-y}` for `|η| ≤ 1`. -/
theorem angular_square_lower (c : Parameters) {y η : ℝ} (hy : 0 ≤ y)
    (hy' : y ≤ c.dropLength + 1) (hη : |η| ≤ 1) :
    (c.P ^ 2 / 4) * Real.exp (-y) ≤ angular c.P c.dropLength c.lam (y, η) ^ 2 := by
  have hs : (1 / 2 : ℝ) ≤ shape η := by
    unfold shape
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + η ^ 2)).mpr
    linarith [(sq_le_one_iff_abs_le_one _).mpr hη]
  have hss : (1 / 4 : ℝ) ≤ shape η ^ 2 := by nlinarith [shape_pos η]
  have hm := mul_le_mul (clockEnergy_lower c hy hy') hss (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (clockEnergy_pos c y).le
  simpa only [angular, clockEnergy, mul_pow, div_eq_mul_inv, one_mul, mul_comm, mul_left_comm,
      mul_assoc] using hm

/-! ## Pressure and the axial lag with the full ideal incoming history -/

/-- The clock factor `(5/2) P² + (1/2) ∫_0^y E_*²` of the pressure, `E_*` the radial amplitude. -/
@[expose] noncomputable def pressureClock (c : Parameters) (y : ℝ) : ℝ :=
  (5 / 2) * c.P ^ 2 + (1 / 2) * primitive (clockEnergy c) y

/-- The pressure `Π` before the core endpoint: the axis pressure plus `f(η)²` times the clock
factor. -/
@[expose] noncomputable def entrancePressure (v : TailData) (y η : ℝ) : ℝ :=
  SchedulePressure.axisPressure v η + shape η ^ 2 * pressureClock v.core y

/-- The `η` derivative of `entrancePressure`. -/
@[expose] noncomputable def pressureGradient (v : TailData) (y η : ℝ) : ℝ :=
  deriv (SchedulePressure.axisPressure v) η -
    2 * shapeGradient η * shape η ^ 2 * pressureClock v.core y

/-- `f'(η) = -shapeGradient η · f(η)`. -/
theorem shape_hasDerivAt (η : ℝ) :
    HasDerivAt shape (-shapeGradient η * shape η) η := by
  unfold shape shapeGradient
  cas

/-- `(f²)' = -2 shapeGradient · f²`. -/
private theorem shapeSquare_hasDerivAt (η : ℝ) :
    HasDerivAt (fun t ↦ shape t ^ 2) (-2 * shapeGradient η * shape η ^ 2) η := by
  convert! (shape_hasDerivAt η).pow 2 using 1
  ring

/-- `∂_η` of the entrance pressure is `pressureGradient`. -/
private theorem entrancePressure_hasDerivAt_eta (v : TailData) (y η : ℝ) :
    HasDerivAt (entrancePressure v y) (pressureGradient v y η) η := by
  have hp := ((SchedulePressure.axisPressure_contDiff v).differentiable (by simp) η).hasDerivAt
  convert! hp.add ((shapeSquare_hasDerivAt η).mul_const (pressureClock v.core y)) using 1
  unfold pressureGradient
  ring

/-- `∂_η` of the averaged angular energy. -/
private theorem averagedEnergy_hasDerivAt_eta (c : Parameters) (y η : ℝ) :
    HasDerivAt (averagedEnergy c y) (-2 * shapeGradient η * averagedEnergy c y η) η := by
  convert! (shapeSquare_hasDerivAt η).mul_const (averagedClockEnergy c y) using 1
  unfold averagedEnergy
  ring

/-- The part of the axial lag coming from the mass and squared-axial histories. -/
noncomputable def geometricAxialLag (c : Parameters) (h y η : ℝ) : ℝ :=
  -transportW c h y η * dropCoefficient c.m y * η +
    (4 * h * η ^ 3 - 2 * d η * η) * averagedDropSquare c y

/-- The pressure and angular-energy part of the integrated axial lag. -/
@[expose] noncomputable def pressureAxialLag (v : TailData) (y η : ℝ) : ℝ :=
  -(2 * v.h * η + d η * shapeGradient η) * averagedEnergy v.core y η +
    4 * A v.h * η * entrancePressure v y η - d η * pressureGradient v y η

/-- The axial lag `N_s` before the pulse, the sum of its two parts. -/
@[expose] noncomputable def axialLag (v : TailData) (y η : ℝ) : ℝ :=
  geometricAxialLag v.core v.h y η + pressureAxialLag v y η

/-- The source of the geometric part of the axial lag. -/
@[expose] noncomputable def geometricAxialSource (c : Parameters) (h y η : ℝ) : ℝ :=
  -transportW c h y η * deriv (dropCoefficient c.m) y * η -
    A h * (1 - 2 * dropCoefficient c.m y * η ^ 2) * (dropCoefficient c.m y * η) -
      (D h + d η * dropCoefficient c.m y) * η * dropCoefficient c.m y

/-- The source of the pressure part of the axial lag. -/
@[expose] noncomputable def pressureAxialSource (v : TailData) (y η : ℝ) : ℝ :=
  -d η * pressureGradient v y η + 4 * A v.h * η * entrancePressure v y η +
    η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2

/-- The source `S_n` of the axial lag. -/
@[expose] noncomputable def axialSource (v : TailData) (y η : ℝ) : ℝ :=
  geometricAxialSource v.core v.h y η + pressureAxialSource v y η

/-- The axial lag solves `N_s' = S_n - N_s`: the averages solve `A' = b - A`, the clock factor of
the pressure has derivative `E_*²/2`, and the two parts of `N_s` inherit the equation. -/
theorem axialLag_hasDerivAt (v : TailData) (y η : ℝ) :
    HasDerivAt (fun t ↦ axialLag v t η) (axialSource v y η - axialLag v y η) y := by
  have hk := ((dropCoefficient_contDiff v.core.m_pos).differentiable (by simp) y).hasDerivAt
  have hU : HasDerivAt (averagedDrop v.core)
      (dropCoefficient v.core.m y - averagedDrop v.core y) y :=
    historyAverage_hasDerivAt (dropCoefficient_contDiff v.core.m_pos).continuous 4 y
  have hU2 : HasDerivAt (averagedDropSquare v.core)
      (dropCoefficient v.core.m y ^ 2 - averagedDropSquare v.core y) y :=
    historyAverage_hasDerivAt ((dropCoefficient_contDiff v.core.m_pos).pow 2).continuous 16 y
  have hW : HasDerivAt (fun t ↦ transportW v.core v.h t η)
      (-L v.h η * (dropCoefficient v.core.m y - averagedDrop v.core y)) y := by
    convert! (hU.const_mul (L v.h η)).const_sub 1 using 1
    ring
  have hg : HasDerivAt (fun t ↦ geometricAxialLag v.core v.h t η)
      (geometricAxialSource v.core v.h y η - geometricAxialLag v.core v.h y η) y := by
    convert! (((hW.fun_neg.fun_mul hk).mul_const η).fun_add
      (hU2.const_mul (4 * v.h * η ^ 3 - 2 * d η * η))) using 1
    unfold geometricAxialSource geometricAxialLag transportW A D L d
    ring
  have hC : HasDerivAt (pressureClock v.core) ((1 / 2) * clockEnergy v.core y) y :=
    ((hasDerivAt_primitive (clockEnergy_contDiff v.core).continuous y).const_mul (1 /
        2)).const_add _
  have hE : HasDerivAt (fun t ↦ averagedEnergy v.core t η)
      (angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 - averagedEnergy v.core y η) y := by
    convert! (historyAverage_hasDerivAt (clockEnergy_contDiff v.core).continuous
      ((5 / 6) * v.core.P ^ 2) y).const_mul (shape η ^ 2) using 1
    unfold averagedEnergy averagedClockEnergy angular clockEnergy
    ring
  have hPi : HasDerivAt (fun t ↦ entrancePressure v t η)
      ((1 / 2) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) y := by
    convert! (hC.const_mul (shape η ^ 2)).const_add (SchedulePressure.axisPressure v η) using 1
    unfold angular clockEnergy
    ring
  have hG : HasDerivAt (fun t ↦ pressureGradient v t η)
      (-shapeGradient η * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) y := by
    convert! (hC.const_mul (2 * shapeGradient η * shape η ^ 2)).const_sub
      (deriv (SchedulePressure.axisPressure v) η) using 1
    unfold angular clockEnergy
    ring
  have hp : HasDerivAt (fun t ↦ pressureAxialLag v t η)
      (pressureAxialSource v y η - pressureAxialLag v y η) y := by
    convert! ((hE.const_mul (-(2 * v.h * η + d η * shapeGradient η))).add
      (hPi.const_mul (4 * A v.h * η))).sub (hG.const_mul (d η)) using 1
    unfold pressureAxialSource pressureAxialLag A
    ring
  convert! hg.add hp using 1
  unfold axialSource axialLag
  ring

/-- Normalized energy history `S/X`, including both ideal-prefix integrals. -/
@[expose] noncomputable def normalizedEnergyHistory (c : Parameters) (y η : ℝ) : ℝ :=
  η ^ 2 * averagedDropSquare c y - (1 / 2) * averagedEnergy c y η

/-- `∂_η` of the normalized energy history. -/
theorem normalizedEnergyHistory_hasDerivAt_eta (c : Parameters) (y η : ℝ) :
    HasDerivAt (normalizedEnergyHistory c y)
      (2 * η * averagedDropSquare c y + shapeGradient η * averagedEnergy c y η) η := by
  convert! (((hasDerivAt_id η).pow 2).mul_const (averagedDropSquare c y)).sub
    ((averagedEnergy_hasDerivAt_eta c y η).const_mul (1 / 2)) using 1
  simp only [id_eq]
  ring

/-- The axial lag is the integrated-history formula (4.16) for `N_s`. The linear mass-history term
`D(M - η M_η)/X` vanishes for `U = k(y) η`. -/
theorem axialLag_integrated_history (v : TailData) (y η : ℝ) :
    axialLag v y η = -transportW v.core v.h y η * (dropCoefficient v.core.m y * η) +
      4 * v.h * η * normalizedEnergyHistory v.core y η -
        d η * deriv (normalizedEnergyHistory v.core y) η +
          4 * A v.h * η * entrancePressure v y η -
            d η * deriv (entrancePressure v y) η := by
  rw [(normalizedEnergyHistory_hasDerivAt_eta v.core y η).deriv,
    (entrancePressure_hasDerivAt_eta v y η).deriv]
  unfold axialLag geometricAxialLag pressureAxialLag normalizedEnergyHistory
  ring

/-- The constant `10 C_env` bounding the pressure and its `η` derivatives by `E²`. -/
@[expose] noncomputable def pressureBound : ℝ := 10 * FuturePressureBounds.envelopeConstant

/-- The pressure constant is positive. -/
theorem pressureBound_pos : 0 < pressureBound :=
  mul_pos (by norm_num) FuturePressureBounds.envelopeConstant_pos

/-- Up to the core endpoint the entrance pressure is the future pressure integral, so it, its
gradient and its second `η` derivative are bounded by `pressureBound · E²`. -/
theorem entrancePressure_bounds (v : TailData) {y η : ℝ} (hy : 0 ≤ y)
    (hyend : y ≤ v.core.endpoint) (hη : |η| ≤ 1) :
    |entrancePressure v y η| ≤
        pressureBound * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 ∧
    |pressureGradient v y η| ≤
        pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 ∧
    |deriv (pressureGradient v y) η| ≤
        pressureBound * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  have hPi : entrancePressure v y = FuturePressureBounds.futurePressure v y :=
    funext fun η ↦ (FuturePressureBounds.futurePressure_eq_radial_history v hy hyend η).symm
  have hG : pressureGradient v y = deriv (FuturePressureBounds.futurePressure v y) :=
      funext fun η ↦ by
    rw [← hPi]
    exact (entrancePressure_hasDerivAt_eta v y η).deriv.symm
  rw [hG, hPi]
  have hb := FuturePressureBounds.uniform_pressure_bounds v hy hη
  rw [finalAngular_before v η hyend] at hb
  have hC := FuturePressureBounds.envelopeConstant_pos
  unfold pressureBound
  refine ⟨hb.1.trans ?_, hb.2.1.trans ?_, hb.2.2⟩
  · gcongr
    linarith
  · gcongr
    linarith

/-- `|geometricAxialLag| ≤ 64 |η|`. -/
theorem geometricAxialLag_bound (c : Parameters) {h y η : ℝ} (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hy : 0 ≤ y) (hη : |η| ≤ 1) :
    |geometricAxialLag c h y η| ≤ 64 * |η| := by
  have hk := dropCoefficient_bounds c.m y
  have hK := averagedDropSquare_bounds c hy
  have hW : |transportW c h y η| ≤ 3 := by
    exact abs_le.mpr
        (transportW_bounds c hh hh1 hη (y := y) |>.imp_right (fun h ↦ h.trans (by norm_num)))
  have hsq := (sq_le_one_iff_abs_le_one _).mpr hη
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by unfold d; constructor <;> nlinarith [sq_nonneg η]
  have hc : |4 * h * η ^ 2 - 2 * d η| ≤ 3 := by cega
  have hfirst : |-(transportW c h y η) * dropCoefficient c.m y * η| ≤ 12 * |η| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hk.1]
    have hm := mul_le_mul hW hk.2 hk.1 (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg η)]
  have hsecond : |(4 * h * η ^ 3 - 2 * d η * η) * averagedDropSquare c y| ≤ 48 * |η| := by
    have he : 4 * h * η ^ 3 - 2 * d η * η = (4 * h * η ^ 2 - 2 * d η) * η := by ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg hK.1]
    calc
      _ ≤ (3 * |η|) * 16 := mul_le_mul
        (mul_le_mul_of_nonneg_right hc (abs_nonneg η)) hK.2 hK.1 (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by grind)

/-- `|2hη + d(η) shapeGradient η| ≤ 3|η|`. -/
theorem pressure_coefficient_bound {h η : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 100)
    (hη : |η| ≤ 1) : |2 * h * η + d η * shapeGradient η| ≤ 3 * |η| := by
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> nlinarith [(sq_le_one_iff_abs_le_one _).mpr hη, sq_nonneg η]
  calc
    _ ≤ |2 * h * η| + |d η * shapeGradient η| := abs_add_le _ _
    _ = 2 * h * |η| + d η * |shapeGradient η| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hh, abs_of_nonneg hd.1]
    _ ≤ 2 * h * |η| + 2 * |η| := by
      apply add_le_add_right
      simpa only [one_mul] using
        mul_le_mul hd.2 (abs_shapeGradient_le η) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ _ := by nlinarith [abs_nonneg η, mul_le_mul_of_nonneg_right hh1 (abs_nonneg η)]

/-- The pressure part of the axial lag is at most `(3(y + 1) + 4 pressureBound) |η| E²`. -/
private theorem pressureAxialLag_bound (v : TailData) {y η : ℝ} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hy' : y ≤ v.core.dropLength + 1) (hη : |η| ≤ 1) :
    |pressureAxialLag v y η| ≤ (3 * (y + 1) + 4 * pressureBound) * |η| *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  have hend : y ≤ v.core.endpoint := by
    have h0 := v.core.pulseStart_ge_hold
    have h1 := v.core.pulseLength_pos
    dsimp [Parameters.endpoint, Parameters.holdStart] at *
    linarith
  have hp := entrancePressure_bounds v hy hend hη
  have hd : 0 ≤ d η ∧ d η ≤ 1 := by
    unfold d
    constructor <;> nlinarith [(sq_le_one_iff_abs_le_one _).mpr hη, sq_nonneg η]
  have hA : 0 ≤ 4 * A v.h ∧ 4 * A v.h ≤ 3 := by
    unfold A
    constructor <;> linarith [v.h_pos]
  have hE : 0 ≤ averagedEnergy v.core y η :=
    mul_nonneg (sq_nonneg _) (averagedClockEnergy_nonneg v.core hy)
  have hEb : averagedEnergy v.core y η ≤
      (y + 1) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    exact (averagedEnergy_upper v.core hy hy' η).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hcoef := pressure_coefficient_bound v.h_pos.le hh1 hη
  unfold pressureAxialLag
  calc
    _ ≤ |-(2 * v.h * η + d η * shapeGradient η) * averagedEnergy v.core y η| +
        |4 * A v.h * η * entrancePressure v y η| + |d η * pressureGradient v y η| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |2 * v.h * η + d η * shapeGradient η| * averagedEnergy v.core y η +
        (4 * A v.h * |η|) * |entrancePressure v y η| + d η * |pressureGradient v y η| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hE, abs_of_nonneg hd.1]
      rw [← abs_mul 4 (A v.h), abs_of_nonneg hA.1]
    _ ≤ (3 * |η|) * ((y + 1) * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) +
        (3 * |η|) * (pressureBound * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2) +
        pressureBound * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
      apply add_le_add
      · exact add_le_add (mul_le_mul hcoef hEb hE (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_right hA.2 (abs_nonneg η)) hp.1
            (abs_nonneg _) (by positivity))
      · simpa only [one_mul] using
          mul_le_mul hd.2 hp.2.1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by ring

/-- The constant `259 + 4 pressureBound` in the axial lag bound. -/
noncomputable def axialBound : ℝ := 259 + 4 * pressureBound

/-- The axial constant is positive. -/
theorem axialBound_pos : 0 < axialBound := by unfold axialBound; linarith [pressureBound_pos]

/-- The axial lag is at most `axialBound · |η| (1 + y) E²` up to the end of the drop. The geometric
part is absorbed by choosing the prefix amplitude with `e^{dropLength+1} ≤ P²`. -/
theorem axialLag_drop_bound (v : TailData) {y η : ℝ} (hh1 : v.h ≤ 1 / 100)
    (hy : 0 ≤ y) (hy' : y ≤ v.core.dropLength + 1) (hη : |η| ≤ 1)
    (hP : Real.exp (v.core.dropLength + 1) ≤ v.core.P ^ 2) :
    |axialLag v y η| ≤ axialBound * |η| * (1 + y) *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
  have hEp : (1 / 4 : ℝ) ≤ angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    have hP' : Real.exp y ≤ v.core.P ^ 2 := (Real.exp_le_exp.mpr hy').trans hP
    have hmul := mul_le_mul_of_nonneg_right hP' (Real.exp_pos (-y)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hlow := angular_square_lower v.core hy hy' hη
    nlinarith
  have hg := geometricAxialLag_bound v.core v.h_pos.le hh1 hy hη
  have hp := pressureAxialLag_bound v hh1 hy hy' hη
  have hg' : |geometricAxialLag v.core v.h y η| ≤
      256 * |η| * angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    apply hg.trans
    nlinarith [mul_le_mul_of_nonneg_left hEp (show 0 ≤ 256 * |η| by positivity)]
  unfold axialLag
  apply (abs_add_le _ _).trans
  apply (add_le_add hg' hp).trans
  unfold axialBound
  have hC : 0 ≤ (256 + 4 * pressureBound) * |η| * y *
      angular v.core.P v.core.dropLength v.core.lam (y, η) ^ 2 := by
    have := pressureBound_pos
    positivity
  nlinarith

end NavierStokes.OutgoingEntranceCone
