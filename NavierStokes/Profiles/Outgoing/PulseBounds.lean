/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Schedule.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quantitative bounds for the outgoing axial pulse

Appendix A.3 closes the `M` and `J` moments at the end of the axial pulse with two bump
corrections `c₁β₁ + c₂β₂` and bounds them in (A.14) and (A.15). The profiles and moments here
are those of `OutgoingSchedule` and `LocalizedMomentRepair`. With the wait `60 log(1/λ)` of (A.9)
and `λ ≤ 1/120`, the pulse amplitude is `O(λ^30)` (`pulseAmplitude_small`) and the normalized
prefix moments are `O(λ^29)` (`prefixCoefficient_small`), as in (A.14). The two bumps are
translates of one template `logTemplate` of width `.3` centered at `13/λ - 3` and `13/λ - 1`
(`bump_log_translate`). Normalized at the first center, their moment matrix has inverse
`O(1/λ)`, and the main pulse ends at `11/λ`, so the normalized debts are `O(e^{-1/(2λ)})`.
Absorbing the loss gives the coefficient bound `|c_j| ≤ C e^{-1/(4λ)}(|q| + |Amp|)` of (A.15)
and the same bound for every radial jet of the correction (`affineProfile_jet_bound`). The
derivative of the parameter polynomial is computed by SymLean's `cas` and the scale identities by
`cas`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.3: the bounds (A.14) and (A.15) for the pulse corrections.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open PDE.Analysis (primitive)

namespace NavierStokes.OutgoingPulseBounds

open OutgoingSchedule

/-- The slope schedule satisfies `-λ ≤ l(y) ≤ 3/5`. -/
theorem slope_bounds (c : Parameters) (y : ℝ) :
    -c.lam ≤ slope c.dropLength c.lam y ∧
      slope c.dropLength c.lam y ≤ 3 / 5 := by
  have h0 := sigma_nonneg y
  have h1 := sigma_le_one y
  have h2 := sigma_nonneg (y - (c.dropLength + 1))
  have h3 := sigma_le_one (y - (c.dropLength + 1))
  have ha := mul_nonneg c.lam_pos.le h2
  have hb := mul_nonneg c.lam_pos.le (sub_nonneg.mpr h3)
  dsimp [OutgoingSchedule.slope]
  constructor <;> nlinarith

/-- For `y ≥ 0`, `-y ≤ log A(y) ≤ y` for the logarithmic amplitude. -/
private theorem logAmplitude_bounds (c : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    -y ≤ logAmplitude c.dropLength c.lam y ∧
      logAmplitude c.dropLength c.lam y ≤ y := by
  have hc : Continuous (fun t ↦ slope c.dropLength c.lam t - 1 / 2) :=
    (slope_contDiff _ _).continuous.sub continuous_const
  have hl : ∀ t, (-1 : ℝ) ≤ slope c.dropLength c.lam t - 1 / 2 := by
    intro t
    linarith [(slope_bounds c t).1, c.lam_lt]
  have hu : ∀ t, slope c.dropLength c.lam t - 1 / 2 ≤ (1 : ℝ) := by
    intro t
    linarith [(slope_bounds c t).2]
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) hy
      (continuous_const.intervalIntegrable 0 y) (hc.intervalIntegrable 0 y)
      (fun t _ ↦ hl t)
    simpa [logAmplitude, primitive] using h
  · have h := intervalIntegral.integral_mono_on (μ := volume) hy
      (hc.intervalIntegrable 0 y) (continuous_const.intervalIntegrable 0 y)
      (fun t _ ↦ hu t)
    simpa [logAmplitude, primitive] using h

/-- For `y ≥ 0`, `P e^{-y} ≤ A(y) ≤ P e^y` for the radial amplitude. -/
theorem radialAmplitude_bounds (c : Parameters) {y : ℝ} (hy : 0 ≤ y) :
    c.P * Real.exp (-y) ≤ radialAmplitude c.P c.dropLength c.lam y ∧
      radialAmplitude c.P c.dropLength c.lam y ≤ c.P * Real.exp y := by
  obtain ⟨hl, hu⟩ := logAmplitude_bounds c hy
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) c.P_pos.le,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) c.P_pos.le⟩

/-- The end `e^m` of the axial drop lies before the pulse start. -/
private theorem dropEnd_le_pulseStart (c : Parameters) : Real.exp c.m ≤ c.pulseStart := by
  have h := c.pulseStart_ge_hold
  dsimp [Parameters.holdStart, Parameters.dropLength] at h
  linarith

/-- `0 ≤ prefixM ≤ 4 + 4e^m e^{e^m}`. The drop coefficient vanishes after `e^m`, so the
integral stops there. -/
private theorem prefixM_bounds (c : Parameters) :
    0 ≤ prefixM c ∧ prefixM c ≤ 4 + 4 * Real.exp c.m * Real.exp (Real.exp c.m) := by
  have hc : Continuous (fun y ↦ Real.exp y * dropCoefficient c.m y) :=
    Real.continuous_exp.mul (dropCoefficient_contDiff c.m_pos).continuous
  have hM : prefixM c = 4 + ∫ y in (0 : ℝ)..Real.exp c.m, Real.exp y * dropCoefficient c.m y :=
    congrArg (4 + ·) (integral_stops hc (dropEnd_le_pulseStart c) fun t ht ↦ by
      simp only [dropCoefficient_late c.m_pos ht, mul_zero])
  rw [hM]
  have hpos := intervalIntegral.integral_nonneg (μ := volume) (Real.exp_pos c.m).le
    (fun y _ ↦ mul_nonneg (Real.exp_pos y).le (dropCoefficient_bounds c.m y).1)
  have hup := intervalIntegral.integral_mono_on (μ := volume) (Real.exp_pos c.m).le
    (hc.intervalIntegrable 0 _) (continuous_const.intervalIntegrable 0 _)
    (fun y hy ↦ show Real.exp y * dropCoefficient c.m y ≤
        4 * Real.exp (Real.exp c.m) from by
      calc
        _ ≤ Real.exp (Real.exp c.m) * 4 := mul_le_mul
          (Real.exp_le_exp.mpr hy.2) (dropCoefficient_bounds c.m y).2
          (dropCoefficient_bounds c.m y).1 (Real.exp_pos _).le
        _ = _ := by ring)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hup
  constructor <;> nlinarith

/-- `0 ≤ prefixJ ≤ (5/2)√2 P + 4√2 P e^m e^{3e^m}`, again integrating only up to `e^m`. -/
private theorem prefixJ_bounds (c : Parameters) :
    0 ≤ prefixJ c ∧
      prefixJ c ≤ (5 / 2) * Real.sqrt 2 * c.P +
        4 * Real.sqrt 2 * c.P * Real.exp c.m * Real.exp (3 * Real.exp c.m) := by
  have hc : Continuous (fun y ↦ Real.sqrt 2 * Real.exp (3 * y / 2) *
      radialAmplitude c.P c.dropLength c.lam y * dropCoefficient c.m y) :=
    (((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const 2))).mul
      (radialAmplitude_contDiff _ _ _).continuous).mul
      (dropCoefficient_contDiff c.m_pos).continuous)
  have hJ : prefixJ c = (5 / 2) * Real.sqrt 2 * c.P + ∫ y in (0 : ℝ)..Real.exp c.m,
      Real.sqrt 2 * Real.exp (3 * y / 2) *
        radialAmplitude c.P c.dropLength c.lam y * dropCoefficient c.m y :=
    congrArg (_ + ·) (integral_stops hc (dropEnd_le_pulseStart c) fun t ht ↦ by
      simp only [dropCoefficient_late c.m_pos ht, mul_zero])
  rw [hJ]
  let K := Real.exp c.m
  have hK : 0 < K := Real.exp_pos _
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have he : ∀ y, 0 ≤ radialAmplitude c.P c.dropLength c.lam y :=
    fun y ↦ (mul_pos c.P_pos (Real.exp_pos _)).le
  have hpos := intervalIntegral.integral_nonneg (μ := volume) hK.le
    (fun y _ ↦ mul_nonneg (mul_nonneg (mul_nonneg hs (Real.exp_pos (3 * y / 2)).le)
      (he y)) (dropCoefficient_bounds c.m y).1)
  have hup := intervalIntegral.integral_mono_on (μ := volume) hK.le
    (hc.intervalIntegrable 0 K) (continuous_const.intervalIntegrable 0 K)
    (fun y hy ↦ show Real.sqrt 2 * Real.exp (3 * y / 2) *
        radialAmplitude c.P c.dropLength c.lam y * dropCoefficient c.m y ≤
        4 * Real.sqrt 2 * c.P * Real.exp (3 * K) from by
      have hr := (radialAmplitude_bounds c hy.1).2
      have hE : radialAmplitude c.P c.dropLength c.lam y ≤ c.P * Real.exp K :=
        hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy.2) c.P_pos.le)
      have hpow : Real.exp (3 * y / 2) ≤ Real.exp (2 * K) :=
        Real.exp_le_exp.mpr (by linarith [hy.2])
      calc
        _ ≤ (Real.sqrt 2 * Real.exp (2 * K)) * (c.P * Real.exp K) * 4 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hs) hE
            (he y) (mul_nonneg hs (Real.exp_pos _).le))
            (dropCoefficient_bounds c.m y).2 (dropCoefficient_bounds c.m y).1
            (mul_nonneg (mul_nonneg hs (Real.exp_pos _).le)
              (mul_nonneg c.P_pos.le (Real.exp_pos _).le))
        _ = 4 * Real.sqrt 2 * c.P * (Real.exp (2 * K) * Real.exp K) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 3; ring)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hup
  change 0 ≤ (5 / 2) * Real.sqrt 2 * c.P + _ ∧ _
  constructor
  · have hP := c.P_pos
    exact add_nonneg (by positivity) hpos
  · dsimp [K] at hup
    nlinarith

/-! ## Decay along the explicitly timed shaped wait -/

/-- The weight exponent `βᵢ = sᵢ + 1` in `dy`, that is `1/2 - λ` and `1/2 - 2λ`. -/
noncomputable def beta (c : Parameters) (i : Fin 2) : ℝ := c.exponents i + 1

/-- `0 < βᵢ ≤ 1/2`. -/
private theorem beta_bounds (c : Parameters) (i : Fin 2) :
    0 < beta c i ∧ beta c i ≤ 1 / 2 := by
  fin_cases i <;> norm_num [beta, Parameters.exponents] <;>
    constructor <;> linarith [c.lam_pos, c.lam_lt]

/-- For `λ ≤ 1/120`, `βᵢ ≥ 2/5` and `60βᵢ ≥ 29`. -/
private theorem beta_small_bounds (c : Parameters) (hc : c.lam ≤ 1 / 120) (i : Fin 2) :
    2 / 5 ≤ beta c i ∧ 29 ≤ 60 * beta c i := by
  fin_cases i <;> norm_num [beta, Parameters.exponents] <;> constructor <;> linarith

/-- The radial amplitude at the start of the hold. -/
noncomputable def holdAmplitude (c : Parameters) : ℝ :=
  radialAmplitude c.P c.dropLength c.lam c.holdStart

/-- The pulse amplitude is the hold amplitude times `e^{-(1/2 + λ)T_w}`. -/
private theorem pulseAmplitude_split (c : Parameters) :
    pulseAmplitude c = holdAmplitude c * Real.exp (-(1 / 2 + c.lam) * c.wait) := by
  have h := radialAmplitude_hold (P := c.P) (lam := c.lam) c.dropLength_pos.le
    (show c.dropLength + 2 ≤ c.holdStart from le_rfl) c.pulseStart_ge_hold
  simpa [pulseAmplitude, holdAmplitude, Parameters.pulseStart] using h

/-- The moment scales `e^{y_h}A_h` and `√2 e^{3y_h/2}A_h²` at the start of the hold. -/
noncomputable def holdScale (c : Parameters) (i : Fin 2) : ℝ :=
  if i = 0 then Real.exp c.holdStart * holdAmplitude c
  else Real.sqrt 2 * Real.exp (3 * c.holdStart / 2) * holdAmplitude c ^ 2

/-- Lower bounds `P` and `√2 P² e^{-(e^m + 12)/2}` for the hold scales. -/
noncomputable def scaleFloor (P m : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then P else
    Real.sqrt 2 * P ^ 2 * Real.exp (-(Real.exp m + 12) / 2)

/-- The scale floors are positive. -/
private theorem scaleFloor_pos {P : ℝ} (hP : 0 < P) (m : ℝ) (i : Fin 2) :
    0 < scaleFloor P m i := by cas

/-- The hold scales are at least the scale floors. -/
private theorem holdScale_lower (c : Parameters) (i : Fin 2) :
    scaleFloor c.P c.m i ≤ holdScale c i := by
  have he := (radialAmplitude_bounds c c.holdStart_pos.le).1
  change c.P * Real.exp (-c.holdStart) ≤ holdAmplitude c at he
  fin_cases i
  · norm_num [scaleFloor, holdScale]
    calc
      c.P = Real.exp c.holdStart * (c.P * Real.exp (-c.holdStart)) := by cas
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  · simp only [scaleFloor, holdScale]
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg c.P_pos.le (Real.exp_pos _).le) he 2)
      (mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos (3 * c.holdStart / 2)).le)
    calc
      _ = Real.sqrt 2 * Real.exp (3 * c.holdStart / 2) *
          (c.P * Real.exp (-c.holdStart)) ^ 2 := by
        clear * -
        dsimp [Parameters.holdStart, Parameters.dropLength]
        cas
      _ ≤ _ := hs

/-- The moment scale at the pulse start is the hold scale times `e^{βᵢT_w}`. -/
private theorem momentScale_split (c : Parameters) (i : Fin 2) :
    momentScale c i = holdScale c i * Real.exp (beta c i * c.wait) := by
  rw [momentScale, pulseAmplitude_split]
  fin_cases i <;> norm_num [holdScale, beta, Parameters.exponents, Parameters.pulseStart] <;> cas

/-- `e^{-n log(1/λ)} = λⁿ`. -/
theorem exp_log_inverse_nat {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Real.exp (-(n : ℝ) * Real.log (1 / lam)) = lam ^ n := by
  rw [one_div, Real.log_inv]
  rw [neg_mul_neg, Real.exp_natCast_mul, Real.exp_log hlam]

/-- With `T_w = 60 log(1/λ)` and `λ ≤ 1/120`, `e^{-βᵢT_w} ≤ λ^29`. -/
private theorem wait_decay (c : Parameters) (hwait : c.wait = 60 * Real.log (1 / c.lam))
    (hsmall : c.lam ≤ 1 / 120) (i : Fin 2) :
    Real.exp (-(beta c i * c.wait)) ≤ c.lam ^ 29 := by
  have hlog : 0 ≤ Real.log (1 / c.lam) := Real.log_nonneg (by
    apply (le_div_iff₀ c.lam_pos).mpr
    linarith [c.lam_lt])
  rw [← exp_log_inverse_nat c.lam_pos 29]
  apply Real.exp_le_exp.mpr
  rw [hwait]
  have h := mul_le_mul_of_nonneg_right (beta_small_bounds c hsmall i).2 hlog
  nlinarith

/-- With `T_w = 60 log(1/λ)`, the pulse amplitude is at most `P e^{e^m + 12} λ^30`. -/
theorem pulseAmplitude_small (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) :
    pulseAmplitude c ≤ c.P * Real.exp (Real.exp c.m + 12) * c.lam ^ 30 := by
  rw [pulseAmplitude_split]
  have hhold := (radialAmplitude_bounds c c.holdStart_pos.le).2
  change holdAmplitude c ≤ c.P * Real.exp c.holdStart at hhold
  have hw : 0 ≤ c.wait := by linarith [c.wait_gt]
  have hdec : Real.exp (-(1 / 2 + c.lam) * c.wait) ≤ c.lam ^ 30 := by
    rw [← exp_log_inverse_nat c.lam_pos 30]
    apply Real.exp_le_exp.mpr
    have hprod := mul_nonneg c.lam_pos.le hw
    rw [hwait] at hprod ⊢
    nlinarith
  have h := mul_le_mul hhold hdec (Real.exp_pos _).le
    (mul_nonneg c.P_pos.le (Real.exp_pos _).le)
  convert! h using 1; dsimp [Parameters.holdStart, Parameters.dropLength]; congr 2; ring_nf

/-- The bounds on `prefixM` and `prefixJ`. -/
noncomputable def prefixNumeratorBound (P m : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 4 + 4 * Real.exp m * Real.exp (Real.exp m) else
    (5 / 2) * Real.sqrt 2 * P + 4 * Real.sqrt 2 * P * Real.exp m * Real.exp (3 * Real.exp m)

/-- The prefix numerator bound over the scale floor. -/
noncomputable def prefixBound (P m : ℝ) (i : Fin 2) : ℝ :=
  prefixNumeratorBound P m i / scaleFloor P m i

/-- The prefix numerator bounds are positive. -/
private theorem prefixNumeratorBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) (i : Fin 2) :
    0 < prefixNumeratorBound P m i := by cas

/-- The prefix bounds are positive. -/
theorem prefixBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) (i : Fin 2) :
    0 < prefixBound P m i :=
  div_pos (prefixNumeratorBound_pos hP m i) (scaleFloor_pos hP m i)

/-- The prefix coefficients are nonnegative. -/
private theorem prefixCoefficient_nonneg (c : Parameters) (i : Fin 2) :
    0 ≤ prefixCoefficient c i := by
  apply div_nonneg _ (momentScale_pos c i).le
  split_ifs
  · exact (prefixM_bounds c).1
  · exact (prefixJ_bounds c).1

/-- `prefixCoefficient ≤ prefixBound·e^{-βᵢT_w}`. -/
private theorem prefixCoefficient_decay (c : Parameters) (i : Fin 2) :
    prefixCoefficient c i ≤ prefixBound c.P c.m i * Real.exp (-(beta c i * c.wait)) := by
  have hn : (if i = 0 then prefixM c else prefixJ c) ≤ prefixNumeratorBound c.P c.m i := by
    unfold prefixNumeratorBound
    split_ifs
    · exact (prefixM_bounds c).2
    · exact (prefixJ_bounds c).2
  have hfloor := scaleFloor_pos c.P_pos c.m i
  have hsc : scaleFloor c.P c.m i * Real.exp (beta c i * c.wait) ≤ momentScale c i := by
    rw [momentScale_split]
    exact mul_le_mul_of_nonneg_right (holdScale_lower c i) (Real.exp_pos _).le
  calc
    prefixCoefficient c i ≤ prefixNumeratorBound c.P c.m i / momentScale c i :=
      div_le_div_of_nonneg_right hn (momentScale_pos c i).le
    _ ≤ prefixNumeratorBound c.P c.m i /
        (scaleFloor c.P c.m i * Real.exp (beta c i * c.wait)) :=
      div_le_div_of_nonneg_left (prefixNumeratorBound_pos c.P_pos c.m i).le
        (mul_pos hfloor (Real.exp_pos _)) hsc
    _ = _ := by rw [Real.exp_neg]; unfold prefixBound; field_simp

/-- With `T_w = 60 log(1/λ)` and `λ ≤ 1/120`, `|prefixCoefficient| ≤ prefixBound·λ^29`. -/
theorem prefixCoefficient_small (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam))
    (hsmall : c.lam ≤ 1 / 120) (i : Fin 2) :
    |prefixCoefficient c i| ≤ prefixBound c.P c.m i * c.lam ^ 29 := by
  rw [abs_of_nonneg (prefixCoefficient_nonneg c i)]
  exact (prefixCoefficient_decay c i).trans
    (mul_le_mul_of_nonneg_left (wait_decay c hwait hsmall i)
      (prefixBound_pos c.P_pos c.m i).le)

/-! The mass average is divided by the angular profile, including its
parameter shape. These bounds therefore include the shape's first derivative. -/

/-- The polynomial `η(1 + η²)` carried by the mass prefix. -/
@[expose] noncomputable def parameterPolynomial (eta : ℝ) : ℝ := eta * (1 + eta ^ 2)

/-- On `[-1, 1]`, `|η(1 + η²)| ≤ 2`. -/
theorem parameterPolynomial_bound {eta : ℝ} (heta : |eta| ≤ 1) :
    |parameterPolynomial eta| ≤ 2 := by
  have hs : eta ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one eta).mpr heta
  rw [parameterPolynomial, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + eta ^ 2)]
  nlinarith [abs_nonneg eta]

/-- The derivative of `η(1 + η²)` is `1 + 3η²`. -/
theorem parameterPolynomial_hasDerivAt (eta : ℝ) :
    HasDerivAt parameterPolynomial (1 + 3 * eta ^ 2) eta := by
  unfold parameterPolynomial
  cas

/-- The normalized mass at the pulse start is `prefixCoefficient₀·η(1 + η²)`. -/
theorem normalized_mass_prefix (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    massMoment c amp eta c.pulseStart /
        (Real.exp c.pulseStart * angular c.P c.dropLength c.lam (c.pulseStart, eta)) =
      prefixCoefficient c 0 * parameterPolynomial eta := by
  rw [massMoment_at_pulseStart]
  simp only [angular, shape, prefixCoefficient, momentScale, ↓reduceIte,
    pulseAmplitude, parameterPolynomial]
  have hr : 0 < radialAmplitude c.P c.dropLength c.lam c.pulseStart := pulseAmplitude_pos c
  field_simp

/-! ## The repair bump is one fixed template in log coordinates -/

/-- The lower template radius `e^{-3/20}`. -/
noncomputable def templateLower : ℝ := Real.exp (-(3 / 20 : ℝ))
/-- The upper template radius `e^{3/20}`. -/
noncomputable def templateUpper : ℝ := Real.exp (3 / 20 : ℝ)
/-- The radial template bump on `(e^{-3/20}, e^{3/20})`. -/
noncomputable def radialTemplate : ℝ → ℝ :=
  LocalizedMomentRepair.bump templateLower templateUpper
/-- The template in the logarithmic coordinate. -/
noncomputable def logTemplate (z : ℝ) : ℝ := radialTemplate (Real.exp z)

/-- `templateLower > 0`. -/
private theorem templateLower_pos : 0 < templateLower := Real.exp_pos _
/-- `templateLower < templateUpper`. -/
private theorem templateLower_lt_upper : templateLower < templateUpper := by cas

/-- The radial template is smooth. -/
private theorem radialTemplate_contDiff : ContDiff ℝ ∞ radialTemplate :=
  LocalizedMomentRepair.bump_contDiff _ _

/-- The radial template has compact support. -/
private theorem radialTemplate_hasCompactSupport : HasCompactSupport radialTemplate :=
  LocalizedMomentRepair.bump_hasCompactSupport _ _ templateLower_lt_upper

/-- The radial template is nonnegative. -/
private theorem radialTemplate_nonneg (x : ℝ) : 0 ≤ radialTemplate x :=
  LocalizedMomentRepair.bump_nonneg _ _ _

/-- The radial template vanishes outside `(templateLower, templateUpper)`. -/
private theorem radialTemplate_support (x : ℝ) (hx : radialTemplate x ≠ 0) :
    templateLower < x ∧ x < templateUpper :=
  LocalizedMomentRepair.bump_tsupport_subset_open _ _ templateLower_lt_upper (subset_closure hx)

/-- The log template is smooth. -/
private theorem logTemplate_contDiff : ContDiff ℝ ∞ logTemplate :=
  radialTemplate_contDiff.comp contDiff_id.exp

/-- Every derivative of the log template is bounded. -/
theorem logTemplate_jet_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |iteratedDeriv k logTemplate y| ≤ C :=
  LocalizedMomentRepair.smooth_compact_derivative_bound logTemplate logTemplate_contDiff
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun z hz ↦ by
        have h := radialTemplate_support (Real.exp z) hz
        change Real.exp (-(3 / 20 : ℝ)) < Real.exp z ∧ Real.exp z < Real.exp (3 / 20 : ℝ) at h
        constructor <;> linarith [Real.exp_lt_exp.mp h.1, Real.exp_lt_exp.mp h.2]) k

/-- The repair bump is invariant under a common scaling of its endpoints and argument. -/
private theorem bump_scale {k : ℝ} (hk : k ≠ 0) (l u x : ℝ) :
    LocalizedMomentRepair.bump (k * l) (k * u) (k * x) =
      LocalizedMomentRepair.bump l u x := by
  unfold LocalizedMomentRepair.bump
  congr 1
  calc
    _ = (k * (x - (l + u) / 2)) / (k * ((u - l) / 4)) := by ring
    _ = _ := mul_div_mul_left _ _ hk

/-- The log centers `13/λ - 3` and `13/λ - 1` of the two bumps. -/
noncomputable def center (c : Parameters) (j : Fin 2) : ℝ :=
  c.pulseLength - if j = 0 then 3 else 1

/-- The endpoints of bump `j` are `e^{center j}` times the template endpoints. -/
private theorem endpoint_scale (c : Parameters) (j : Fin 2) :
    c.lower j = Real.exp (center c j) * templateLower ∧
      c.upper j = Real.exp (center c j) * templateUpper := by
  change Real.exp (c.pulseLength - if j = 0 then 63 / 20 else 23 / 20) = _ ∧
    Real.exp (c.pulseLength - if j = 0 then 57 / 20 else 17 / 20) = _
  simp only [templateLower, templateUpper, ← Real.exp_add, Real.exp_eq_exp]
  fin_cases j <;> norm_num [center] <;> constructor <;> ring

/-- In the log coordinate, bump `j` is the template translated to its center. -/
theorem bump_log_translate (c : Parameters) (j : Fin 2) (y : ℝ) :
    LocalizedMomentRepair.bump (c.lower j) (c.upper j) (Real.exp y) =
      logTemplate (y - center c j) := by
  rw [(endpoint_scale c j).1, (endpoint_scale c j).2]
  have he : Real.exp y = Real.exp (center c j) * Real.exp (y - center c j) := by cas
  rw [he, bump_scale (Real.exp_ne_zero _)]
  rfl

/-- The total mass of the radial template. -/
noncomputable def templateMass : ℝ := ∫ x, radialTemplate x
/-- The moment `∫ x^a·template` of the radial template. -/
noncomputable def rowMoment (a : ℝ) : ℝ := ∫ x, x ^ a * radialTemplate x
/-- The lower bound `e^{-1}·templateMass` for the template moments. -/
noncomputable def rowFloor : ℝ := Real.exp (-1) * templateMass

/-- `rowFloor > 0`. -/
private theorem rowFloor_pos : 0 < rowFloor := by
  refine mul_pos (Real.exp_pos _) (integral_pos_of_integrable_nonneg_ne_zero
    radialTemplate_contDiff.continuous
        (radialTemplate_contDiff.continuous.integrable_of_hasCompactSupport
      radialTemplate_hasCompactSupport) radialTemplate_nonneg
          (x := (templateLower + templateUpper) / 2) ?_)
  rw [radialTemplate, LocalizedMomentRepair.bump_at_center]
  norm_num

/-- `x^a·template` is integrable. -/
private theorem rowMoment_integrable (a : ℝ) : Integrable (fun x ↦ x ^ a * radialTemplate x) :=
  LocalizedMomentRepair.integrable_power_mul_bump a _ _ templateLower_pos templateLower_lt_upper

/-- For `-1 ≤ a ≤ 0`, `rowFloor ≤ rowMoment a ≤ e·templateMass`. -/
private theorem rowMoment_bounds {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 0) :
    rowFloor ≤ rowMoment a ∧ rowMoment a ≤ Real.exp 1 * templateMass := by
  have hm : Integrable radialTemplate :=
      radialTemplate_contDiff.continuous.integrable_of_hasCompactSupport
    radialTemplate_hasCompactSupport
  have hp : ∀ x, radialTemplate x ≠ 0 → Real.exp (-1) ≤ x ^ a ∧ x ^ a ≤ Real.exp 1 := by
    intro x hx
    have hs := radialTemplate_support x hx
    have hxpos := templateLower_pos.trans hs.1
    have hl : -(3 / 20 : ℝ) < Real.log x := by
      simpa only [templateLower, Real.log_exp] using Real.log_lt_log templateLower_pos hs.1
    have hu : Real.log x < (3 / 20 : ℝ) := by
      simpa only [templateUpper, Real.log_exp] using Real.log_lt_log hxpos hs.2
    have hab : |a| ≤ 1 := abs_le.mpr ⟨ha, by linarith⟩
    have hlb : |Real.log x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hh : |Real.log x * a| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg (Real.log x)]
    rw [Real.rpow_def_of_pos hxpos]
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hh).1,
      Real.exp_le_exp.mpr (abs_le.mp hh).2⟩
  constructor
  · have h := integral_mono (hm.const_mul (Real.exp (-1))) (rowMoment_integrable a)
      (fun x ↦ show Real.exp (-1) * radialTemplate x ≤ x ^ a * radialTemplate x from by
        by_cases hx : radialTemplate x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_right (hp x hx).1 (radialTemplate_nonneg x))
    simpa only [integral_const_mul, rowFloor, templateMass, rowMoment] using h
  · have h := integral_mono (rowMoment_integrable a) (hm.const_mul (Real.exp 1))
      (fun x ↦ show x ^ a * radialTemplate x ≤ Real.exp 1 * radialTemplate x from by
        by_cases hx : radialTemplate x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_right (hp x hx).2 (radialTemplate_nonneg x))
    simpa only [integral_const_mul, templateMass, rowMoment] using h

/-- Scaling the bump endpoints by `k > 0` multiplies the power moment by `k^{1+a}`. -/
private theorem power_bump_integral_scale (a : ℝ) {k l u : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hlu : l < u) :
    (∫ t : ℝ, t ^ a * LocalizedMomentRepair.bump (k * l) (k * u) t) =
      (k * k ^ a) * ∫ t : ℝ, t ^ a * LocalizedMomentRepair.bump l u t := by
  let g := fun t : ℝ ↦ t ^ a * LocalizedMomentRepair.bump (k * l) (k * u) t
  have hcomp : (fun x ↦ g (k * x)) =
      (fun x : ℝ ↦ k ^ a * (x ^ a * LocalizedMomentRepair.bump l u x)) := by
    funext x
    dsimp [g]
    rw [bump_scale hk.ne']
    by_cases hb : LocalizedMomentRepair.bump l u x = 0
    · simp [hb]
    · have hx := LocalizedMomentRepair.bump_tsupport_subset_open l u hlu (subset_closure hb)
      rw [Real.mul_rpow hk.le (hl.trans hx.1).le]
      ring
  have h := Measure.integral_comp_mul_left g k
  rw [hcomp, integral_const_mul, abs_of_pos (inv_pos.mpr hk), smul_eq_mul] at h
  calc
    _ = k * (k⁻¹ * ∫ t, g t) := by rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
    _ = k * (k ^ a * ∫ t : ℝ, t ^ a * LocalizedMomentRepair.bump l u t) := by rw [← h]
    _ = _ := by ring

/-- The repair matrix entry is `rowMoment(sᵢ)·e^{βᵢ·center j}`. -/
private theorem bump_matrix_entry (c : Parameters) (i j : Fin 2) :
    LocalizedMomentRepair.matrix c.exponents c.lower c.upper i j =
      rowMoment (c.exponents i) * Real.exp (beta c i * center c j) := by
  change (∫ t : ℝ, t ^ c.exponents i * LocalizedMomentRepair.bump (c.lower j) (c.upper j) t) = _
  rw [(endpoint_scale c j).1, (endpoint_scale c j).2,
    power_bump_integral_scale (c.exponents i) (Real.exp_pos _) templateLower_pos
        templateLower_lt_upper]
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  dsimp [rowMoment, radialTemplate, beta]
  rw [mul_comm]
  congr 2
  ring

/-- The moment matrix of the repair bumps, each row normalized at the first center. -/
noncomputable def normalizedMatrix (c : Parameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ Real.exp (-(beta c i * center c 0)) *
    LocalizedMomentRepair.matrix c.exponents c.lower c.upper i j

/-- The normalized entries are `rowMoment(sᵢ)` and `rowMoment(sᵢ)e^{2βᵢ}`. -/
private theorem normalizedMatrix_entry (c : Parameters) (i j : Fin 2) :
    normalizedMatrix c i j = rowMoment (c.exponents i) *
      (if j = 0 then 1 else Real.exp (2 * beta c i)) := by
  rw [normalizedMatrix, bump_matrix_entry]
  calc
    _ = rowMoment (c.exponents i) *
        Real.exp (beta c i * (center c j - center c 0)) := by
      rw [show beta c i * (center c j - center c 0) =
        -(beta c i * center c 0) + beta c i * center c j by ring, Real.exp_add]
      ring
    _ = _ := by fin_cases j <;> norm_num [center, mul_comm]

/-- `rowFloor ≤ rowMoment(sᵢ)`. -/
private theorem rowMoment_lower (c : Parameters) (i : Fin 2) :
    rowFloor ≤ rowMoment (c.exponents i) := by
  apply (rowMoment_bounds ?_ ?_).1
  all_goals fin_cases i <;> norm_num [Parameters.exponents] <;> linarith [c.lam_pos, c.lam_lt]

/-- `1 ≤ e^{2βᵢ} ≤ e`. -/
private theorem separation_exponential_bounds (c : Parameters) (i : Fin 2) :
    1 ≤ Real.exp (2 * beta c i) ∧ Real.exp (2 * beta c i) ≤ Real.exp 1 := by
  constructor
  · exact Real.one_le_exp_iff.mpr (by linarith [(beta_bounds c i).1])
  · exact Real.exp_le_exp.mpr (by linarith [(beta_bounds c i).2])

/-- `e^{2β₀} - e^{2β₁} ≥ 2λ`. -/
private theorem separation_exponential_gap (c : Parameters) :
    2 * c.lam ≤ Real.exp (2 * beta c 0) - Real.exp (2 * beta c 1) := by
  have hid : 2 * beta c 0 = 2 * beta c 1 + 2 * c.lam := by
    norm_num [beta, Parameters.exponents]
    ring
  rw [hid, Real.exp_add]
  have he := Real.add_one_le_exp (2 * c.lam)
  have hb := (separation_exponential_bounds c 1).1
  nlinarith [mul_nonneg (by linarith : 0 ≤ Real.exp (2 * beta c 1) - 1)
    (by linarith [c.lam_pos] : 0 ≤ Real.exp (2 * c.lam) - 1)]

/-- The inverse bound `(1 + e)/rowFloor`. -/
noncomputable def inverseBound : ℝ := (1 + Real.exp 1) / rowFloor

/-- `inverseBound > 0`. -/
private theorem inverseBound_pos : 0 < inverseBound := div_pos (by positivity) rowFloor_pos

/-- A two-row system `Aᵢ(x₀ + rᵢx₁) = dᵢ` with `Aᵢ ≥ k` and `r₀ - r₁ ≥ λ` has
`λ|xⱼ| ≤ ((1 + e)/k)(|d₀| + |d₁|)`. -/
private theorem two_row_solution_bound {k lam A0 A1 r0 r1 x0 x1 d0 d1 : ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hlam' : lam ≤ 1)
    (hA0 : k ≤ A0) (hA1 : k ≤ A1)
    (hr0 : 0 ≤ r0) (hr0' : r0 ≤ Real.exp 1)
    (hgap : lam ≤ r0 - r1)
    (h0 : A0 * (x0 + r0 * x1) = d0) (h1 : A1 * (x0 + r1 * x1) = d1) :
    lam * |x0| ≤ ((1 + Real.exp 1) / k) * (|d0| + |d1|) ∧
      lam * |x1| ≤ ((1 + Real.exp 1) / k) * (|d0| + |d1|) := by
  have hA0p := hk.trans_le hA0
  have hA1p := hk.trans_le hA1
  have h0' : x0 + r0 * x1 = d0 / A0 := (eq_div_iff hA0p.ne').mpr (by nlinarith [h0])
  have h1' : x0 + r1 * x1 = d1 / A1 := (eq_div_iff hA1p.ne').mpr (by nlinarith [h1])
  have ha0 : |d0 / A0| ≤ |d0| / k := by
    rw [abs_div, abs_of_pos hA0p]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hk hA0
  have ha1 : |d1 / A1| ≤ |d1| / k := by
    rw [abs_div, abs_of_pos hA1p]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hk hA1
  have hdx : (r0 - r1) * x1 = d0 / A0 - d1 / A1 := by nlinarith [h0', h1']
  have hdiff := abs_sub (d0 / A0) (d1 / A1)
  rw [← hdx, abs_mul, abs_of_pos (hlam.trans_le hgap)] at hdiff
  have hx1 : lam * |x1| ≤ (|d0| + |d1|) / k := by
    have hx := mul_le_mul_of_nonneg_right hgap (abs_nonneg x1)
    rw [add_div]
    linarith
  have hx0eq : x0 = d0 / A0 - r0 * x1 := by linarith [h0']
  have hx0 : |x0| ≤ |d0 / A0| + r0 * |x1| := by
    rw [hx0eq]
    simpa only [abs_mul, abs_of_nonneg hr0] using abs_sub (d0 / A0) (r0 * x1)
  have hd : 0 ≤ (|d0| + |d1|) / k := div_nonneg (by positivity) hk.le
  have he : 0 ≤ Real.exp (1 : ℝ) := (Real.exp_pos _).le
  have h0d : |d0| / k ≤ (|d0| + |d1|) / k :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg d1]) hk.le
  have hsmall : lam * |d0 / A0| ≤ (|d0| + |d1|) / k := by
    have hmul := mul_le_mul_of_nonneg_right hlam' (abs_nonneg (d0 / A0))
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hx0 hlam.le
  have hrscaled : r0 * (lam * |x1|) ≤ Real.exp 1 * ((|d0| + |d1|) / k) :=
    mul_le_mul hr0' hx1 (mul_nonneg hlam.le (abs_nonneg x1)) he
  have hid : ((1 + Real.exp 1) / k) * (|d0| + |d1|) =
      (|d0| + |d1|) / k + Real.exp 1 * ((|d0| + |d1|) / k) := by ring
  constructor <;> rw [hid]
  · nlinarith
  · nlinarith

/-- Solutions of the normalized system obey `λ|xⱼ| ≤ inverseBound·(|d₀| + |d₁|)`. -/
private theorem normalized_solution_bound (c : Parameters) (x d : Fin 2 → ℝ)
    (h : (normalizedMatrix c).mulVec x = d) (j : Fin 2) :
    c.lam * |x j| ≤ inverseBound * (|d 0| + |d 1|) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, normalizedMatrix_entry] at h0 h1
  norm_num at h0 h1
  have hb := two_row_solution_bound rowFloor_pos c.lam_pos (by linarith [c.lam_lt])
    (rowMoment_lower c 0) (rowMoment_lower c 1)
    (Real.exp_pos _).le (separation_exponential_bounds c 0).2
    (show c.lam ≤ Real.exp (2 * beta c 0) - Real.exp (2 * beta c 1) by
      linarith [separation_exponential_gap c, c.lam_pos])
    (show rowMoment (c.exponents 0) * (x 0 + Real.exp (2 * beta c 0) * x 1) = d 0 by
      nlinarith [h0])
    (show rowMoment (c.exponents 1) * (x 0 + Real.exp (2 * beta c 1) * x 1) = d 1 by
      nlinarith [h1])
  fin_cases j
  · exact hb.1
  · exact hb.2

/-- The debt normalized at the first center, `e^{-βᵢ·center 0}dᵢ`. -/
noncomputable def normalizedDebt (c : Parameters) (d : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  Real.exp (-(beta c i * center c 0)) * d i

/-- The repair coefficients solve the normalized system with normalized debts. -/
private theorem repair_coefficients_normalized_system (c : Parameters) (d : Fin 2 → ℝ) :
    (normalizedMatrix c).mulVec
        (LocalizedMomentRepair.coefficients c.exponents c.lower c.upper d) =
      normalizedDebt c d := by
  have h := MomentRepair.matrix_mul_coefficients
    (LocalizedMomentRepair.matrix c.exponents c.lower c.upper)
    (LocalizedMomentRepair.matrix_det_ne_zero c.exponents c.lower c.upper
      c.exponents_injective c.lower_pos c.lower_lt_upper c.intervals_separated) d
  ext i
  have hi := congrFun h i
  change (∑ j : Fin 2, (Real.exp (-(beta c i * center c 0)) *
      LocalizedMomentRepair.matrix c.exponents c.lower c.upper i j) *
      LocalizedMomentRepair.coefficients c.exponents c.lower c.upper d j) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  exact congrArg (fun x ↦ Real.exp (-(beta c i * center c 0)) * x) hi

/-! ## Normalized debts -/

/-- The main pulse has compact support. -/
theorem mainPulse_hasCompactSupport : HasCompactSupport mainPulse := by
  have hs : support mainPulse ⊆ Icc (0 : ℝ) 11 := by
    intro z hz
    constructor
    · by_contra h
      exact hz (mainPulse_zero_left (by linarith))
    · by_contra h
      exact hz (mainPulse_zero_right (by linarith))
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs

/-- The main pulse is bounded. -/
theorem exists_mainPulse_bound : ∃ C : ℝ, 0 < C ∧ ∀ z, |mainPulse z| ≤ C := by
  obtain ⟨C, hC, hb⟩ := LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 0
  refine ⟨C + 1, by linarith, fun z ↦ ?_⟩
  have h := hb z
  simpa only [iteratedDeriv_zero] using h.trans (by linarith : C ≤ C + 1)

/-- A chosen bound for the main pulse. -/
noncomputable def mainBound : ℝ := Classical.choose exists_mainPulse_bound
/-- `mainBound > 0`. -/
theorem mainBound_pos : 0 < mainBound := (Classical.choose_spec exists_mainPulse_bound).1
/-- `|mainPulse z| ≤ mainBound`. -/
theorem mainPulse_abs_le (z : ℝ) : |mainPulse z| ≤ mainBound :=
  (Classical.choose_spec exists_mainPulse_bound).2 z

/-- In the log coordinate `mainMoment = ∫_0^{11/λ} e^{βᵢy} R₀(λy) dy`: substitute `X = e^y`
on `[0, 13/λ]` and stop at `11/λ`, where the pulse ends. -/
private theorem mainMoment_log_short (c : Parameters) (i : Fin 2) :
    mainMoment c i = ∫ y in (0 : ℝ)..11 / c.lam,
      Real.exp (beta c i * y) * mainPulse (c.lam * y) := by
  have hR : ContinuousOn (fun x ↦ mainPulse (c.lam * Real.log x)) (Ioi 0) :=
    mainPulse_contDiff.continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.log fun _ hx ↦ ne_of_gt hx))
  have h := exp_weight_substitution hR (c.exponents i) 0 c.pulseLength
  simp only [zero_add, sub_zero, Real.log_exp] at h
  rw [mainMoment, ← h]
  apply integral_stops
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (mainPulse_contDiff.continuous.comp (continuous_const.mul continuous_id)))
    (show 11 / c.lam ≤ c.pulseLength by
      exact div_le_div_of_nonneg_right (by norm_num) c.lam_pos.le)
  intro y hy
  have hp : 11 ≤ c.lam * y := by
    have h := (div_le_iff₀ c.lam_pos).mp hy
    nlinarith
  simp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [mainPulse_zero_right hp, mul_zero]

/-- For `λ ≤ 1/120`, `βᵢ(center 0 - 11/λ) ≥ 1/(2λ)`. -/
private theorem center_gap_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120) (i : Fin 2) :
    1 / (2 * c.lam) ≤ beta c i * (center c 0 - 11 / c.lam) := by
  have hb := (beta_small_bounds c hsmall i).1
  have hp : 0 ≤ 2 - 3 * c.lam := by linarith [c.lam_pos]
  have hm := mul_le_mul_of_nonneg_right hb hp
  have hnum : (1 / 2 : ℝ) ≤ beta c i * (2 - 3 * c.lam) := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hnum c.lam_pos.le
  have he : beta c i * (center c 0 - 11 / c.lam) =
      (beta c i * (2 - 3 * c.lam)) / c.lam := by
    simp only [center, Parameters.pulseLength]
    field_simp [c.lam_pos.ne']; ring_nf; simp
  rw [he]
  convert! hdiv using 1; ring

/-- The normalized main moment is at most `(11·mainBound/λ)e^{-1/(2λ)}`. -/
private theorem normalized_mainMoment_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (i : Fin 2) :
    |Real.exp (-(beta c i * center c 0)) * mainMoment c i| ≤
      (11 * mainBound / c.lam) * Real.exp (-(1 / (2 * c.lam))) := by
  have heq : Real.exp (-(beta c i * center c 0)) * mainMoment c i =
      ∫ y in (0 : ℝ)..11 / c.lam,
        Real.exp (beta c i * (y - center c 0)) * mainPulse (c.lam * y) := by
    rw [mainMoment_log_short, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [show beta c i * (y - center c 0) =
      -(beta c i * center c 0) + beta c i * y by ring, Real.exp_add]
    ring
  rw [heq]
  have hlen : 0 ≤ 11 / c.lam := div_nonneg (by norm_num) c.lam_pos.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 11 / c.lam)
    (f := fun y ↦ Real.exp (beta c i * (y - center c 0)) * mainPulse (c.lam * y))
    (C := mainBound * Real.exp (-(1 / (2 * c.lam)))) ?_
  · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hlen] at h
    convert! h using 1; ring
  · intro y hy
    have hy' : y ≤ 11 / c.lam := (uIoc_of_le hlen ▸ hy).2
    have harg : beta c i * (y - center c 0) ≤ -(1 / (2 * c.lam)) := by
      have hb := mul_le_mul_of_nonneg_left hy' (beta_bounds c i).1.le
      linarith [center_gap_bound c hsmall i]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-(1 / (2 * c.lam))) * mainBound :=
        mul_le_mul (Real.exp_le_exp.mpr harg) (mainPulse_abs_le _)
          (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

/-- `|prefixCoefficient| ≤ prefixBound`. -/
private theorem prefixCoefficient_le_bound (c : Parameters) (i : Fin 2) :
    |prefixCoefficient c i| ≤ prefixBound c.P c.m i := by
  rw [abs_of_nonneg (prefixCoefficient_nonneg c i)]
  have he : Real.exp (-(beta c i * c.wait)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hw : 0 ≤ c.wait := by linarith [c.wait_gt]
    nlinarith [(beta_bounds c i).1]
  exact (prefixCoefficient_decay c i).trans (by
    nlinarith [prefixBound_pos c.P_pos c.m i])

/-- The normalized prefix coefficient is at most `prefixBound·e^{-1/(2λ)}`. -/
private theorem normalized_prefixCoefficient_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (i : Fin 2) :
    |Real.exp (-(beta c i * center c 0)) * prefixCoefficient c i| ≤
      prefixBound c.P c.m i * Real.exp (-(1 / (2 * c.lam))) := by
  have hgap := center_gap_bound c hsmall i
  have hmain : 0 ≤ beta c i * (11 / c.lam) :=
    mul_nonneg (beta_bounds c i).1.le (div_nonneg (by norm_num) c.lam_pos.le)
  have he : Real.exp (-(beta c i * center c 0)) ≤ Real.exp (-(1 / (2 * c.lam))) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(1 / (2 * c.lam))) * prefixBound c.P c.m i :=
      mul_le_mul he (prefixCoefficient_le_bound c i) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- The debt `-(q·prefixCoefficient + A·mainMoment)` as an affine function of `q` and `A`. -/
@[expose] noncomputable def affineDebt (c : Parameters) (q A : ℝ) (i : Fin 2) : ℝ :=
  -(q * prefixCoefficient c i + A * mainMoment c i)

/-- The repair coefficients for the affine debt. -/
@[expose] noncomputable def affineCoefficients (c : Parameters) (q A : ℝ) : Fin 2 → ℝ :=
  LocalizedMomentRepair.coefficients c.exponents c.lower c.upper (affineDebt c q A)

/-- The debt bound `prefixBound + 11·mainBound`. -/
noncomputable def debtBound (P m : ℝ) (i : Fin 2) : ℝ :=
  prefixBound P m i + 11 * mainBound

/-- `debtBound > 0`. -/
private theorem debtBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) (i : Fin 2) : 0 < debtBound P m i := by
  have hp := prefixBound_pos hP m i
  have hm := mainBound_pos
  unfold debtBound
  positivity

/-- The normalized affine debt is at most `(debtBound/λ)e^{-1/(2λ)}(|q| + |A|)`. -/
private theorem affineDebt_normalized_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (q A : ℝ) (i : Fin 2) :
    |normalizedDebt c (affineDebt c q A) i| ≤
      (debtBound c.P c.m i / c.lam) * Real.exp (-(1 / (2 * c.lam))) * (|q| + |A|) := by
  have hD0 : prefixBound c.P c.m i ≤ debtBound c.P c.m i / c.lam := by
    apply (le_div_iff₀ c.lam_pos).mpr
    have hp := prefixBound_pos c.P_pos c.m i
    have hm := mainBound_pos
    dsimp [debtBound]
    nlinarith [c.lam_lt]
  have hD1 : 11 * mainBound / c.lam ≤ debtBound c.P c.m i / c.lam := by
    apply div_le_div_of_nonneg_right _ c.lam_pos.le
    have hp := prefixBound_pos c.P_pos c.m i
    dsimp [debtBound]
    linarith
  have hp := (normalized_prefixCoefficient_bound c hsmall i).trans
    (mul_le_mul_of_nonneg_right hD0 (Real.exp_pos _).le)
  have hm := (normalized_mainMoment_bound c hsmall i).trans
    (mul_le_mul_of_nonneg_right hD1 (Real.exp_pos _).le)
  have heq : normalizedDebt c (affineDebt c q A) i =
      -(q * (Real.exp (-(beta c i * center c 0)) * prefixCoefficient c i) +
        A * (Real.exp (-(beta c i * center c 0)) * mainMoment c i)) := by cas
  rw [heq, abs_neg]
  calc
    _ ≤ |q * (Real.exp (-(beta c i * center c 0)) * prefixCoefficient c i)| +
        |A * (Real.exp (-(beta c i * center c 0)) * mainMoment c i)| := abs_add_le _ _
    _ ≤ |q| * ((debtBound c.P c.m i / c.lam) * Real.exp (-(1 / (2 * c.lam)))) +
        |A| * ((debtBound c.P c.m i / c.lam) * Real.exp (-(1 / (2 * c.lam)))) := by
      simp only [abs_mul] at hp hm ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg q))
        (mul_le_mul_of_nonneg_left hm (abs_nonneg A))
    _ = _ := by ring

/-- `e^{-1/(2λ)}/λ² ≤ 64e^{-1/(4λ)}`. -/
private theorem inverse_square_exp_absorption {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-(1 / (2 * lam))) / lam ^ 2 ≤ 64 * Real.exp (-(1 / (4 * lam))) := by
  have h := Real.pow_div_factorial_le_exp (1 / (4 * lam)) (by positivity) 2
  rw [show (1 / (4 * lam)) ^ 2 / (Nat.factorial 2 : ℝ) = 1 / (32 * lam ^ 2) by
    norm_num [Nat.factorial]; ring, div_le_iff₀ (by positivity)] at h
  have he : Real.exp (-(1 / (2 * lam))) =
      Real.exp (-(1 / (4 * lam))) * Real.exp (-(1 / (4 * lam))) := by cas
  rw [he, div_le_iff₀ (by positivity)]
  have hx := Real.exp_pos (-(1 / (4 * lam)))
  have hy : Real.exp (-(1 / (4 * lam))) * Real.exp (1 / (4 * lam)) = 1 := by cas
  nlinarith [mul_le_mul_of_nonneg_left h hx.le, sq_nonneg lam]

/-- The coefficient constant `64·inverseBound·(debtBound₀ + debtBound₁)`. -/
noncomputable def coefficientBound (P m : ℝ) : ℝ :=
  64 * inverseBound * (debtBound P m 0 + debtBound P m 1)

/-- `coefficientBound > 0`. -/
private theorem coefficientBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < coefficientBound P m := by
  have h0 := debtBound_pos hP m 0
  have h1 := debtBound_pos hP m 1
  have hi := inverseBound_pos
  unfold coefficientBound
  positivity

/-- The repair coefficients satisfy `|cⱼ| ≤ coefficientBound·e^{-1/(4λ)}(|q| + |A|)`, as in (A.15).
-/
private theorem affineCoefficients_exp_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (q A : ℝ) (j : Fin 2) :
    |affineCoefficients c q A j| ≤
      coefficientBound c.P c.m * Real.exp (-(1 / (4 * c.lam))) * (|q| + |A|) := by
  have h0 := affineDebt_normalized_bound c hsmall q A 0
  have h1 := affineDebt_normalized_bound c hsmall q A 1
  have hc := normalized_solution_bound c _ _
    (repair_coefficients_normalized_system c (affineDebt c q A)) j
  change c.lam * |affineCoefficients c q A j| ≤ _ at hc
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h0 h1) inverseBound_pos.le
  have hbase : |affineCoefficients c q A j| ≤
      (inverseBound * (debtBound c.P c.m 0 + debtBound c.P c.m 1)) *
        (Real.exp (-(1 / (2 * c.lam))) / c.lam ^ 2) * (|q| + |A|) := by
    apply (mul_le_mul_iff_right₀ c.lam_pos).mp
    refine hc.trans (hsum.trans_eq ?_)
    field_simp [c.lam_pos.ne']
  have hK : 0 ≤ inverseBound * (debtBound c.P c.m 0 + debtBound c.P c.m 1) :=
    mul_nonneg inverseBound_pos.le (add_nonneg (debtBound_pos c.P_pos c.m 0).le
      (debtBound_pos c.P_pos c.m 1).le)
  calc
    _ ≤ _ := hbase
    _ ≤ (inverseBound * (debtBound c.P c.m 0 + debtBound c.P c.m 1)) *
        (64 * Real.exp (-(1 / (4 * c.lam)))) * (|q| + |A|) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inverse_square_exp_absorption c.lam_pos) hK)
        (by positivity)
    _ = _ := by unfold coefficientBound; ring

/-! ## Fixed radial jets and first parameter derivatives -/

/-- The affine coefficients are linear in `(q, A)`. -/
private theorem affineCoefficients_decomposition (c : Parameters) (q A : ℝ) (j : Fin 2) :
    affineCoefficients c q A j = q * affineCoefficients c 1 0 j +
      A * affineCoefficients c 0 1 j := by
  simp only [affineCoefficients, LocalizedMomentRepair.coefficients, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, affineDebt]
  ring

/-- The correction in the log coordinate, `Σⱼ cⱼ·template(y - centerⱼ)`. -/
@[expose] noncomputable def affineProfile (c : Parameters) (q A y : ℝ) : ℝ :=
  ∑ j : Fin 2, affineCoefficients c q A j * logTemplate (y - center c j)

/-- The affine profile is smooth. -/
theorem affineProfile_contDiff (c : Parameters) (q A : ℝ) : ContDiff ℝ ∞ (affineProfile c q A) := by
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (logTemplate_contDiff.comp (contDiff_id.sub contDiff_const))

/-- The pulse correction at `X = e^y` is the affine profile at `q = η(1 + η²)`, `A = Amp(η)`. -/
theorem correction_log_eq_affineProfile (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
    correction c amp eta (Real.exp y) = affineProfile c (parameterPolynomial eta) (amp eta) y := by
  unfold correction LocalizedMomentRepair.repair affineProfile
  apply Finset.sum_congr rfl
  intro j _
  rw [bump_log_translate, show debt c amp eta = affineDebt c (parameterPolynomial eta) (amp eta) by
    ext i; unfold debt affineDebt parameterPolynomial; ring]
  rfl

/-- The `k`-th derivative of the affine profile is `Σⱼ cⱼ·template^{(k)}(y - centerⱼ)`. -/
private theorem affineProfile_jet_formula (c : Parameters) (q A : ℝ) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (affineProfile c q A) y =
      ∑ j : Fin 2, affineCoefficients c q A j * iteratedDeriv k logTemplate (y - center c j) := by
  unfold affineProfile
  rw [LocalizedMomentRepair.iteratedDeriv_finite_sum Finset.univ
    (fun j x ↦ affineCoefficients c q A j * logTemplate (x - center c j))
    (fun j ↦ contDiff_const.mul (logTemplate_contDiff.comp (contDiff_id.sub contDiff_const)))]
  apply Finset.sum_congr rfl
  intro j _
  have hj : ContDiffAt ℝ k (fun x ↦ logTemplate (x - center c j)) y :=
    ((logTemplate_contDiff.comp (contDiff_id.sub contDiff_const)).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt
  rw [iteratedDeriv_const_mul _ hj]
  have heq : (fun x ↦ logTemplate (x - center c j)) =
      (fun x ↦ logTemplate (x + (-center c j))) := by rfl
  rw [heq, iteratedDeriv_comp_add_const]
  rfl

/-- A positive bound for the `k`-th template derivative. -/
noncomputable def templateJetBound (k : ℕ) : ℝ := 1 + Classical.choose (logTemplate_jet_bound k)

/-- The jet constant `2·coefficientBound·templateJetBound k`. -/
noncomputable def correctionJetBound (P m : ℝ) (k : ℕ) : ℝ :=
  2 * coefficientBound P m * templateJetBound k

/-- `correctionJetBound > 0`. -/
theorem correctionJetBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) (k : ℕ) :
    0 < correctionJetBound P m k := by
  have hc := coefficientBound_pos hP m
  have hj := (Classical.choose_spec (logTemplate_jet_bound k)).1
  unfold correctionJetBound templateJetBound
  positivity

/-- Every radial jet of the affine profile is at most `correctionJetBound·e^{-1/(4λ)}(|q| + |A|)`.
-/
theorem affineProfile_jet_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (q A : ℝ) (k : ℕ) (y : ℝ) :
    |iteratedDeriv k (affineProfile c q A) y| ≤
      correctionJetBound c.P c.m k * Real.exp (-(1 / (4 * c.lam))) * (|q| + |A|) := by
  rw [affineProfile_jet_formula, Fin.sum_univ_two]
  have hC : 0 ≤ coefficientBound c.P c.m * Real.exp (-(1 / (4 * c.lam))) * (|q| + |A|) :=
    mul_nonneg (mul_nonneg (coefficientBound_pos c.P_pos c.m).le (Real.exp_pos _).le)
      (by positivity)
  have hb : ∀ j : Fin 2,
      |affineCoefficients c q A j * iteratedDeriv k logTemplate (y - center c j)| ≤
        (coefficientBound c.P c.m * Real.exp (-(1 / (4 * c.lam))) * (|q| + |A|)) *
          templateJetBound k := by
    intro j
    rw [abs_mul]
    have ht := (Classical.choose_spec (logTemplate_jet_bound k)).2 (y - center c j)
    exact mul_le_mul (affineCoefficients_exp_bound c hsmall q A j)
      (by unfold templateJetBound; linarith) (abs_nonneg _) hC
  calc
    _ ≤ |affineCoefficients c q A 0 * iteratedDeriv k logTemplate (y - center c 0)| +
        |affineCoefficients c q A 1 * iteratedDeriv k logTemplate (y - center c 1)| :=
            abs_add_le _ _
    _ ≤ _ := add_le_add (hb 0) (hb 1)
    _ = _ := by unfold correctionJetBound; ring

/-- The jets of the affine profile are linear in `(q, A)`. -/
theorem affineProfile_jet_decomposition (c : Parameters) (q A : ℝ) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (affineProfile c q A) y =
      q * iteratedDeriv k (affineProfile c 1 0) y +
        A * iteratedDeriv k (affineProfile c 0 1) y := by
  rw [affineProfile_jet_formula, affineProfile_jet_formula, affineProfile_jet_formula]
  simp only [Fin.sum_univ_two]
  rw [affineCoefficients_decomposition c q A 0, affineCoefficients_decomposition c q A 1]
  ring

end NavierStokes.OutgoingPulseBounds
