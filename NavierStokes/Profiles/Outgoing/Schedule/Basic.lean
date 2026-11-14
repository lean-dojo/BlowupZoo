/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Flat.Primitive.Basic
public import NavierStokes.Profiles.Moments.Repair
import Mathlib.Tactic.FinCases
public import PDE.Analysis.Integration.Primitive.Basic
import PDE.Analysis.Integration.Primitive.Regularity

/-!
# The outgoing profile through the axial pulse

Section A.2 builds the outgoing profile of Proposition A.4 from explicit radial pieces in the
logarithmic radius `y = log X`, starting at `y = 0`. The slope `l = slope` is `3/5` on the ideal
prefix, drops to `0` during the axial transition of length `T_d = e^{M_d} + 10` of (A.6) where
`U = k(y)η` with `k = 4(1 - σ(log y/M_d))` (`dropCoefficient`), and is `-λ` on the wait `T_w`
of (A.9). The axial pulse then runs for `13/λ` with `U = E·R_b`, `R_b = Amp(η)R₀(λy) + c₁β₁ + c₂β₂`
(`pulseRatio`), where `R₀ = mainPulse` ends at `ξ_b = 11` and the two repair bumps on
`(13/λ - 3.15, 13/λ - 2.85)` and `(13/λ - 1.15, 13/λ - .85)` come from `LocalizedMomentRepair`.
The bump coefficients solve the two moment conditions exactly, so the mass and angular moments
`M`, `J` vanish at the pulse end and afterwards.

## Main definitions

* `sigma`: the smooth step `σ`.
* `slope`: the single global slope `l`.
* `dropCoefficient`: the axial coefficient `k` during the drop.
* `Parameters`: the schedule parameters and their inequalities.
* `pulseRatio`, `axial`, `angular`: the pulse ratio and the axial and angular profiles.
* `massMoment`, `angularMoment`: the moments `M` and `J`.
* `paperParameters`: the parameters with `T_w = 60 log(1/λ)`.

## Main results

* `massMoment_after_pulse`, `angularMoment_after_pulse`: `M` and `J` vanish after the pulse,
  since the bump coefficients solve the two moment conditions.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.2: the reference inner profile (A.7), the axial transition with (A.6), the wait (A.9)
  and the axial pulse.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open PDE.Analysis (contDiff_intervalIntegral_of_contDiff hasDerivAt_primitive primitive)
open scoped Topology ContDiff BigOperators

namespace NavierStokes.OutgoingSchedule

/-! ## The smooth step σ -/

/-- The smooth step `σ`, equal to `0` for `x ≤ 0` and `1` for `x ≥ 1`, built from the flat edge. -/
@[expose] def sigma (x : ℝ) : ℝ :=
  FlatCutoff.edge 1 x / (FlatCutoff.edge 1 x + FlatCutoff.edge 1 (1 - x))

/-- The denominator of `σ` is positive. -/
theorem sigma_denom_pos (x : ℝ) :
    0 < FlatCutoff.edge 1 x + FlatCutoff.edge 1 (1 - x) := by
  by_cases hx : 0 < x
  · exact add_pos_of_pos_of_nonneg (FlatCutoff.edge_pos 1 hx)
      (FlatCutoff.edge_nonneg 1 _)
  · exact add_pos_of_nonneg_of_pos (FlatCutoff.edge_nonneg 1 _)
      (FlatCutoff.edge_pos 1 (by linarith))

/-- `σ` is smooth. -/
theorem sigma_contDiff : ContDiff ℝ ∞ sigma :=
  (FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).div
    ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).add
      ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).comp
        (contDiff_const.sub contDiff_id)))
    (fun x ↦ (sigma_denom_pos x).ne')

/-- `σ(x) = 0` for `x ≤ 0`. -/
theorem sigma_zero {x : ℝ} (hx : x ≤ 0) : sigma x = 0 := by
  simp [sigma, FlatCutoff.edge_of_nonpos 1 hx]

/-- `σ(x) = 1` for `x ≥ 1`. -/
theorem sigma_one {x : ℝ} (hx : 1 ≤ x) : sigma x = 1 := by
  unfold sigma
  rw [FlatCutoff.edge_of_nonpos 1 (by linarith : 1 - x ≤ 0), add_zero]
  exact div_self (FlatCutoff.edge_pos 1 (by linarith)).ne'

/-- `σ' = 0` for `x < 0`. -/
theorem sigma_deriv_zero_left {x : ℝ} (hx : x < 0) : deriv sigma x = 0 := by
  have he : sigma =ᶠ[𝓝 x] (fun _ : ℝ ↦ 0) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact sigma_zero hy.le
  rw [he.deriv_eq]
  simp

/-- `σ' = 0` for `x > 1`. -/
theorem sigma_deriv_zero_right {x : ℝ} (hx : 1 < x) : deriv sigma x = 0 := by
  have he : sigma =ᶠ[𝓝 x] (fun _ : ℝ ↦ 1) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact sigma_one hy.le
  rw [he.deriv_eq]
  simp

/-- `σ ≥ 0`. -/
theorem sigma_nonneg (x : ℝ) : 0 ≤ sigma x :=
  div_nonneg (FlatCutoff.edge_nonneg 1 x) (sigma_denom_pos x).le

/-- `σ ≤ 1`. -/
theorem sigma_le_one (x : ℝ) : sigma x ≤ 1 := by
  apply (div_le_one (sigma_denom_pos x)).mpr
  exact le_add_of_nonneg_right (FlatCutoff.edge_nonneg 1 _)

/-- `∫_0^1 σ = 1/2`, since `σ(1 - x) = 1 - σ(x)`. -/
private theorem integral_sigma_unit : (∫ x in (0 : ℝ)..1, sigma x) = 1 / 2 := by
  have hone_sub (x : ℝ) : sigma (1 - x) = 1 - sigma x := by
    unfold sigma
    rw [show 1 - (1 - x) = x by ring, add_comm (FlatCutoff.edge 1 (1 - x))]
    field_simp [(sigma_denom_pos x).ne']
    ring
  have hreflect :
      (∫ x in (0 : ℝ)..1, sigma (1 - x)) = ∫ x in (0 : ℝ)..1, sigma x := by norm_num
  have hsum : (∫ x in (0 : ℝ)..1, sigma (1 - x)) =
      1 - ∫ x in (0 : ℝ)..1, sigma x := by
    simp_rw [hone_sub]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (sigma_contDiff.continuous.intervalIntegrable 0 1)]
    norm_num
  linarith only [hreflect, hsum]

/-- `σ` is monotone. -/
theorem sigma_monotone : Monotone sigma := by
  intro x y hxy
  apply (div_le_div_iff₀ (sigma_denom_pos x) (sigma_denom_pos y)).mpr
  have ha := FlatCutoff.edge_mono zero_le_one hxy
  have hb := FlatCutoff.edge_mono zero_le_one (show 1 - y ≤ 1 - x by linarith)
  have hcross := mul_le_mul ha hb (FlatCutoff.edge_nonneg 1 _) (FlatCutoff.edge_nonneg 1 _)
  nlinarith

/-! ## Smooth primitives and the single global slope -/

/-- The primitive of a smooth function is smooth. -/
theorem primitive_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (primitive g) :=
  (contDiff_intervalIntegral_of_contDiff hg 0).of_le le_self_add

/-- If `g = c` on `[a, b]`, then `primitive g b = primitive g a + (b - a)c`. -/
theorem primitive_increment {g : ℝ → ℝ} (hg : Continuous g) (a b c : ℝ)
    (hc : ∀ t ∈ uIcc a b, g t = c) :
    primitive g b = primitive g a + (b - a) * c := by
  have hi : (∫ t in a..b, g t) = (b - a) * c := by
    calc
      _ = ∫ _t in a..b, c := intervalIntegral.integral_congr hc
      _ = _ := by simp
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b)
  simpa only [primitive, hi] using h.symm

/-- If `g = 0` from `a` on, then `∫_0^b g = ∫_0^a g` for `a ≤ b`. -/
theorem integral_stops {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) (hz : ∀ t, a ≤ t → g t = 0) :
    (∫ t in (0 : ℝ)..b, g t) = ∫ t in (0 : ℝ)..a, g t := by
  simpa [primitive] using primitive_increment hg a b 0 fun t ht ↦ hz t (uIcc_of_le hab ▸ ht).1

/-- The slope schedule `l(y) = (3/5)(1 - σ(y)) - λσ(y - T_d - 1)`. -/
@[expose] def slope (dropLength lam y : ℝ) : ℝ :=
  (3 / 5) * (1 - sigma y) - lam * sigma (y - (dropLength + 1))

/-- The slope schedule is smooth. -/
theorem slope_contDiff (dropLength lam : ℝ) : ContDiff ℝ ∞ (slope dropLength lam) :=
  (contDiff_const.mul (contDiff_const.sub sigma_contDiff)).sub
    (contDiff_const.mul (sigma_contDiff.comp (contDiff_id.sub contDiff_const)))

/-- On the ideal prefix `y ≤ 0` the slope is `3/5`. -/
theorem slope_ideal {dropLength lam y : ℝ} (hd : 0 ≤ dropLength) (hy : y ≤ 0) :
    slope dropLength lam y = 3 / 5 := by
  simp [slope, sigma_zero hy, sigma_zero (by linarith : y - (dropLength + 1) ≤ 0)]

/-- During the axial drop `1 ≤ y ≤ T_d + 1` the slope is `0`. -/
theorem slope_drop {dropLength lam y : ℝ} (hy : 1 ≤ y) (hy' : y ≤ dropLength + 1) :
    slope dropLength lam y = 0 := by
  simp [slope, sigma_one hy, sigma_zero (by linarith : y - (dropLength + 1) ≤ 0)]

/-- From `y ≥ T_d + 2` on the slope is `-λ`. -/
theorem slope_hold {dropLength lam y : ℝ} (hd : 0 ≤ dropLength)
    (hy : dropLength + 2 ≤ y) : slope dropLength lam y = -lam := by
  simp [slope, sigma_one (by linarith : 1 ≤ y),
    sigma_one (by linarith : 1 ≤ y - (dropLength + 1))]

/-- The logarithmic amplitude `∫_0^y (l - 1/2)`. -/
@[expose] def logAmplitude (dropLength lam : ℝ) : ℝ → ℝ :=
  primitive (fun y ↦ slope dropLength lam y - 1 / 2)

/-- The radial amplitude `P·e^{logAmplitude}`. -/
@[expose] def radialAmplitude (P dropLength lam y : ℝ) : ℝ :=
  P * Real.exp (logAmplitude dropLength lam y)

/-- The angular shape `f(η) = (1 + η²)⁻¹`. -/
@[expose] def shape (eta : ℝ) : ℝ := (1 + eta ^ 2)⁻¹

/-- The angular field `E = A(y)·f(η)`. -/
@[expose] def angular (P dropLength lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialAmplitude P dropLength lam p.1 * shape p.2

/-- The radial amplitude is smooth. -/
theorem radialAmplitude_contDiff (P dropLength lam : ℝ) :
    ContDiff ℝ ∞ (radialAmplitude P dropLength lam) :=
  contDiff_const.mul (primitive_contDiff ((slope_contDiff dropLength lam).sub contDiff_const)).exp

/-- `f(η) > 0`. -/
theorem shape_pos (eta : ℝ) : 0 < shape eta := by cas

/-- `f` is smooth. -/
theorem shape_contDiff : ContDiff ℝ ∞ shape :=
  (contDiff_const.add (contDiff_id.pow 2)).inv (fun eta ↦ by positivity)

/-- The angular field is smooth. -/
theorem angular_contDiff (P dropLength lam : ℝ) :
    ContDiff ℝ ∞ (angular P dropLength lam) :=
  ((radialAmplitude_contDiff P dropLength lam).comp contDiff_fst).mul
    (shape_contDiff.comp contDiff_snd)

/-- For `P > 0` the angular field is positive. -/
theorem angular_pos {P : ℝ} (hP : 0 < P) (dropLength lam : ℝ) (p : ℝ × ℝ) :
    0 < angular P dropLength lam p :=
  mul_pos (mul_pos hP (Real.exp_pos _)) (shape_pos _)

/-- `A' = A·(l - 1/2)`. -/
theorem radialAmplitude_hasDerivAt (P dropLength lam y : ℝ) :
    HasDerivAt (radialAmplitude P dropLength lam)
      (radialAmplitude P dropLength lam y * (slope dropLength lam y - 1 / 2)) y := by
  have h := ((hasDerivAt_primitive
    (f := fun y ↦ slope dropLength lam y - 1 / 2)
    ((slope_contDiff dropLength lam).continuous.sub continuous_const) y).exp).const_mul P
  unfold radialAmplitude logAmplitude
  simpa only [mul_assoc] using h

/-- On the ideal prefix `E = P f(η) e^{y/10}`, since there `log A = y/10`. -/
theorem angular_ideal {dropLength lam y eta P : ℝ} (hd : 0 ≤ dropLength) (hy : y ≤ 0) :
    angular P dropLength lam (y, eta) = P * shape eta * Real.exp (y / 10) := by
  have h := primitive_increment
    (g := fun y ↦ slope dropLength lam y - 1 / 2)
    ((slope_contDiff dropLength lam).continuous.sub continuous_const) 0 y (1 / 10)
    fun t ht ↦ by rw [slope_ideal hd (uIcc_of_ge hy ▸ ht).2]; norm_num
  have hlog : logAmplitude dropLength lam y = y / 10 := by
    simpa [logAmplitude, primitive, div_eq_mul_inv] using h
  simp only [angular, radialAmplitude, hlog]
  ring

/-- During the hold `A(y) = A(a)e^{-(1/2 + λ)(y - a)}`. -/
theorem radialAmplitude_hold {dropLength lam a y P : ℝ} (hd : 0 ≤ dropLength)
    (ha : dropLength + 2 ≤ a) (hay : a ≤ y) :
    radialAmplitude P dropLength lam y =
      radialAmplitude P dropLength lam a * Real.exp (-(1 / 2 + lam) * (y - a)) := by
  have h := primitive_increment
    (g := fun y ↦ slope dropLength lam y - 1 / 2)
    ((slope_contDiff dropLength lam).continuous.sub continuous_const) a y (-(1 / 2 + lam)) ?_
  · have he : logAmplitude dropLength lam y =
        logAmplitude dropLength lam a + -(1 / 2 + lam) * (y - a) := by
      simpa only [logAmplitude, mul_comm (y - a)] using h
    rw [radialAmplitude, he, Real.exp_add]
    simp only [radialAmplitude, mul_assoc]
  · intro t ht
    have hat : a ≤ t := (uIcc_of_le hay ▸ ht).1
    rw [slope_hold hd (ha.trans hat)]
    ring

/-! ## The logarithmically slow axial drop -/

/-- The axial drop coefficient `k(y)`: `4` for `y ≤ 1` and `4(1 - σ(log y/m))` afterwards. -/
@[expose] def dropCoefficient (m y : ℝ) : ℝ :=
  if y ≤ 1 then 4 else 4 * (1 - sigma (Real.log y / m))

/-- For `y ≤ 1`, `k(y) = 4`. -/
theorem dropCoefficient_early (m : ℝ) {y : ℝ} (hy : y ≤ 1) :
    dropCoefficient m y = 4 := by simp [dropCoefficient, hy]

/-- For `y > 0`, `k(y) = 4(1 - σ(log y/m))`. -/
theorem dropCoefficient_eq {m y : ℝ} (hm : 0 < m) (hy : 0 < y) :
    dropCoefficient m y = 4 * (1 - sigma (Real.log y / m)) := by
  by_cases hy1 : y ≤ 1
  · have hs := sigma_zero (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hy.le hy1) hm.le)
    simp [dropCoefficient, hy1, hs]
  · simp [dropCoefficient, hy1]

/-- For `m > 0`, `k` is smooth. -/
theorem dropCoefficient_contDiff {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ ∞ (dropCoefficient m) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y < 1
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (4 : ℝ)) y).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hy] with t ht
    exact dropCoefficient_early m ht.le
  · have hy0 : 0 < y := by linarith
    have hf : ContDiffAt ℝ ∞ (fun t : ℝ ↦ 4 * (1 - sigma (Real.log t / m))) y :=
      contDiffAt_const.mul (contDiffAt_const.sub
        (sigma_contDiff.contDiffAt.comp y ((Real.contDiffAt_log.mpr hy0.ne').div_const m)))
    apply hf.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy0] with t ht
    exact dropCoefficient_eq hm ht

/-- For `y ≥ e^m`, `k(y) = 0`. -/
theorem dropCoefficient_late {m y : ℝ} (hm : 0 < m) (hy : Real.exp m ≤ y) :
    dropCoefficient m y = 0 := by
  have hy0 : 0 < y := (Real.exp_pos m).trans_le hy
  have hlog : m ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  rw [dropCoefficient_eq hm hy0, sigma_one ((le_div_iff₀ hm).mpr (by simpa using hlog))]
  ring

/-- `0 ≤ k ≤ 4`. -/
theorem dropCoefficient_bounds (m y : ℝ) :
    0 ≤ dropCoefficient m y ∧ dropCoefficient m y ≤ 4 := by
  by_cases hy : y ≤ 1
  · simp [dropCoefficient, hy]
  · have hlo := sigma_nonneg (Real.log y / m)
    have hhi := sigma_le_one (Real.log y / m)
    simp only [dropCoefficient, ite_eq_right hy]
    constructor <;> linarith

/-- The axial field `U = k(y)η` before the pulse. -/
def initialAxial (m : ℝ) (p : ℝ × ℝ) : ℝ := dropCoefficient m p.1 * p.2

/-! ## The main pulse and fixed, separated repair intervals -/

/-- The pulse ramp `φ_b(ξ) = ∫_0^ξ σ(50v) dv`. -/
@[expose] def pulseRamp : ℝ → ℝ := primitive (fun z ↦ sigma (50 * z))

/-- The main pulse `R₀(ξ) = φ_b(ξ)(1 - σ(ξ - 10))`. -/
@[expose] def mainPulse (z : ℝ) : ℝ := pulseRamp z * (1 - sigma (z - 10))

/-- The main pulse is smooth. -/
theorem mainPulse_contDiff : ContDiff ℝ ∞ mainPulse :=
  (primitive_contDiff (sigma_contDiff.comp (contDiff_const.mul contDiff_id))).mul
    (contDiff_const.sub (sigma_contDiff.comp (contDiff_id.sub contDiff_const)))

/-- For `ξ ≥ 1/50`, `φ_b(ξ) = ξ - 1/100`: `φ_b(1/50) = ∫_0^1 σ / 50 = 1/100` and `σ(50v) = 1`
afterwards. -/
theorem pulseRamp_eq_sub {z : ℝ} (hz : 1 / 50 ≤ z) : pulseRamp z = z - 1 / 100 := by
  have h50 : pulseRamp (1 / 50) = 1 / 100 := by
    unfold pulseRamp primitive
    rw [intervalIntegral.integral_comp_mul_left sigma (by norm_num : (50 : ℝ) ≠ 0)]
    norm_num [integral_sigma_unit]
  have h := primitive_increment (g := fun t : ℝ ↦ sigma (50 * t))
    (sigma_contDiff.continuous.comp (continuous_const.mul continuous_id))
    (1 / 50) z 1 (fun t ht ↦ sigma_one (by
      rw [uIcc_of_le hz] at ht
      linarith [ht.1]))
  change pulseRamp z = pulseRamp (1 / 50) + (z - 1 / 50) * 1 at h
  rw [h50] at h
  linarith only [h]

/-- For `1/50 ≤ ξ ≤ 10`, `R₀(ξ) = ξ - 1/100`. -/
theorem mainPulse_eq_sub {z : ℝ} (hz : 1 / 50 ≤ z) (hz' : z ≤ 10) :
    mainPulse z = z - 1 / 100 := by
  simp [mainPulse, pulseRamp_eq_sub hz, sigma_zero (by linarith : z - 10 ≤ 0)]

/-- `R₀(ξ) = 0` for `ξ ≤ 0`. -/
theorem mainPulse_zero_left {z : ℝ} (hz : z ≤ 0) : mainPulse z = 0 := by
  have h : pulseRamp z = 0 := by
    unfold pulseRamp primitive
    calc
      _ = ∫ _t in (0 : ℝ)..z, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦
          sigma_zero (by linarith [(uIcc_of_ge hz ▸ ht).2])
      _ = 0 := by simp
  simp [mainPulse, h]

/-- `R₀(ξ) = 0` for `ξ ≥ 11`. -/
theorem mainPulse_zero_right {z : ℝ} (hz : 11 ≤ z) : mainPulse z = 0 := by
  simp [mainPulse, sigma_one (by linarith : 1 ≤ z - 10)]

/-- Schedule parameters: amplitude `P > 0`, drop scale `m > 0`, slope `0 < λ < 1/10` and wait
`T_w > 25`. -/
structure Parameters where
  /-- The prefactor `P` of the radial amplitude `P e ^ {logAmplitude}`. -/
  P : ℝ
  /-- The drop scale `M_d`; the drop has length `T_d = e ^ M_d + 10`. -/
  m : ℝ
  /-- The slope `λ` on the wait. -/
  lam : ℝ
  /-- The length `T_w` of the wait. -/
  wait : ℝ
  /-- The radial amplitude prefactor is positive. -/
  P_pos : 0 < P
  /-- The logarithmic drop scale is positive. -/
  m_pos : 0 < m
  /-- The waiting slope is positive. -/
  lam_pos : 0 < lam
  /-- The waiting slope is smaller than one tenth. -/
  lam_lt : lam < 1 / 10
  /-- The waiting interval has length greater than twenty-five. -/
  wait_gt : 25 < wait

namespace Parameters

/-- The drop length `T_d = e^m + 10`. -/
@[expose] def dropLength (c : Parameters) : ℝ := Real.exp c.m + 10

/-- The start `T_d + 2` of the hold. -/
@[expose] def holdStart (c : Parameters) : ℝ := c.dropLength + 2

/-- The pulse start `T_d + 2 + T_w`. -/
@[expose] def pulseStart (c : Parameters) : ℝ := c.holdStart + c.wait

/-- The pulse length `13/λ`. -/
@[expose] def pulseLength (c : Parameters) : ℝ := 13 / c.lam

/-- The end of the pulse. -/
@[expose] def endpoint (c : Parameters) : ℝ := c.pulseStart + c.pulseLength

/-- `T_d > 0`. -/
theorem dropLength_pos (c : Parameters) : 0 < c.dropLength := by cas

/-- The hold start is positive. -/
theorem holdStart_pos (c : Parameters) : 0 < c.holdStart := by cas

/-- The pulse start is after the hold start. -/
theorem pulseStart_ge_hold (c : Parameters) : c.holdStart ≤ c.pulseStart := by
  dsimp [pulseStart]
  linarith [c.wait_gt]

/-- The pulse start is positive. -/
theorem pulseStart_pos (c : Parameters) : 0 < c.pulseStart :=
  c.holdStart_pos.trans_le c.pulseStart_ge_hold

/-- The pulse length is positive. -/
theorem pulseLength_pos (c : Parameters) : 0 < c.pulseLength :=
  div_pos (by norm_num) c.lam_pos

/-- The pulse starts before the endpoint. -/
theorem pulseStart_lt_endpoint (c : Parameters) : c.pulseStart < c.endpoint :=
  lt_add_of_pos_right _ c.pulseLength_pos

/-- The moment exponents `s₀ = -(1/2 + λ)` and `s₁ = -(1/2 + 2λ)`. -/
@[expose] def exponents (c : Parameters) (i : Fin 2) : ℝ :=
  if i = 0 then -(1 / 2 + c.lam) else -(1 / 2 + 2 * c.lam)

/-- The log supports lie inside `(L-3.15,L-2.85)` and `(L-1.15,L-.85)`. -/
@[expose] def lower (c : Parameters) (i : Fin 2) : ℝ :=
  Real.exp (c.pulseLength - if i = 0 then 63 / 20 else 23 / 20)

/-- The upper endpoints `e^{13/λ - 2.85}` and `e^{13/λ - .85}` of the repair intervals. -/
@[expose] def upper (c : Parameters) (i : Fin 2) : ℝ :=
  Real.exp (c.pulseLength - if i = 0 then 57 / 20 else 17 / 20)

/-- The two exponents are distinct. -/
theorem exponents_injective (c : Parameters) : Injective c.exponents := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [exponents] at hij ⊢
  all_goals linarith [c.lam_pos]

/-- The lower endpoints are positive. -/
theorem lower_pos (c : Parameters) (i : Fin 2) : 0 < c.lower i := Real.exp_pos _

/-- Each repair interval is nonempty. -/
theorem lower_lt_upper (c : Parameters) (i : Fin 2) : c.lower i < c.upper i := by
  apply Real.exp_lt_exp.mpr
  fin_cases i <;> norm_num [lower, upper]

/-- The repair intervals are ordered and disjoint. -/
theorem intervals_separated (c : Parameters) (i j : Fin 2) (hij : i < j) :
    c.upper i ≤ c.lower j := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  apply Real.exp_le_exp.mpr
  norm_num [upper, lower]
  linarith

/-- Both repair intervals lie beyond `X = 1`. -/
theorem one_lt_lower (c : Parameters) (i : Fin 2) : 1 < c.lower i := by
  have hL : 4 < c.pulseLength := by
    apply (lt_div_iff₀ c.lam_pos).mpr
    nlinarith [c.lam_lt]
  change 1 < Real.exp _
  rw [← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  fin_cases i <;> norm_num <;> linarith

/-- Both repair intervals end before `e^{13/λ}`. -/
private theorem upper_lt_end (c : Parameters) (i : Fin 2) :
    c.upper i < Real.exp c.pulseLength := by
  apply Real.exp_lt_exp.mpr
  fin_cases i <;> norm_num [upper]

/-- The main pulse ends at `e^{11/λ}`, before both repair intervals. -/
private theorem main_end_lt_lower (c : Parameters) (i : Fin 2) :
    Real.exp (11 / c.lam) < c.lower i := by
  apply Real.exp_lt_exp.mpr
  have hgap : (63 / 20 : ℝ) * c.lam < 2 := by nlinarith [c.lam_lt]
  have hgap' := (lt_div_iff₀ c.lam_pos).mpr hgap
  have hid : 13 / c.lam - 11 / c.lam = 2 / c.lam := by ring
  dsimp [lower, pulseLength]
  fin_cases i <;> norm_num <;> linarith

end Parameters

/-! ## Explicit smooth debts and constructed corrections -/

/-- The mass `M` accumulated before the pulse, per unit `η`. -/
@[expose] def prefixM (c : Parameters) : ℝ :=
  4 + ∫ y in (0 : ℝ)..c.pulseStart, Real.exp y * dropCoefficient c.m y

/-- The angular moment `J` accumulated before the pulse, per unit `ηf(η)`. -/
@[expose] def prefixJ (c : Parameters) : ℝ :=
  (5 / 2) * Real.sqrt 2 * c.P +
    ∫ y in (0 : ℝ)..c.pulseStart,
      Real.sqrt 2 * Real.exp (3 * y / 2) *
        radialAmplitude c.P c.dropLength c.lam y * dropCoefficient c.m y

/-- The radial amplitude at the pulse start. -/
@[expose] def pulseAmplitude (c : Parameters) : ℝ :=
  radialAmplitude c.P c.dropLength c.lam c.pulseStart

/-- The moment scales `e^{y_p}A_p` and `√2 e^{3y_p/2}A_p²` at the pulse start. -/
@[expose] def momentScale (c : Parameters) (i : Fin 2) : ℝ :=
  if i = 0 then Real.exp c.pulseStart * pulseAmplitude c
  else Real.sqrt 2 * Real.exp (3 * c.pulseStart / 2) * pulseAmplitude c ^ 2

/-- The pulse amplitude is positive. -/
theorem pulseAmplitude_pos (c : Parameters) : 0 < pulseAmplitude c :=
  mul_pos c.P_pos (Real.exp_pos _)

/-- The moment scales are positive. -/
theorem momentScale_pos (c : Parameters) (i : Fin 2) : 0 < momentScale c i := by
  unfold momentScale
  split_ifs
  · exact mul_pos (Real.exp_pos _) (pulseAmplitude_pos c)
  · exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _))
      (sq_pos_of_pos (pulseAmplitude_pos c))

/-- The prefix moment divided by its moment scale. -/
@[expose] def prefixCoefficient (c : Parameters) (i : Fin 2) : ℝ :=
  (if i = 0 then prefixM c else prefixJ c) / momentScale c i

/-- The moment `∫_1^{e^{13/λ}} x^{sᵢ}R₀(λ log x) dx` of the main pulse. -/
@[expose] def mainMoment (c : Parameters) (i : Fin 2) : ℝ :=
  ∫ x in (1 : ℝ)..Real.exp c.pulseLength,
    x ^ c.exponents i * mainPulse (c.lam * Real.log x)

/-- The debt `-(prefixCoefficientᵢ·η(1 + η²) + Amp(η)·mainMomentᵢ)` for the repair. -/
@[expose] def debt (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) (i : Fin 2) : ℝ :=
  -(prefixCoefficient c i * eta * (1 + eta ^ 2) + amp eta * mainMoment c i)

/-- The repair correction `c₁β₁ + c₂β₂` solving the debts. -/
@[expose] def correction (c : Parameters) (amp : ℝ → ℝ) (eta x : ℝ) : ℝ :=
  LocalizedMomentRepair.repair c.exponents c.lower c.upper (debt c amp eta) x

/-- The correction has `∫ x^{sᵢ}·correction = debtᵢ`. -/
private theorem correction_exact (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) (i : Fin 2) :
    (∫ x, x ^ c.exponents i * correction c amp eta x) = debt c amp eta i :=
  LocalizedMomentRepair.repair_exact c.exponents c.lower c.upper (debt c amp eta)
    c.exponents_injective c.lower_pos c.lower_lt_upper c.intervals_separated i

/-- The correction vanishes outside both repair intervals. -/
private theorem correction_zero_of_outside (c : Parameters) (amp : ℝ → ℝ) (eta x : ℝ)
    (hx : ∀ i : Fin 2, x ∉ Ioo (c.lower i) (c.upper i)) :
    correction c amp eta x = 0 := by
  by_contra h
  have hs := (LocalizedMomentRepair.repair_tsupport_subset_open
    c.exponents c.lower c.upper (debt c amp eta) c.lower_lt_upper)
    (subset_tsupport _ h)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs
  exact hx i hi

/-- The pulse ratio `R_b = Amp(η)R₀(λy) + correction(η, e^y)` in the local pulse clock. -/
@[expose] def pulseRatio (c : Parameters) (amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  amp p.2 * mainPulse (c.lam * p.1) + correction c amp p.2 (Real.exp p.1)

/-- The pulse ratio is smooth for smooth `Amp`: the correction is `Σᵢ debtᵢ(η)·βᵢ(e^y)`. -/
theorem pulseRatio_contDiff (c : Parameters) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) : ContDiff ℝ ∞ (pulseRatio c amp) := by
  have heq : (fun p : ℝ × ℝ ↦ correction c amp p.2 (Real.exp p.1)) =
      (fun p : ℝ × ℝ ↦ ∑ i : Fin 2, debt c amp p.2 i *
        LocalizedMomentRepair.repair c.exponents c.lower c.upper (Pi.single i 1)
          (Real.exp p.1)) := by
    funext p
    exact congrFun (LocalizedMomentRepair.repair_eq_sum_coordinate
      c.exponents c.lower c.upper (debt c amp p.2)) (Real.exp p.1)
  have hcorr : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ correction c amp p.2 (Real.exp p.1)) := by
    rw [heq]
    refine ContDiff.sum fun i _ ↦ ContDiff.mul ?_
      ((LocalizedMomentRepair.repair_contDiff c.exponents c.lower c.upper (Pi.single i 1)).comp
        contDiff_fst.exp)
    exact (((contDiff_const.mul contDiff_id).mul (contDiff_const.add (contDiff_id.pow 2))).add
      (ha.mul contDiff_const)).neg.comp contDiff_snd
  exact ((ha.comp contDiff_snd).mul
    (mainPulse_contDiff.comp (contDiff_const.mul contDiff_fst))).add hcorr

/-- The pulse ratio vanishes for `y ≤ 0`. -/
private theorem pulseRatio_zero_early (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : y ≤ 0) : pulseRatio c amp (y, eta) = 0 := by
  have hc : correction c amp eta (Real.exp y) = 0 :=
    correction_zero_of_outside c amp eta _ fun i hi ↦ by
      linarith [c.one_lt_lower i, hi.1, Real.exp_le_one_iff.mpr hy]
  simp only [pulseRatio, hc,
    mainPulse_zero_left (mul_nonpos_of_nonneg_of_nonpos c.lam_pos.le hy), mul_zero, add_zero]

/-- The pulse ratio vanishes after the pulse length. -/
private theorem pulseRatio_zero_late (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.pulseLength ≤ y) : pulseRatio c amp (y, eta) = 0 := by
  have h13 : 13 ≤ c.lam * y := by
    have h := (div_le_iff₀ c.lam_pos).mp hy
    nlinarith
  have hc : correction c amp eta (Real.exp y) = 0 :=
    correction_zero_of_outside c amp eta _ fun i hi ↦ by
      linarith [c.upper_lt_end i, hi.2, Real.exp_le_exp.mpr hy]
  simp only [pulseRatio, hc, mainPulse_zero_right (by linarith : 11 ≤ c.lam * y), mul_zero,
    add_zero]

/-- The axial field `U = k(y)η + E·R_b(y - y_p)`. -/
@[expose] def axial (c : Parameters) (amp : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  initialAxial c.m p + angular c.P c.dropLength c.lam p *
    pulseRatio c amp (p.1 - c.pulseStart, p.2)

/-- The axial field is smooth for smooth `Amp`. -/
theorem axial_contDiff (c : Parameters) {amp : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ amp) : ContDiff ℝ ∞ (axial c amp) :=
  (((dropCoefficient_contDiff c.m_pos).comp contDiff_fst).mul contDiff_snd).add
    ((angular_contDiff c.P c.dropLength c.lam).mul
    ((pulseRatio_contDiff c ha).comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)))

/-- Before the pulse `U = k(y)η`. -/
theorem axial_before_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : y ≤ c.pulseStart) : axial c amp (y, eta) = dropCoefficient c.m y * eta := by
  simp [axial, initialAxial, pulseRatio_zero_early c amp eta (by linarith : y - c.pulseStart ≤ 0)]

/-- During the wait `U = 0`. -/
theorem axial_shaped_wait (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.holdStart ≤ y) (hy' : y ≤ c.pulseStart) : axial c amp (y, eta) = 0 := by
  rw [axial_before_pulse c amp eta hy', dropCoefficient_late c.m_pos]
  · ring
  · dsimp [Parameters.holdStart, Parameters.dropLength] at hy
    linarith

/-- After the pulse `U = 0`. -/
theorem axial_after_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.endpoint ≤ y) : axial c amp (y, eta) = 0 := by
  have hlate : c.pulseLength ≤ y - c.pulseStart := by
    dsimp [Parameters.endpoint] at hy
    linarith
  have hdrop : Real.exp c.m ≤ y := by
    have hB := c.pulseStart_ge_hold
    have hL := c.pulseLength_pos
    dsimp [Parameters.endpoint] at hy
    dsimp [Parameters.holdStart, Parameters.dropLength] at hB
    linarith
  simp [axial, initialAxial, pulseRatio_zero_late c amp eta hlate,
    dropCoefficient_late c.m_pos hdrop]

/-- During the hold `E = A_h f(η) e^{-(1/2 + λ)(y - y_h)}`. -/
theorem angular_shaped_wait (c : Parameters) (eta : ℝ) {y : ℝ}
    (hy : c.holdStart ≤ y) :
    angular c.P c.dropLength c.lam (y, eta) =
      radialAmplitude c.P c.dropLength c.lam c.holdStart * shape eta *
        Real.exp (-(1 / 2 + c.lam) * (y - c.holdStart)) := by
  unfold angular
  rw [radialAmplitude_hold c.dropLength_pos.le (by rfl) hy]
  ring

/-! ## Exact finite radial moments of the pulse -/

/-- The pulse ratio as a function of `x = e^y`. -/
def radialPulse (c : Parameters) (amp : ℝ → ℝ) (eta x : ℝ) : ℝ :=
  amp eta * mainPulse (c.lam * Real.log x) + correction c amp eta x

/-- `radialPulse(e^y) = pulseRatio(y)`. -/
theorem radialPulse_exp (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
    radialPulse c amp eta (Real.exp y) = pulseRatio c amp (y, eta) := by
  simp [radialPulse, pulseRatio]

/-- The radial pulse is continuous on `(0, ∞)`. -/
private theorem radialPulse_continuousOn (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    ContinuousOn (radialPulse c amp eta) (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
    continuousOn_id.log (fun _ hx ↦ ne_of_gt hx)
  exact (continuousOn_const.mul
    (mainPulse_contDiff.continuous.comp_continuousOn (continuousOn_const.mul hlog))).add
    ((LocalizedMomentRepair.repair_contDiff c.exponents c.lower c.upper
      (debt c amp eta)).continuous.continuousOn)

/-- The correction solves the debts on `[1, e^{13/λ}]`. -/
private theorem correction_interval_exact (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) (i : Fin 2) :
    (∫ x in (1 : ℝ)..Real.exp c.pulseLength,
      x ^ c.exponents i * correction c amp eta x) = debt c amp eta i := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact correction_exact c amp eta i
  · intro x hx
    have hc : correction c amp eta x ≠ 0 := by
      intro hzero
      exact hx (by simp [hzero])
    have hs := (LocalizedMomentRepair.repair_tsupport_subset_open
      c.exponents c.lower c.upper (debt c amp eta) c.lower_lt_upper)
      (subset_tsupport _ hc)
    obtain ⟨j, hj⟩ := mem_iUnion.mp hs
    exact ⟨(c.one_lt_lower j).trans hj.1, hj.2.le.trans (c.upper_lt_end j).le⟩

/-- The moment `∫_1^{e^{13/λ}} x^{sᵢ}R_b` of the pulse is `-prefixCoefficientᵢ·η(1 + η²)`. -/
private theorem pulse_moment_exact (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) (i : Fin 2) :
    (∫ x in (1 : ℝ)..Real.exp c.pulseLength,
      x ^ c.exponents i * radialPulse c amp eta x) =
        -(prefixCoefficient c i * eta * (1 + eta ^ 2)) := by
  have hle : 1 ≤ Real.exp c.pulseLength := by
    simpa using Real.exp_le_exp.mpr c.pulseLength_pos.le
  have hpos : ∀ x ∈ Icc (1 : ℝ) (Real.exp c.pulseLength), x ≠ 0 := by grind
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ c.exponents i)
      (Icc 1 (Real.exp c.pulseLength)) :=
    continuousOn_id.rpow_const (fun x hx ↦ Or.inl (hpos x hx))
  have hlog : ContinuousOn Real.log (Icc (1 : ℝ) (Real.exp c.pulseLength)) :=
    continuousOn_id.log hpos
  have hmain : IntervalIntegrable
      (fun x : ℝ ↦ x ^ c.exponents i * (amp eta * mainPulse (c.lam * Real.log x)))
      volume 1 (Real.exp c.pulseLength) :=
    ContinuousOn.intervalIntegrable_of_Icc hle
      (hpow.mul (continuousOn_const.mul
        (mainPulse_contDiff.continuous.comp_continuousOn (continuousOn_const.mul hlog))))
  have hcorr : IntervalIntegrable
      (fun x : ℝ ↦ x ^ c.exponents i * correction c amp eta x)
      volume 1 (Real.exp c.pulseLength) :=
    ContinuousOn.intervalIntegrable_of_Icc hle
      (hpow.mul ((LocalizedMomentRepair.repair_contDiff
        c.exponents c.lower c.upper (debt c amp eta)).continuous.continuousOn))
  calc
    _ = (∫ x in (1 : ℝ)..Real.exp c.pulseLength,
          x ^ c.exponents i * (amp eta * mainPulse (c.lam * Real.log x))) +
        (∫ x in (1 : ℝ)..Real.exp c.pulseLength,
          x ^ c.exponents i * correction c amp eta x) := by
      simp only [radialPulse, mul_add]
      exact intervalIntegral.integral_add hmain hcorr
    _ = amp eta * mainMoment c i + debt c amp eta i := by
      rw [correction_interval_exact]
      congr 1
      unfold mainMoment
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by unfold debt; ring

/-- Reattaching the prefix gives zero total mass and angular moments.
The two components have physical factors `shape η` and `(shape η)^2`. -/
private theorem pulse_closes_prefix (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    prefixM c * eta + momentScale c 0 * shape eta *
      (∫ x in (1 : ℝ)..Real.exp c.pulseLength,
        x ^ c.exponents 0 * radialPulse c amp eta x) = 0 ∧
    prefixJ c * eta * shape eta + momentScale c 1 * (shape eta)^2 *
      (∫ x in (1 : ℝ)..Real.exp c.pulseLength,
        x ^ c.exponents 1 * radialPulse c amp eta x) = 0 := by
  rw [pulse_moment_exact, pulse_moment_exact]
  have hM := (momentScale_pos c 0).ne'
  have hJ := (momentScale_pos c 1).ne'
  simp only [prefixCoefficient, shape, Fin.isValue, reduceIte, one_ne_zero]
  constructor <;> field_simp <;> ring

/-! ## The moments of the combined log-radius profile -/

/-- `∫_B^{B+L} e^{(a+1)(y-B)}R(e^{y-B}) dy = ∫_1^{e^L} x^a R(x) dx`. -/
theorem exp_weight_substitution {R : ℝ → ℝ} (hR : ContinuousOn R (Ioi 0))
    (a B L : ℝ) :
    (∫ y in B..B + L, Real.exp ((a + 1) * (y - B)) * R (Real.exp (y - B))) =
      ∫ x in (1 : ℝ)..Real.exp L, x ^ a * R x := by
  have hpos : ∀ x ∈ (fun y : ℝ ↦ Real.exp (y - B)) '' uIcc B (B + L), 0 < x := by
    rintro x ⟨y, _, rfl⟩
    exact Real.exp_pos _
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ a)
      ((fun y : ℝ ↦ Real.exp (y - B)) '' uIcc B (B + L)) :=
    continuousOn_id.rpow_const (fun x hx ↦ Or.inl (hpos x hx).ne')
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := B) (b := B + L) (f := fun y : ℝ ↦ Real.exp (y - B))
    (f' := fun y : ℝ ↦ Real.exp (y - B)) (g := fun x : ℝ ↦ x ^ a * R x)
    (fun y _ ↦ by simpa using ((hasDerivAt_id y).sub_const B).exp)
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn)
    (hpow.mul (hR.mono (fun x hx ↦ hpos x hx)))
  calc
    _ = ∫ y in B..B + L,
        ((fun x : ℝ ↦ x ^ a * R x) ∘ (fun y : ℝ ↦ Real.exp (y - B))) y *
          Real.exp (y - B) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp only [Function.comp_apply, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      rw [show (a + 1) * (y - B) = (y - B) * a + (y - B) by ring, Real.exp_add]
      ring
    _ = _ := by simpa using hsub

/-- The axial field is smooth in `y`. -/
theorem axial_radial_contDiff (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ axial c amp (y, eta)) := by
  have he : ContDiff ℝ ∞ (fun y ↦ angular c.P c.dropLength c.lam (y, eta)) :=
    (angular_contDiff c.P c.dropLength c.lam).comp (contDiff_id.prodMk contDiff_const)
  have hr : ContDiff ℝ ∞ (fun y ↦ pulseRatio c amp (y - c.pulseStart, eta)) :=
    by
      change ContDiff ℝ ∞ (fun y ↦ amp eta * mainPulse (c.lam * (y - c.pulseStart)) +
        LocalizedMomentRepair.repair c.exponents c.lower c.upper (debt c amp eta)
          (Real.exp (y - c.pulseStart)))
      exact (contDiff_const.mul (mainPulse_contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
        ((LocalizedMomentRepair.repair_contDiff c.exponents c.lower c.upper (debt c amp eta)).comp
          (contDiff_id.sub contDiff_const).exp)
  exact ((dropCoefficient_contDiff c.m_pos).mul contDiff_const).add (he.mul hr)

/-- After the pulse start `E = A_p f(η) e^{-(1/2 + λ)(y - y_p)}`. -/
theorem angular_pulse (c : Parameters) (eta : ℝ) {y : ℝ} (hy : c.pulseStart ≤ y) :
    angular c.P c.dropLength c.lam (y, eta) =
      pulseAmplitude c * shape eta * Real.exp (-(1 / 2 + c.lam) * (y - c.pulseStart)) := by
  unfold angular
  rw [radialAmplitude_hold c.dropLength_pos.le c.pulseStart_ge_hold hy]
  unfold pulseAmplitude
  ring

/-- After the pulse start `U = E·R_b(e^{y - y_p})`. -/
theorem axial_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.pulseStart ≤ y) :
    axial c amp (y, eta) = angular c.P c.dropLength c.lam (y, eta) *
      radialPulse c amp eta (Real.exp (y - c.pulseStart)) := by
  have hdrop : Real.exp c.m ≤ y := by
    have hb := c.pulseStart_ge_hold
    dsimp [Parameters.holdStart, Parameters.dropLength] at hb
    linarith
  simp [axial, initialAxial, dropCoefficient_late c.m_pos hdrop, radialPulse_exp]

/-- During the pulse the mass integrand `e^y U` is `momentScale₀·f(η)` times the power weight times
`R_b`. -/
theorem mass_integrand_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.pulseStart ≤ y) :
    Real.exp y * axial c amp (y, eta) =
      (momentScale c 0 * shape eta) *
        (Real.exp ((c.exponents 0 + 1) * (y - c.pulseStart)) *
          radialPulse c amp eta (Real.exp (y - c.pulseStart))) := by
  rw [axial_pulse c amp eta hy, angular_pulse c eta hy]
  simp only [momentScale, Parameters.exponents, Fin.isValue, reduceIte]
  rw [show (-(1 / 2 + c.lam) + 1) * (y - c.pulseStart) =
    y + -(1 / 2 + c.lam) * (y - c.pulseStart) - c.pulseStart by ring, Real.exp_sub (y + _),
    Real.exp_add]
  field_simp

/-- During the pulse the angular integrand `√2 e^{3y/2}EU` is `momentScale₁·f(η)²` times the power
weight times `R_b`. -/
private theorem angular_integrand_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.pulseStart ≤ y) :
    Real.sqrt 2 * Real.exp (3 * y / 2) * angular c.P c.dropLength c.lam (y, eta) *
        axial c amp (y, eta) =
      (momentScale c 1 * (shape eta)^2) *
        (Real.exp ((c.exponents 1 + 1) * (y - c.pulseStart)) *
          radialPulse c amp eta (Real.exp (y - c.pulseStart))) := by
  rw [axial_pulse c amp eta hy, angular_pulse c eta hy]
  simp only [momentScale, Parameters.exponents, Fin.isValue, reduceIte, one_ne_zero]
  rw [show (-(1 / 2 + 2 * c.lam) + 1) * (y - c.pulseStart) = 3 * y / 2 +
    (-(1 / 2 + c.lam) * (y - c.pulseStart) + -(1 / 2 + c.lam) * (y - c.pulseStart)) -
      3 * c.pulseStart / 2 by ring, Real.exp_sub (3 * y / 2 + _), Real.exp_add (3 * y / 2),
    Real.exp_add]
  field_simp

/-- `X=e^y`; the first term is the exact mass of the ideal prefix `0<X≤1`. -/
@[expose] def massMoment (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  4 * eta + ∫ t in (0 : ℝ)..y, Real.exp t * axial c amp (t, eta)

/-- The first term integrates `U H` over the ideal prefix `0<X≤1`. -/
@[expose] def angularMoment (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  (5 / 2) * Real.sqrt 2 * c.P * eta * shape eta +
    ∫ t in (0 : ℝ)..y,
      Real.sqrt 2 * Real.exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
        axial c amp (t, eta)

/-- At the pulse start `M = prefixM·η`. -/
theorem massMoment_at_pulseStart (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    massMoment c amp eta c.pulseStart = prefixM c * eta := by
  have hI : (∫ t in (0 : ℝ)..c.pulseStart, Real.exp t * axial c amp (t, eta)) =
      (∫ t in (0 : ℝ)..c.pulseStart, Real.exp t * dropCoefficient c.m t) * eta := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [axial_before_pulse c amp eta ((uIcc_of_le c.pulseStart_pos.le ▸ ht).2)]
    ring
  unfold massMoment prefixM
  rw [hI]
  ring

/-- At the pulse start `J = prefixJ·ηf(η)`. -/
private theorem angularMoment_at_pulseStart (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    angularMoment c amp eta c.pulseStart = prefixJ c * eta * shape eta := by
  have hI : (∫ t in (0 : ℝ)..c.pulseStart,
      Real.sqrt 2 * Real.exp (3 * t / 2) * angular c.P c.dropLength c.lam (t, eta) *
        axial c amp (t, eta)) =
      (∫ t in (0 : ℝ)..c.pulseStart,
        Real.sqrt 2 * Real.exp (3 * t / 2) *
          radialAmplitude c.P c.dropLength c.lam t * dropCoefficient c.m t) *
          (eta * shape eta) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [axial_before_pulse c amp eta ((uIcc_of_le c.pulseStart_pos.le ▸ ht).2)]
    unfold angular
    ring
  unfold angularMoment prefixJ
  rw [hI]
  ring

/-- The correction vanishes on the main pulse `y ≤ 11/λ`. -/
theorem correction_zero_on_main_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ)
    {y : ℝ} (hy : y ≤ 11 / c.lam) : correction c amp eta (Real.exp y) = 0 := by
  apply correction_zero_of_outside
  intro i hi
  have hey := Real.exp_le_exp.mpr hy
  linarith [c.main_end_lt_lower i, hi.1]

/-- On the ideal prefix `U = 4η`. -/
theorem axial_ideal (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ} (hy : y ≤ 0) :
    axial c amp (y, eta) = 4 * eta := by
  rw [axial_before_pulse c amp eta (hy.trans c.pulseStart_pos.le),
    dropCoefficient_early c.m (by linarith)]

/-- An integrand that after the pulse start is `K` times the weighted pulse integrand splits at the
pulse start into its prefix and `K` times the `i`-th pulse moment. -/
private theorem integral_endpoint_split (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) (i : Fin 2)
    {F : ℝ → ℝ} (hF : Continuous F) (K : ℝ)
    (hpulse : ∀ t, c.pulseStart ≤ t → F t = K * (Real.exp ((c.exponents i + 1) *
      (t - c.pulseStart)) * radialPulse c amp eta (Real.exp (t - c.pulseStart)))) :
    ∫ t in (0 : ℝ)..c.endpoint, F t = (∫ t in (0 : ℝ)..c.pulseStart, F t) +
      K * ∫ x in (1 : ℝ)..Real.exp c.pulseLength, x ^ c.exponents i * radialPulse c amp eta x := by
  have hle : c.pulseStart ≤ c.pulseStart + c.pulseLength :=
    le_add_of_nonneg_right c.pulseLength_pos.le
  rw [show c.endpoint = c.pulseStart + c.pulseLength from rfl,
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 c.pulseStart)
      (hF.intervalIntegrable c.pulseStart _),
    ← exp_weight_substitution (radialPulse_continuousOn c amp eta) (c.exponents i) c.pulseStart
      c.pulseLength, ← intervalIntegral.integral_const_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun t ht ↦
    hpulse t (uIcc_of_le hle ▸ ht).1)

/-- At the end of the pulse `M = 0`. -/
theorem massMoment_endpoint (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    massMoment c amp eta c.endpoint = 0 := by
  have hF : Continuous (fun t ↦ Real.exp t * axial c amp (t, eta)) :=
    Real.continuous_exp.mul (axial_radial_contDiff c amp eta).continuous
  have h := massMoment_at_pulseStart c amp eta
  rw [massMoment] at h ⊢
  rw [integral_endpoint_split c amp eta 0 hF _ fun t ht ↦ mass_integrand_pulse c amp eta ht]
  linear_combination h + (pulse_closes_prefix c amp eta).1

/-- The angular moment integrand is continuous. -/
private theorem angular_integrand_continuous (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    Continuous (fun t ↦ Real.sqrt 2 * Real.exp (3 * t / 2) *
      angular c.P c.dropLength c.lam (t, eta) * axial c amp (t, eta)) :=
  ((continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).div_const 2))).mul
    ((angular_contDiff c.P c.dropLength c.lam).comp
      (contDiff_id.prodMk contDiff_const)).continuous).mul
    (axial_radial_contDiff c amp eta).continuous

/-- At the end of the pulse `J = 0`. -/
theorem angularMoment_endpoint (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) :
    angularMoment c amp eta c.endpoint = 0 := by
  have h := angularMoment_at_pulseStart c amp eta
  rw [angularMoment] at h ⊢
  rw [integral_endpoint_split c amp eta 1 (angular_integrand_continuous c amp eta) _
    fun t ht ↦ angular_integrand_pulse c amp eta ht]
  linear_combination h + (pulse_closes_prefix c amp eta).2

/-- After the pulse `M = 0`. -/
theorem massMoment_after_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.endpoint ≤ y) : massMoment c amp eta y = 0 := by
  have hF : Continuous (fun t ↦ Real.exp t * axial c amp (t, eta)) :=
    Real.continuous_exp.mul (axial_radial_contDiff c amp eta).continuous
  have h := massMoment_endpoint c amp eta
  rw [massMoment] at h ⊢
  rwa [integral_stops hF hy fun t ht ↦ by simp only [axial_after_pulse c amp eta ht, mul_zero]]

/-- After the pulse `J = 0`. -/
theorem angularMoment_after_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ) {y : ℝ}
    (hy : c.endpoint ≤ y) : angularMoment c amp eta y = 0 := by
  have h := angularMoment_endpoint c amp eta
  rw [angularMoment] at h ⊢
  rwa [integral_stops (angular_integrand_continuous c amp eta) hy
    fun t ht ↦ by simp only [axial_after_pulse c amp eta ht, mul_zero]]

/-- The wait `60 log(1/λ)` of (A.9) is a valid instance. -/
def paperParameters (P m lam : ℝ) (hP : 0 < P) (hm : 0 < m)
    (hlam : 0 < lam) (hlam' : lam < 1 / 10) : Parameters where
  P := P
  m := m
  lam := lam
  wait := 60 * Real.log (1 / lam)
  P_pos := hP
  m_pos := hm
  lam_pos := hlam
  lam_lt := hlam'
  wait_gt := by
    have h := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hlam)
    simp only [one_div, inv_inv] at h ⊢
    nlinarith

end NavierStokes.OutgoingSchedule
