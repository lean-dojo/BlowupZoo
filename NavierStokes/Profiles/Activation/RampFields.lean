/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Activation.Stocks
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The ramp fields of the reference continuation

The last two ramps of Proposition B.5 continue the reference profile from the first activation
collar to `X_i = 110`. In the log radius `y = log(X/X₀)` the fields follow (B.26):
`∂_y log φ = -κ p_{1,r}/2` and `D_X U = -κ X n_{s,r}/2`, with the reference lag stocks as
coefficients and `κ = 1 - eₐ`. At `X_b = 100` the axial slope is cut off by a smooth factor,
and then the angular slope is interpolated to `-2/5`, so that `a = 4/5` and `D_X U = 0` at
`X_i`. Every field is defined by an integral, including at the joins. The fields have
controlled parameter jets, and for the natural profiles they agree with the natural axis fields
up to the analytic endpoint and solve the radial equations of the activation.

## Main definitions

* `integrate`: the primitive of a slope in the log radius with a prescribed initial value.
* `StockReference`: a reference profile on a parameter set with positive amplitude.
* `StockReference.logAmplitude`, `StockReference.axialVelocity`: the continued `log φ` and `U`.
* `ofNatural`: the stock reference given by the natural profiles.
* `physicalProfiles`: the continued profiles `(φ, U)` in physical variables.

## Main results

* `physical_fields_natural`: up to the analytic endpoint the continued fields are natural.
* `physical_radial_equations`: the continued fields solve the log-clock equations.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.5: the fields (B.26), the axial cutoff at `X_b` and the interpolation
  of `a` to 4/5 before `X_i`.
-/

public section

noncomputable section

namespace NavierStokes.TransitionRamp

open Set Filter MeasureTheory ProfileHistories StressActivation
open scoped Topology ContDiff

/-- The smooth step `σ((y - b) / w)` of (A.5), rising from 0 at `y = b` to 1 at `y = b + w`. -/
noncomputable def step (b w y : ℝ) : ℝ := OutgoingSchedule.sigma ((y - b) / w)

/-- The translated step is smooth. -/
private theorem step_smooth (b w : ℝ) : ContDiff ℝ ∞ (step b w) :=
  OutgoingSchedule.sigma_contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)

/-- The translated step takes values in `[0, 1]`. -/
theorem step_mem (b w y : ℝ) : step b w y ∈ Icc (0 : ℝ) 1 :=
  ⟨OutgoingSchedule.sigma_nonneg _, OutgoingSchedule.sigma_le_one _⟩

/-- The complementary step `1 - σ((y - b) / w)` also takes values in `[0, 1]`. -/
private theorem one_sub_step_mem (b w y : ℝ) : 1 - step b w y ∈ Icc (0 : ℝ) 1 := by
  have := step_mem b w y
  constructor <;> linarith [this.1, this.2]

/-- The translated step vanishes for `y ≤ b`. -/
theorem step_zero {b w y : ℝ} (hw : 0 < w) (hy : y ≤ b) : step b w y = 0 :=
  OutgoingSchedule.sigma_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hw.le)

/-- The translated step equals 1 for `y ≥ b + w`. -/
theorem step_one {b w y : ℝ} (hw : 0 < w) (hy : b + w ≤ y) : step b w y = 1 :=
  OutgoingSchedule.sigma_one ((le_div_iff₀ hw).mpr (by linarith))

/-- After the activation width `T`, the shear factor `κ = 1 - eₐ` has settled at its retained value
`κ`. -/
theorem damping_eq_constant {T : ℝ} (hT : 0 < T) (κ : ℝ) {y : ℝ} (hy : T ≤ y) :
    damping T κ y = κ := by
  rw [damping, activation, OutgoingSchedule.sigma_one ((le_div_iff₀ hT).mpr (by simpa))]
  ring

/-- For `κ ∈ [0, 1]` the shear factor `1 - eₐ` stays in `[0, 1]`. -/
private theorem damping_mem (T : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    damping T κ y ∈ Icc (0 : ℝ) 1 := by
  have h0 := activation_nonneg T κ y hκ.2
  have h1 := activation_le_one T κ y hκ
  constructor <;> dsimp only [damping] <;> linarith

/-- The primitive `(y, η) ↦ initial(η) + ∫₀^y slope(t, η) dt` in the logarithmic radial coordinate
`y = log(X/X₀)`, with the value at `y = 0` prescribed separately. -/
@[expose] noncomputable def integrate (initial : ℝ → ℝ) (slope : Field) : Field :=
  fun p ↦ initial p.2 + primitive slope p

/-- The primitive of a smooth slope with a smooth initial value is smooth on the logarithmic domain.
-/
private theorem integrate_smooth {J : Set ℝ} (hJ : IsOpen J) {initial : ℝ → ℝ} {slope : Field}
    (hi : ContDiffOn ℝ ∞ initial J)
    (hs : ContDiffOn ℝ ∞ slope (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (integrate initial slope) (logDomain J hJ).carrier :=
  (hi.comp contDiffOn_snd (fun _ ↦ And.right)).add (primitive_smooth (logDomain J hJ) hs)

/-- The radial derivative of the primitive is its slope: `∂_y integrate(y, η) = slope(y, η)`. -/
private theorem integrate_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) (initial : ℝ → ℝ) {slope : Field}
    (hs : ContDiffOn ℝ ∞ slope (logDomain J hJ).carrier) (y : ℝ) {η : ℝ} (hη : η ∈ J) :
    HasDerivAt (fun x ↦ integrate initial slope (x, η)) (slope (y, η)) y := by
  simpa only [integrate, zero_add] using (hasDerivAt_const y (initial η)).fun_add
    (primitive_hasDerivAt (logDomain J hJ) hs (p := (y, η)) ⟨mem_univ _, hη⟩)

/-- Two slopes that agree for `t ≤ c`, with `c ≥ 0`, give the same primitive up to `y = c`. -/
private theorem integrate_congr_of_le {initial : ℝ → ℝ} {slope₁ slope₂ : Field} {c : ℝ} (hc : 0 ≤ c)
    {p : Point} (he : ∀ t ≤ c, slope₁ (t, p.2) = slope₂ (t, p.2)) (hp : p.1 ≤ c) :
    integrate initial slope₁ p = integrate initial slope₂ p := by
  unfold integrate primitive
  congr 1
  exact intervalIntegral.integral_congr fun t ht ↦
    he t ((mem_uIcc.mp ht).elim (fun h ↦ h.2.trans hp) (fun h ↦ h.2.trans hc))

/-- The slope `-κ(y) s / 2` of (B.26), where `κ = 1 - eₐ` is the shear factor and `s` a reference
lag stock (`p_{1,r}` or `X n_{s,r}`). The stock is used even where the reference derivative has
already been cut to zero. -/
@[expose] noncomputable def baseSlope (T κ : ℝ) (stock : Field) : Field :=
  fun p ↦ -(damping T κ p.1 * stock p) / 2

/-- The slope of `log φ`: the base slope `-κ p_{1,r}/2`, interpolated by the step on
`[b + w₁, b + w₁ + w₂]` to the constant `-2/5 = -a/2` with `a = 4/5`. -/
@[expose] noncomputable def angularSlope (T κ b w₁ w₂ : ℝ) (stock : Field) : Field :=
  fun p ↦ (1 - step (b + w₁) w₂ p.1) * baseSlope T κ stock p -
    (2 / 5 : ℝ) * step (b + w₁) w₂ p.1

/-- The slope of `U`: the base slope `-κ X n_{s,r}/2`, multiplied by the cutoff `β = 1 - σ` that
turns it off on `[b, b + w₁]`. -/
@[expose] noncomputable def axialSlope (T κ b w₁ : ℝ) (stock : Field) : Field :=
  fun p ↦ (1 - step b w₁ p.1) * baseSlope T κ stock p

/-- The base slope is smooth wherever its stock is. -/
private theorem baseSlope_smooth (T κ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (baseSlope T κ stock) (logDomain J hJ).carrier :=
  ((((damping_smooth T κ).comp contDiff_fst).contDiffOn.mul hs).neg).div_const 2

/-- The angular slope is smooth wherever its stock is. -/
private theorem angularSlope_smooth (T κ b w₁ w₂ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (angularSlope T κ b w₁ w₂ stock) (logDomain J hJ).carrier :=
  (contDiffOn_const.sub ((step_smooth (b + w₁) w₂).comp contDiff_fst).contDiffOn).mul
    (baseSlope_smooth T κ hJ hs) |>.sub
      (contDiffOn_const.mul ((step_smooth (b + w₁) w₂).comp contDiff_fst).contDiffOn)

/-- The axial slope is smooth wherever its stock is. -/
private theorem axialSlope_smooth (T κ b w₁ : ℝ) {J : Set ℝ} (hJ : IsOpen J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) :
    ContDiffOn ℝ ∞ (axialSlope T κ b w₁ stock) (logDomain J hJ).carrier :=
  (contDiffOn_const.sub ((step_smooth b w₁).comp contDiff_fst).contDiffOn).mul
    (baseSlope_smooth T κ hJ hs)

/-- Before the angular interpolation starts, the angular slope is the base slope. -/
theorem angularSlope_before {T κ b w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (stock : Field)
    {p : Point} (hp : p.1 ≤ b + w₁) :
    angularSlope T κ b w₁ w₂ stock p = baseSlope T κ stock p := by
  simp only [angularSlope, step_zero hw₂ hp, sub_zero, one_mul, mul_zero]

/-- Before the axial cutoff starts, the axial slope is the base slope. -/
theorem axialSlope_before {T κ b w₁ : ℝ} (hw₁ : 0 < w₁) (stock : Field)
    {p : Point} (hp : p.1 ≤ b) :
    axialSlope T κ b w₁ stock p = baseSlope T κ stock p := by
  simp only [axialSlope, step_zero hw₁ hp, sub_zero, one_mul]

/-- The logarithm of the angular amplitude, `log φ`, obtained by integrating the angular slope. -/
@[expose] noncomputable def logField (T κ b w₁ w₂ : ℝ) (initial : ℝ → ℝ) (stock : Field) : Field :=
  integrate initial (angularSlope T κ b w₁ w₂ stock)

/-- The axial velocity `U`, obtained by integrating the axial slope, which switches off at `b`. -/
@[expose] noncomputable def axialField (T κ b w₁ : ℝ) (initial : ℝ → ℝ) (stock : Field) : Field :=
  integrate initial (axialSlope T κ b w₁ stock)

/-- If the slope is the constant `c` after `a`, the primitive is affine there:
`F(y) = F(a) + (y - a) c`. -/
private theorem integrate_affine_after {J : Set ℝ} (hJ : IsOpen J) (initial : ℝ → ℝ) {slope : Field}
    (hs : ContDiffOn ℝ ∞ slope (logDomain J hJ).carrier) {a y c η : ℝ}
    (hay : a ≤ y) (hη : η ∈ J) (hc : ∀ t, a ≤ t → slope (t, η) = c) :
    integrate initial slope (y, η) = integrate initial slope (a, η) + (y - a) * c := by
  have hd : ∀ t ∈ uIcc a y, HasDerivAt (fun x ↦ integrate initial slope (x, η)) c t := by
    intro t ht
    rw [← hc t ((uIcc_of_le hay ▸ ht).1)]
    exact integrate_hasDerivAt hJ initial hs t hη
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

/-- After the angular interpolation, `log φ` decreases linearly with slope `2/5`. -/
theorem logField_hold {T κ b w₁ w₂ : ℝ} (hw₂ : 0 < w₂) {J : Set ℝ} (hJ : IsOpen J)
    (initial : ℝ → ℝ) {stock : Field} (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier)
    {a y η : ℝ} (ha : b + w₁ + w₂ ≤ a) (hay : a ≤ y) (hη : η ∈ J) :
    logField T κ b w₁ w₂ initial stock (y, η) =
      logField T κ b w₁ w₂ initial stock (a, η) - (2 / 5 : ℝ) * (y - a) := by
  unfold logField
  convert! integrate_affine_after hJ initial (angularSlope_smooth T κ b w₁ w₂ hJ hs)
    hay hη (c := -(2 / 5)) (fun t ht ↦ by
      simp only [angularSlope, step_one hw₂ (ha.trans ht), sub_self, zero_mul, mul_one, zero_sub])
    using 1
  ring

/-- A primitive from `0` does not change on an interval where the integrand vanishes (both sides are
`0` when the integrand is not integrable). -/
private theorem integral_eq_of_eq_zero_on {f : ℝ → ℝ} {a y : ℝ} (hay : a ≤ y)
    (hf : ∀ t ∈ Icc a y, f t = 0) : ∫ t in (0 : ℝ)..y, f t = ∫ t in (0 : ℝ)..a, f t := by
  have hay' : IntervalIntegrable f volume a y :=
    (intervalIntegrable_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ hf t
      (Ioc_subset_Icc_self (by rwa [uIoc_of_le hay] at ht)))).2 intervalIntegrable_const
  have hz : ∫ t in a..y, f t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun t ht ↦ hf t (by rwa [uIcc_of_le hay] at ht)), intervalIntegral.integral_zero]
  by_cases hi : IntervalIntegrable f volume 0 a
  · rw [← intervalIntegral.integral_add_adjacent_intervals hi hay', hz, add_zero]
  · have hi' : ¬ IntervalIntegrable f volume 0 y := fun h ↦ hi (h.trans hay'.symm)
    rw [intervalIntegral.integral_undef hi, intervalIntegral.integral_undef hi']

/-- After the axial cutoff, `U` is held at its value at the end of the cutoff. -/
theorem axialField_hold {T κ b w₁ : ℝ} (hw₁ : 0 < w₁)
    (initial : ℝ → ℝ) {stock : Field} {a y η : ℝ} (ha : b + w₁ ≤ a) (hay : a ≤ y) :
    axialField T κ b w₁ initial stock (y, η) = axialField T κ b w₁ initial stock (a, η) := by
  simp only [axialField, integrate]
  congr 1
  exact integral_eq_of_eq_zero_on hay fun t ht ↦ by
    simp only [axialSlope, step_one hw₁ (ha.trans ht.1), sub_self, zero_mul]

/-- A reference profile on the parameter set `J`, with the logarithmic chart `X = X₀ e^y` staying in
its domain and `φ > 0` along it. The two integral controls are defined from its lag stocks. -/
structure StockReference (J : Set ℝ) where
  /-- The exponent `h`, which enters the axis coefficient `L = 1 - 2 h η ^ 2`. -/
  exponent : ℝ
  /-- The base radius `X₀` of the logarithmic chart. -/
  radius0 : ℝ
  /-- The reference radius is positive. -/
  radius0_pos : 0 < radius0
  /-- The radial domain of the reference profile. -/
  domain : RadialDomain
  /-- The reference profile fields and histories. -/
  profiles : Profiles domain
  /-- Every logarithmic radius over the parameter interval lies in the profile domain. -/
  log_mem : ∀ y η, η ∈ J → (radius radius0 y, η) ∈ domain.carrier
  /-- The reference f profile is positive at every such logarithmic radius. -/
  f_pos : ∀ y η, η ∈ J → 0 < profiles.f (radius radius0 y, η)
  /-- The axis coefficient L is nonzero throughout the parameter interval. -/
  L_ne_zero : ∀ η ∈ J, NaturalAxisData.L exponent η ≠ 0

namespace StockReference

variable {J : Set ℝ} (R : StockReference J)

/-- The logarithmic chart `(y, η) ↦ (X₀ e^y, η)`. -/
@[expose] noncomputable def chart (p : Point) : Point := (radius R.radius0 p.1, p.2)

/-- The logarithmic chart is smooth. -/
private theorem chart_smooth : ContDiff ℝ ∞ R.chart :=
  ((radius_smooth R.radius0).comp contDiff_fst).prodMk contDiff_snd

/-- The chart takes values at positive radius. -/
theorem chart_radius_pos (p : Point) : 0 < (R.chart p).1 :=
  mul_pos R.radius0_pos (Real.exp_pos _)

/-- The angular lag stock `p_{1,r}` of the reference, read in the logarithmic chart. -/
@[expose] noncomputable def angularStock : Field := fun p ↦
  ActivationStocks.profileStockOne R.profiles R.exponent (R.chart p)

/-- The axial lag stock `X n_{s,r} = X N_{s,r} / L`, including the radial factor of the axial
equation. -/
@[expose] noncomputable def axialStock : Field := fun p ↦
  (R.chart p).1 * R.profiles.axialLag R.exponent (R.chart p) /
    NaturalAxisData.L R.exponent p.2

/-- The initial value `log φ(X₀, η)` of the log amplitude. -/
@[expose] noncomputable def initialLog (η : ℝ) : ℝ := Real.log (R.profiles.f (R.radius0, η))
/-- The initial value `U(X₀, η)` of the axial velocity. -/
@[expose] noncomputable def initialU (η : ℝ) : ℝ := R.profiles.U (R.radius0, η)

/-- The axial coefficient `L(η)` is smooth. -/
theorem L_contDiff (h : ℝ) : ContDiff ℝ ∞ (NaturalAxisData.L h) := by
  unfold NaturalAxisData.L
  fun_prop

/-- The angular stock is smooth on the logarithmic domain. -/
theorem angularStock_smooth (hJ : IsOpen J) :
    ContDiffOn ℝ ∞ R.angularStock (logDomain J hJ).carrier := by
  intro p hp
  have hm := R.log_mem p.1 p.2 hp.2
  have hf := R.f_pos p.1 p.2 hp.2
  have hx := R.chart_radius_pos p
  have hlag := (R.profiles.angularLag_smoothAt R.exponent hm hx.ne'
    (R.profiles.H_ne_zero hx.ne' hf.ne')).comp p R.chart_smooth.contDiffAt
  exact ((R.chart_smooth.contDiffAt.fst.mul hlag).div
    ((L_contDiff R.exponent).comp contDiff_snd).contDiffAt (R.L_ne_zero p.2 hp.2)).contDiffWithinAt

/-- The axial stock is smooth on the logarithmic domain. -/
theorem axialStock_smooth (hJ : IsOpen J) :
    ContDiffOn ℝ ∞ R.axialStock (logDomain J hJ).carrier := by
  intro p hp
  have hlag := (R.profiles.axialLag_smoothAt R.exponent (R.log_mem p.1 p.2 hp.2)
    (R.chart_radius_pos p).ne').comp p R.chart_smooth.contDiffAt
  exact ((R.chart_smooth.contDiffAt.fst.mul hlag).div
    ((L_contDiff R.exponent).comp contDiff_snd).contDiffAt (R.L_ne_zero p.2 hp.2)).contDiffWithinAt

/-- The initial log amplitude is smooth in the parameter. -/
theorem initialLog_smooth : ContDiffOn ℝ ∞ R.initialLog J := by
  intro η hη
  have hm : (R.radius0, η) ∈ R.domain.carrier := by
    simpa only [radius, Real.exp_zero, mul_one] using R.log_mem 0 η hη
  have hf : 0 < R.profiles.f (R.radius0, η) := by
    simpa only [radius, Real.exp_zero, mul_one] using R.f_pos 0 η hη
  exact (((R.profiles.f_smooth.contDiffAt (R.domain.isOpen.mem_nhds hm)).comp η
    (contDiffAt_const.prodMk contDiffAt_id)).log hf.ne').contDiffWithinAt

/-- The initial axial velocity is smooth in the parameter. -/
theorem initialU_smooth : ContDiffOn ℝ ∞ R.initialU J := by
  intro η hη
  have hm : (R.radius0, η) ∈ R.domain.carrier := by
    simpa only [radius, Real.exp_zero, mul_one] using R.log_mem 0 η hη
  exact ((R.profiles.U_smooth.contDiffAt (R.domain.isOpen.mem_nhds hm)).comp η
    (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- The log time `log(X_b / X₀)` of the radius `X_b = 100`, where the axial cutoff starts. -/
@[expose] noncomputable def bigTime : ℝ := Real.log (100 / R.radius0)
/-- The log time `log(X_i / X₀)` of the endpoint `X_i = 110` of the continuation. -/
@[expose] noncomputable def finalTime : ℝ := Real.log (110 / R.radius0)

/-- The continued `log φ`, with the axial cutoff starting at `X_b` and the angular interpolation
right after it. -/
@[expose] noncomputable def logAmplitude (T κ w₁ w₂ : ℝ) : Field :=
  logField T κ R.bigTime w₁ w₂ R.initialLog R.angularStock

/-- The continued `U`, whose slope is cut off on `[log(X_b/X₀), log(X_b/X₀) + w₁]`. -/
@[expose] noncomputable def axialVelocity (T κ w₁ : ℝ) : Field :=
  axialField T κ R.bigTime w₁ R.initialU R.axialStock

/-- The continued log amplitude is smooth. -/
theorem logAmplitude_smooth (hJ : IsOpen J) (T κ w₁ w₂ : ℝ) :
    ContDiffOn ℝ ∞ (R.logAmplitude T κ w₁ w₂) (logDomain J hJ).carrier :=
  integrate_smooth hJ R.initialLog_smooth
    (angularSlope_smooth T κ R.bigTime w₁ w₂ hJ (R.angularStock_smooth hJ))

/-- The continued axial velocity is smooth. -/
theorem axialVelocity_smooth (hJ : IsOpen J) (T κ w₁ : ℝ) :
    ContDiffOn ℝ ∞ (R.axialVelocity T κ w₁) (logDomain J hJ).carrier :=
  integrate_smooth hJ R.initialU_smooth
    (axialSlope_smooth T κ R.bigTime w₁ hJ (R.axialStock_smooth hJ))

end StockReference

/-! ## Parameter jets of the integral controls -/

/-- The `n`-th parameter derivative `∂_ηⁿ F`, iterated from `parameterPartial`. -/
@[expose] noncomputable def parameterJet : ℕ → Field → Field
  | 0, F => F
  | n + 1, F => parameterPartial (parameterJet n F)

/-- Parameter jets of a smooth field are smooth. -/
private theorem parameterJet_smooth {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (n : ℕ) :
    ContDiffOn ℝ ∞ (parameterJet n F) (logDomain J hJ).carrier := by
  induction n with
  | zero => exact hF
  | succ n ih => exact parameterPartial_smooth (logDomain J hJ) ih

/-- The parameter jet agrees with the iterated derivative of the parameter slice. -/
theorem parameterJet_eq_iteratedDeriv {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (n : ℕ) {p : Point} (hp : p.2 ∈ J) :
    parameterJet n F p = iteratedDeriv n (fun η ↦ F (p.1, η)) p.2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have he : (fun η ↦ parameterJet n F (p.1, η)) =ᶠ[𝓝 p.2]
        iteratedDeriv n (fun η ↦ F (p.1, η)) := by
      filter_upwards [hJ.mem_nhds hp] with η hη
      exact ih hη
    rw [parameterJet, iteratedDeriv_succ]
    exact (parameterPartial_hasDerivAt (logDomain J hJ) (parameterJet_smooth hJ hF n)
      (p := p) ⟨mem_univ _, hp⟩).deriv.symm.trans he.deriv_eq

/-- Fields agreeing on `ℝ × J` have the same parameter derivative there, since `J` is open. -/
private theorem parameterPartial_congr {J : Set ℝ} (hJ : IsOpen J) {F G : Field}
    (he : ∀ p, p.2 ∈ J → F p = G p) {p : Point} (hp : p.2 ∈ J) :
    parameterPartial F p = parameterPartial G p := by
  have hev : F =ᶠ[𝓝 p] G := by
    filter_upwards [continuousAt_snd.eventually (hJ.mem_nhds hp)] with q hq
    exact he q hq
  exact congrArg (fun A : Point →L[ℝ] ℝ ↦ A (0, 1)) hev.fderiv_eq

/-- Parameter differentiation commutes with radial integration: `∂_ηⁿ ∫₀^y F = ∫₀^y ∂_ηⁿ F`. -/
private theorem parameterJet_primitive {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (n : ℕ) {p : Point} (hp : p.2 ∈ J) :
    parameterJet n (primitive F) p = primitive (parameterJet n F) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [parameterJet,
      parameterPartial_congr hJ (fun q hq ↦ ih hq) hp,
      parameterPartial_primitive (logDomain J hJ) (parameterJet_smooth hJ hF n)
        (p := p) ⟨mem_univ _, hp⟩]
    rfl

/-- A factor depending only on the radius passes through parameter jets. -/
private theorem parameterJet_mul_radial {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ)
    {p : Point} (hp : p.2 ∈ J) :
    parameterJet n (fun q ↦ g q.1 * F q) p = g p.1 * parameterJet n F p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [parameterJet, parameterPartial_congr hJ
      (fun q hq ↦ ih hq) hp]
    have hd := (parameterPartial_hasDerivAt (logDomain J hJ) (parameterJet_smooth hJ hF n)
      (p := p) ⟨mem_univ _, hp⟩).const_mul (g p.1)
    exact (parameterPartial_hasDerivAt (logDomain J hJ)
      ((hg.comp contDiff_fst).contDiffOn.mul (parameterJet_smooth hJ hF n))
        (p := p) ⟨mem_univ _, hp⟩).unique hd

/-- Parameter jets are additive. -/
private theorem parameterJet_sub {J : Set ℝ} (hJ : IsOpen J) {F G : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier)
    (hG : ContDiffOn ℝ ∞ G (logDomain J hJ).carrier) (n : ℕ)
    {p : Point} (hp : p.2 ∈ J) :
    parameterJet n (fun q ↦ F q - G q) p = parameterJet n F p - parameterJet n G p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [parameterJet, parameterPartial_congr hJ (fun q hq ↦ ih hq) hp]
    exact (parameterPartial_hasDerivAt (logDomain J hJ)
      ((parameterJet_smooth hJ hF n).sub (parameterJet_smooth hJ hG n))
        (p := p) ⟨mem_univ _, hp⟩).unique
      ((parameterPartial_hasDerivAt (logDomain J hJ) (parameterJet_smooth hJ hF n)
        (p := p) ⟨mem_univ _, hp⟩).sub
        (parameterPartial_hasDerivAt (logDomain J hJ) (parameterJet_smooth hJ hG n)
          (p := p) ⟨mem_univ _, hp⟩))

/-- A radial function has no positive parameter jets. -/
private theorem parameterJet_radial {J : Set ℝ} (hJ : IsOpen J) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) {p : Point} (hp : p.2 ∈ J) :
    parameterJet n (fun q ↦ g q.1) p = if n = 0 then g p.1 else 0 := by
  rw [parameterJet_eq_iteratedDeriv hJ (F := fun q ↦ g q.1)
    (hg.comp contDiff_fst).contDiffOn n hp]
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, iteratedDeriv_succ']
    rw [show deriv (fun _ : ℝ ↦ g p.1) = (fun _ ↦ 0) by funext x; exact deriv_const x _]
    exact iteratedDeriv_fun_const_zero

/-- A bound `|F| ≤ M` on `[a, b]` gives `|∫_a^b F| ≤ M (b - a)`. -/
private theorem integral_norm_bound {F : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, |F t| ≤ M) : |∫ t in a..b, F t| ≤ M * (b - a) := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := F) fun t ht ↦
      hb t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))

/-- A modification vanishing on `[0, a]` and bounded by `M` changes `∫₀^y` by at most `M w` for
`y ≤ a + w`: only the traversed part of its ramp counts. -/
private theorem late_layer_bound {F : ℝ → ℝ} (hF : Continuous F) {a y w M : ℝ}
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hyw : y ≤ a + w) (hw : 0 ≤ w) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0 : ℝ) y, |F t| ≤ M)
    (hz : ∀ t ∈ Icc (0 : ℝ) a, F t = 0) :
    |∫ t in (0 : ℝ)..y, F t| ≤ M * w := by
  by_cases hya : y ≤ a
  · rw [(intervalIntegral.integral_congr fun t ht ↦ hz t ⟨(uIcc_of_le hy ▸ ht).1,
      (uIcc_of_le hy ▸ ht).2.trans hya⟩).trans intervalIntegral.integral_zero, abs_zero]
    exact mul_nonneg hM hw
  · push Not at hya
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 a)
      (hF.intervalIntegrable a y), (intervalIntegral.integral_congr fun t ht ↦
        hz t (uIcc_of_le ha ▸ ht)).trans intervalIntegral.integral_zero, zero_add]
    exact (integral_norm_bound hya.le fun t ht ↦ hb t ⟨ha.trans ht.1, ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (by linarith) hM)

/-- Parameter jets of the base slope: `∂_ηⁿ(-κ s/2) = -κ ∂_ηⁿ s / 2`. -/
private theorem parameterJet_baseSlope {J : Set ℝ} (hJ : IsOpen J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) (T κ : ℝ) (n : ℕ)
    {p : Point} (hp : p.2 ∈ J) :
    parameterJet n (baseSlope T κ stock) p = -(damping T κ p.1 * parameterJet n stock p) / 2 := by
  have he : baseSlope T κ stock = fun q ↦ (-(damping T κ q.1) / 2) * stock q := by cas
  rw [he, parameterJet_mul_radial hJ hs ((damping_smooth T κ).neg.div_const 2) n hp]
  ring

/-- The `n`-th parameter jet of `integrate - initial` is `∫₀^y ∂_ηⁿ slope`. -/
private theorem integrate_error_jet {J : Set ℝ} (hJ : IsOpen J) (initial : ℝ → ℝ) {slope : Field}
    (hs : ContDiffOn ℝ ∞ slope (logDomain J hJ).carrier) (n : ℕ) (y : ℝ)
    {η : ℝ} (hη : η ∈ J) :
    iteratedDeriv n (fun ξ ↦ integrate initial slope (y, ξ) - initial ξ) η =
      ∫ t in (0 : ℝ)..y, parameterJet n slope (t, η) := by
  have he : (fun ξ ↦ integrate initial slope (y, ξ) - initial ξ) =
      fun ξ ↦ primitive slope (y, ξ) := by cas
  rw [he, ← parameterJet_eq_iteratedDeriv hJ (primitive_smooth (logDomain J hJ) hs) n
      (p := (y, η)) hη,
    parameterJet_primitive hJ hs n hη]
  rfl

/-- If `|F| ≤ κ(t) M` with `κ = 1 - eₐ`, then `|∫₀^y F| ≤ M (T + κ y)`: the activation width `T`
plus the retained shear `κ`. -/
private theorem damped_integral_bound {F : ℝ → ℝ} (hF : Continuous F) {T κ y M : ℝ}
    (hT : 0 < T) (hκ : κ ∈ Icc (0 : ℝ) 1) (hy : 0 ≤ y) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0 : ℝ) y, |F t| ≤ damping T κ t * M) :
    |∫ t in (0 : ℝ)..y, F t| ≤ M * (T + κ * y) := by
  have hbM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) y) : |F t| ≤ M :=
    (hb t ht).trans (mul_le_of_le_one_left hM (damping_mem T hκ t).2)
  by_cases hyt : y ≤ T
  · have hi : |∫ t in (0 : ℝ)..y, F t| ≤ M * y := by
      simpa only [sub_zero] using integral_norm_bound hy hbM
    exact hi.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hκ.1 hy]) hM)
  · have hTy : T ≤ y := (lt_of_not_ge hyt).le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF.intervalIntegrable 0 T) (hF.intervalIntegrable T y)
    rw [← hsplit]
    have hfirst : |∫ t in (0 : ℝ)..T, F t| ≤ M * T := by
      simpa only [sub_zero] using integral_norm_bound hT.le
        (fun t ht ↦ hbM t ⟨ht.1, ht.2.trans hTy⟩)
    have hlast : |∫ t in T..y, F t| ≤ (κ * M) * (y - T) := by
      apply integral_norm_bound hTy
      intro t ht
      simpa only [damping_eq_constant hT κ ht.1] using hb t ⟨hT.le.trans ht.1, ht.2⟩
    calc
      _ ≤ |∫ t in (0 : ℝ)..T, F t| + |∫ t in T..y, F t| := abs_add_le _ _
      _ ≤ M * T + (κ * M) * (y - T) := add_le_add hfirst hlast
      _ ≤ M * (T + κ * y) := by nlinarith [mul_nonneg (mul_nonneg hκ.1 hM) hT.le]

/-- Radial slices of parameter jets of a smooth field are continuous. -/
private theorem jet_slice_continuous {J : Set ℝ} (hJ : IsOpen J) {F : Field}
    (hF : ContDiffOn ℝ ∞ F (logDomain J hJ).carrier) (n : ℕ) {η : ℝ} (hη : η ∈ J) :
    Continuous (fun t ↦ parameterJet n F (t, η)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((parameterJet_smooth hJ hF n).contDiffAt
    ((logDomain J hJ).isOpen.mem_nhds ⟨mem_univ _, hη⟩)).continuousAt.comp
      (continuousAt_id.prodMk continuousAt_const)

/-- On `[0, R] × K` with `K ⊆ J` compact, the first `N` parameter jets of a smooth stock have one
common bound `M`. -/
theorem compact_stock_jet_bound {J K : Set ℝ} (hJ : IsOpen J) (hK : IsCompact K)
    (hKJ : K ⊆ J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) (R : ℝ) (N : ℕ) :
    ∃ M ≥ 0, ∀ n ≤ N, ∀ t ∈ Icc (0 : ℝ) R, ∀ η ∈ K,
      |parameterJet n stock (t, η)| ≤ M := by
  have hex (n : ℕ) : ∃ M, ∀ p ∈ Icc (0 : ℝ) R ×ˢ K, ‖parameterJet n stock p‖ ≤ M :=
    (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      ((parameterJet_smooth hJ hs n).continuousOn.mono (fun _ hp ↦ ⟨mem_univ _, hKJ hp.2⟩))
  choose M hM using hex
  refine ⟨∑ n ∈ Finset.range (N + 1), max (M n) 0,
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, fun n hn t ht η hη ↦ ?_⟩
  exact (hM n (t, η) ⟨ht, hη⟩).trans ((le_max_left _ _).trans (Finset.single_le_sum
    (f := fun n ↦ max (M n) 0) (fun _ _ ↦ le_max_right _ _) (Finset.mem_range_succ_iff.mpr hn)))

/-- Elementary bound `|a · (-(d z)/2)| ≤ d M` for `a ∈ [0, 1]`, `d ≥ 0`, `|z| ≤ M`. -/
private theorem controlled_product_bound {a d z M : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hz : |z| ≤ M) : |a * (-(d * z) / 2)| ≤ d * M := by
  rw [abs_mul, abs_of_nonneg ha.1, abs_div, abs_neg, abs_mul, abs_of_nonneg hd]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hza : a * |z| ≤ M :=
    (mul_le_mul_of_nonneg_left hz ha.1).trans (mul_le_of_le_one_left hM ha.2)
  nlinarith [mul_le_mul_of_nonneg_left hza hd, mul_nonneg hd hM]

/-- Each parameter jet of `U - U(X₀)` is at most `M (T + κ y)`, where `M` bounds the same jet of the
axial stock. -/
theorem axialField_jet_error_bound {J : Set ℝ} (hJ : IsOpen J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) (initial : ℝ → ℝ)
    {T κ b w y η M : ℝ} (hT : 0 < T) (hκ : κ ∈ Icc (0 : ℝ) 1)
    (hy : 0 ≤ y) (hη : η ∈ J) (hM : 0 ≤ M) (n : ℕ)
    (hb : ∀ t ∈ Icc (0 : ℝ) y, |parameterJet n stock (t, η)| ≤ M) :
    |iteratedDeriv n (fun ξ ↦ axialField T κ b w initial stock (y, ξ) - initial ξ) η| ≤
      M * (T + κ * y) := by
  rw [axialField, integrate_error_jet hJ initial (axialSlope_smooth T κ b w hJ hs) n y hη]
  apply damped_integral_bound (jet_slice_continuous hJ (axialSlope_smooth T κ b w hJ hs) n hη)
    hT hκ hy hM
  intro t ht
  unfold axialSlope
  rw [parameterJet_mul_radial hJ (baseSlope_smooth T κ hJ hs)
    (contDiff_const.sub (step_smooth b w)) n hη, parameterJet_baseSlope hJ hs T κ n hη]
  exact controlled_product_bound (one_sub_step_mem b w t) (damping_mem T hκ t).1 hM (hb t ht)

/-- Each positive-order parameter jet of `log φ - log φ(X₀)` is at most `M (T + κ y)`; the constant
`-2/5` target does not enter. -/
theorem logField_positive_jet_error_bound {J : Set ℝ} (hJ : IsOpen J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) (initial : ℝ → ℝ)
    {T κ b w₁ w₂ y η M : ℝ} (hT : 0 < T) (hκ : κ ∈ Icc (0 : ℝ) 1)
    (hy : 0 ≤ y) (hη : η ∈ J) (hM : 0 ≤ M) {n : ℕ} (hn : n ≠ 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) y, |parameterJet n stock (t, η)| ≤ M) :
    |iteratedDeriv n (fun ξ ↦ logField T κ b w₁ w₂ initial stock (y, ξ) - initial ξ) η| ≤
      M * (T + κ * y) := by
  rw [logField, integrate_error_jet hJ initial (angularSlope_smooth T κ b w₁ w₂ hJ hs) n y hη]
  apply damped_integral_bound
    (jet_slice_continuous hJ (angularSlope_smooth T κ b w₁ w₂ hJ hs) n hη) hT hκ hy hM
  intro t ht
  have hc : ContDiff ℝ ∞ (fun y ↦ (2 / 5 : ℝ) * step (b + w₁) w₂ y) :=
    contDiff_const.mul (step_smooth (b + w₁) w₂)
  unfold angularSlope
  rw [parameterJet_sub hJ
    (F := fun p ↦ (1 - step (b + w₁) w₂ p.1) * baseSlope T κ stock p)
    (G := fun p ↦ (2 / 5 : ℝ) * step (b + w₁) w₂ p.1)
    ((contDiffOn_const.sub ((step_smooth (b + w₁) w₂).comp contDiff_fst).contDiffOn).mul
      (baseSlope_smooth T κ hJ hs)) (hc.comp contDiff_fst).contDiffOn n hη,
    parameterJet_mul_radial hJ (baseSlope_smooth T κ hJ hs)
      (contDiff_const.sub (step_smooth (b + w₁) w₂)) n hη,
    parameterJet_baseSlope hJ hs T κ n hη,
    parameterJet_radial hJ hc n hη, ite_eq_right hn, sub_zero]
  exact controlled_product_bound (one_sub_step_mem (b + w₁) w₂ t) (damping_mem T hκ t).1 hM
    (hb t ht)

/-- Up to the end of the angular interpolation,
`|log φ - log φ(X₀)| ≤ M (T + κ y) + (2/5)(w₁ + w₂)`. -/
theorem logField_value_error_bound {J : Set ℝ} (hJ : IsOpen J) {stock : Field}
    (hs : ContDiffOn ℝ ∞ stock (logDomain J hJ).carrier) (initial : ℝ → ℝ)
    {T κ b w₁ w₂ y η M : ℝ} (hT : 0 < T) (hκ : κ ∈ Icc (0 : ℝ) 1)
    (hb0 : 0 ≤ b) (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂)
    (hy : 0 ≤ y) (hyend : y ≤ b + w₁ + w₂) (hη : η ∈ J) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0 : ℝ) y, |stock (t, η)| ≤ M) :
    |logField T κ b w₁ w₂ initial stock (y, η) - initial η| ≤
      M * (T + κ * y) + (2 / 5 : ℝ) * (w₁ + w₂) := by
  let A : ℝ → ℝ := fun t ↦ (1 - step (b + w₁) w₂ t) * baseSlope T κ stock (t, η)
  let B : ℝ → ℝ := fun t ↦ (2 / 5 : ℝ) * step (b + w₁) w₂ t
  have hA : Continuous A := ((continuous_const.sub (step_smooth (b + w₁) w₂).continuous).mul
    (jet_slice_continuous hJ (baseSlope_smooth T κ hJ hs) 0 hη))
  have hB : Continuous B := continuous_const.mul (step_smooth (b + w₁) w₂).continuous
  have hAbound : |∫ t in (0 : ℝ)..y, A t| ≤ M * (T + κ * y) := by
    apply damped_integral_bound hA hT hκ hy hM
    intro t ht
    exact controlled_product_bound (one_sub_step_mem (b + w₁) w₂ t) (damping_mem T hκ t).1 hM
      (hb t ht)
  have hBbound : |∫ t in (0 : ℝ)..y, B t| ≤ (2 / 5 : ℝ) * (w₁ + w₂) := by
    apply late_layer_bound hB hb0 hy (by linarith) (by linarith) (by norm_num)
    · intro t _
      dsimp [B]
      rw [abs_mul, abs_of_nonneg (step_mem (b + w₁) w₂ t).1,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
      nlinarith [(step_mem (b + w₁) w₂ t).2]
    · intro t ht
      dsimp [B]
      rw [step_zero hw₂ (show t ≤ b + w₁ by linarith [ht.2]), mul_zero]
  have he : logField T κ b w₁ w₂ initial stock (y, η) - initial η =
      (∫ t in (0 : ℝ)..y, A t) - ∫ t in (0 : ℝ)..y, B t := by
    simp only [logField, integrate, add_sub_cancel_left, primitive, angularSlope]
    exact intervalIntegral.integral_sub (hA.intervalIntegrable 0 y) (hB.intervalIntegrable 0 y)
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hAbound hBbound)

/-! ## Instantiation by the constructed natural profiles -/

namespace StockReference

variable {J : Set ℝ} (R : StockReference J)

/-- The inverse chart `X ↦ log(X / X₀)`. -/
@[expose] noncomputable def logTime (X : ℝ) : ℝ := Real.log (X / R.radius0)
/-- The inverse chart on points, `(X, η) ↦ (log(X / X₀), η)`. -/
@[expose] noncomputable def logPoint (p : Point) : Point := (R.logTime p.1, p.2)

/-- The inverse chart is smooth at positive radius. -/
private theorem logPoint_smoothAt {p : Point} (hX : 0 < p.1) : ContDiffAt ℝ ∞ R.logPoint p :=
  ((contDiffAt_fst.div_const R.radius0).log (div_ne_zero hX.ne' R.radius0_pos.ne')).prodMk
    contDiffAt_snd

/-- The inverse chart undoes the chart. -/
theorem logTime_chart (y : ℝ) : R.logTime (radius R.radius0 y) = y := by
  simp only [logTime, radius, mul_div_cancel_left₀ _ R.radius0_pos.ne', Real.log_exp]

/-- The chart undoes the inverse chart at positive radius. -/
theorem chart_logTime {X η : ℝ} (hX : 0 < X) : R.chart (R.logTime X, η) = (X, η) := by
  ext
  · dsimp only [chart, radius, logTime]
    rw [Real.exp_log (div_pos hX R.radius0_pos), mul_div_cancel₀ _ R.radius0_pos.ne']
  · rfl

/-- The continued angular amplitude `φ` in physical variables: the reference for `X ≤ X₀`, and `exp`
of the log amplitude beyond. -/
@[expose] noncomputable def physicalF (T κ w₁ w₂ : ℝ) : Field := fun p ↦
  if p.1 ≤ R.radius0 then R.profiles.f p else Real.exp (R.logAmplitude T κ w₁ w₂ (R.logPoint p))

/-- The continued axial velocity `U` in physical variables: the reference for `X ≤ X₀`, and the
integrated control beyond. -/
@[expose] noncomputable def physicalU (T κ w₁ : ℝ) : Field := fun p ↦
  if p.1 ≤ R.radius0 then R.profiles.U p else R.axialVelocity T κ w₁ (R.logPoint p)

/-- The continued amplitude is unchanged for `X ≤ X₀`. -/
theorem physicalF_before (T κ w₁ w₂ : ℝ) {p : Point} (hp : p.1 ≤ R.radius0) :
    R.physicalF T κ w₁ w₂ p = R.profiles.f p := ite_eq_left hp

/-- The continued axial velocity is unchanged for `X ≤ X₀`. -/
theorem physicalU_before (T κ w₁ : ℝ) {p : Point} (hp : p.1 ≤ R.radius0) :
    R.physicalU T κ w₁ p = R.profiles.U p := ite_eq_left hp

/-- A field that is the reference field `A` for `X ≤ X₀` and a smooth log-chart field `G` read
through the inverse chart at `X > 0` is smooth on the reference domain. -/
private theorem contDiffOn_of_glue (hJ : IsOpen J) (hdom : ∀ p ∈ R.domain.carrier, p.2 ∈ J)
    {Φ A G : Field} (hA : ContDiffOn ℝ ∞ A R.domain.carrier)
    (hG : ContDiffOn ℝ ∞ G (logDomain J hJ).carrier)
    (hbefore : ∀ p : Point, p.1 ≤ R.radius0 → Φ p = A p)
    (hafter : ∀ p : Point, p.2 ∈ J → 0 < p.1 → Φ p = G (R.logPoint p)) :
    ContDiffOn ℝ ∞ Φ R.domain.carrier := by
  intro p hp
  by_cases hX : 0 < p.1
  · refine (((hG.contDiffAt ((logDomain J hJ).isOpen.mem_nhds
      (show R.logPoint p ∈ (logDomain J hJ).carrier from ⟨mem_univ _, hdom p hp⟩))).comp p
          (R.logPoint_smoothAt hX)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX),
      continuousAt_snd.eventually (hJ.mem_nhds (hdom p hp))] with q hqX hqη
    exact hafter q hqη hqX
  · refine ((hA.contDiffAt (R.domain.isOpen.mem_nhds hp)).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [continuousAt_fst.eventually
      (Iio_mem_nhds ((le_of_not_gt hX).trans_lt R.radius0_pos))] with q hq
    exact hbefore q hq.le

/-- The held axial value `G_i(η) = U(X_i, η)`. -/
@[expose] noncomputable def endpointU (T κ w₁ : ℝ) (η : ℝ) : ℝ :=
  R.axialVelocity T κ w₁ (R.finalTime, η)

/-- The endpoint quantity `ℓ_i = log(C E(X_i, η)) = log C + log(2 X_i)/2 + log φ(X_i, η)` of Lemma
B.7, with `2 X_i = 220`. -/
@[expose] noncomputable def endpointLog (T κ w₁ w₂ C : ℝ) (η : ℝ) : ℝ :=
  Real.log C + Real.log 220 / 2 + R.logAmplitude T κ w₁ w₂ (R.finalTime, η)

/-- The held axial value is smooth in the parameter. -/
theorem endpointU_smooth (hJ : IsOpen J) (T κ w₁ : ℝ) :
    ContDiffOn ℝ ∞ (R.endpointU T κ w₁) J :=
  (R.axialVelocity_smooth hJ T κ w₁).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hη ↦ ⟨mem_univ _, hη⟩)

/-- The endpoint log amplitude is smooth in the parameter. -/
theorem endpointLog_smooth (hJ : IsOpen J) (T κ w₁ w₂ C : ℝ) :
    ContDiffOn ℝ ∞ (R.endpointLog T κ w₁ w₂ C) J :=
  contDiffOn_const.add ((R.logAmplitude_smooth hJ T κ w₁ w₂).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hη ↦ ⟨mem_univ _, hη⟩))

end StockReference

section Natural

open NaturalProfile NaturalAxisBridge ReferencePath

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (F : ProfileFamily d Λ C) (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) (hP0 : ContDiff ℝ ∞ P0)

/-- Under the small-parameter hypothesis, `L > 0` on the parameter interval. -/
theorem L_pos_parameterInterval {h j η : ℝ} (hs : NaturalAxisData.SmallParameters h j)
    (hη : η ∈ parameterInterval) : 0 < NaturalAxisData.L h η :=
  NaturalAxisCoefficients.L_pos_on_window (NaturalAxisRange.ofSmall hs) ⟨hη.1.le, hη.2.le⟩

/-- The stock reference whose profiles and five histories are those of the completed reference
path of the natural axis profile. -/
@[expose] noncomputable def ofNatural : StockReference parameterInterval where
  exponent := h
  radius0 := (Input.ofNatural hΛ F).endpoint
  radius0_pos := (Input.ofNatural hΛ F).endpoint_pos
  domain := (Input.ofNatural hΛ F).radialDomain
  profiles := (Input.ofNatural hΛ F).histories hδ hδT P0 hP0
  log_mem :=
      fun y _η hη ↦ StressActivation.FromReference.log_radius_mem (Input.ofNatural hΛ F) y hη
  f_pos := fun y _η hη ↦ (Input.ofNatural hΛ F).refF_pos δ
    (StressActivation.FromReference.log_radius_mem (Input.ofNatural hΛ F) y hη)
    (mul_pos (Input.ofNatural hΛ F).endpoint_pos (Real.exp_pos _)).le
  L_ne_zero := fun _ hη ↦ (L_pos_parameterInterval hsmall hη).ne'

/-- Before the reference cutoff `y ≤ δ`, the continued field has the radial derivative of the
field it continues. -/
private theorem radialPartial_continuation {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < rampLimit)
    {G : Field} (hG : ContDiffOn ℝ ∞ G
      (earlyStrip rampLimit rampLimit_pos parameterInterval parameterInterval_open).carrier)
    {p : Point} (hp : p.2 ∈ parameterInterval) (hy : p.1 ≤ δ) :
    radialPartial (continuation δ G) p = radialPartial G p := by
  have hd := continuation_hasDerivAt rampLimit_pos hδ hδT parameterInterval_open hG hp
  rw [slopeCutoff_one hδ hy, one_mul] at hd
  exact (radialPartial_hasDerivAt (logDomain parameterInterval parameterInterval_open)
    (continuation_smooth rampLimit_pos hδ hδT parameterInterval_open hG) (p := p)
    ⟨mem_univ _, hp⟩).unique hd

/-- On the collar `y ≤ δ`, each stock is `-2` times the radial slope of the corresponding reference
field, the identity behind (B.26). -/
theorem ofNatural_stock_slopes (y : ℝ) (hy : y ≤ δ) {η : ℝ} (hη : η ∈ parameterInterval) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    let N := Input.ofNatural hΛ F
    R.angularStock (y, η) = -2 * radialPartial (StressActivation.FromReference.refLog N δ) (y, η) ∧
      R.axialStock (y, η) =
          -2 * radialPartial (StressActivation.FromReference.refAxial N δ) (y, η) := by
  let N := Input.ofNatural hΛ F
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  let p := N.fromLog (y, η)
  have hyT : y < rampLimit := by linarith
  have hp : p ∈ domain Λ := N.fromLog_mem ⟨hyT, hη⟩
  have hids := ActivationStocks.reference_stocks_natural F hΛ hP0 hδ hδT y hy hη
    (L_pos_parameterInterval hsmall hη).ne'
  change ActivationStocks.profileStockOne (N.histories hδ hδT P0 hP0) h p =
      NaturalEntrance.p1 F.f p ∧
    ActivationStocks.profileStockTwo (N.histories hδ hδT P0 hP0) h p =
        NaturalEntrance.p2 F.f F.U p at hids
  have hxf := N.radialPartial_logF (p := (y, η)) ⟨hyT, hη⟩
  change radialPartial N.logF (y, η) = p.1 * radialPartial F.f p / F.f p at hxf
  have hxu := N.radialPartial_logU (p := (y, η)) ⟨hyT, hη⟩
  change radialPartial N.logU (y, η) = p.1 * radialPartial F.U p at hxu
  change R.angularStock (y, η) = -2 * radialPartial _ (y, η) ∧
    R.axialStock (y, η) = -2 * radialPartial _ (y, η)
  rw [StressActivation.FromReference.refLog, StressActivation.FromReference.refAxial,
    radialPartial_continuation hδ hδT N.logF_smooth hη hy,
    radialPartial_continuation hδ hδT N.logU_smooth hη hy]
  constructor
  · change ActivationStocks.profileStockOne (N.histories hδ hδT P0 hP0) h p = _
    rw [hids.1, hxf,
        ActivationStocks.radialPartial_natural_field hΛ (G := F.f) F.natural.f_smooth hp]
    unfold NaturalEntrance.p1
    ring
  · have hX : 0 < p.1 := mul_pos N.endpoint_pos (Real.exp_pos _)
    have hf : 0 < F.f p := N.fromLog_f_pos ⟨hyT, hη⟩
    have hupper : p.1 ≤ N.endpoint * Real.exp δ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) N.endpoint_pos.le
    have he : (N.histories hδ hδT P0 hP0).E p = Real.sqrt (2 * p.1) * F.f p := by
      change Real.sqrt (2 * p.1) * N.refF δ p = _
      rw [N.refF_eq_natural hδ hδT hη hupper]
      rfl
    have hEn : Real.sqrt (2 * p.1) * F.f p ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.2 (by linarith)).ne' hf.ne'
    have hsecond := hids.2
    dsimp only [ActivationStocks.profileStockTwo, NaturalEntrance.p2,
      NaturalEntrance.angularVelocity] at hsecond
    rw [he] at hsecond
    change p.1 * (N.histories hδ hδT P0 hP0).axialLag h p / NaturalAxisData.L h η = _
    rw [hxu, ActivationStocks.radialPartial_natural_field hΛ (G := F.U) F.natural.U_smooth hp]
    have hc : p.1 * (N.histories hδ hδT P0 hP0).axialLag h p / NaturalAxisData.L h η =
        p.1 * NaturalEntrance.ns F.U p :=
      (div_left_inj₀ hEn).mp (by rw [div_div]; exact hsecond)
    rw [hc]
    unfold NaturalEntrance.ns
    ring

/-- Before `X_b`, the continued `log φ` and `U` coincide on the collar with the activation fields
of (B.26) built in `StressActivation`. -/
private theorem log_fields_eq_activation {T κ w₁ w₂ y : ℝ}
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hy : y ≤ δ)
    {η : ℝ} (hη : η ∈ parameterInterval) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    let N := Input.ofNatural hΛ F
    R.logAmplitude T κ w₁ w₂ (y, η) =
        controlled T κ (StressActivation.FromReference.refLog N δ) (y, η) ∧
    R.axialVelocity T κ w₁ (y, η) =
        controlled T κ (StressActivation.FromReference.refAxial N δ) (y, η) := by
  let N := Input.ofNatural hΛ F
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  have key {i : ℝ → ℝ} {s G : Field} (hi : i η = G (0, η))
      (hs : ∀ t ≤ δ, s (t, η) = -2 * radialPartial G (t, η)) :
      integrate i (baseSlope T κ s) (y, η) = controlled T κ G (y, η) := by
    unfold integrate controlled
    rw [hi]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    dsimp only [baseSlope]
    rw [hs t ((mem_uIcc.mp ht).elim (fun h ↦ h.2.trans hy) (fun h ↦ h.2.trans hδ.le))]
    ring
  have ht : N.logTime N.endpoint = 0 := by
    simp only [Input.logTime, div_self N.endpoint_pos.ne', Real.log_one]
  change logField T κ R.bigTime w₁ w₂ R.initialLog R.angularStock (y, η) = _ ∧
    axialField T κ R.bigTime w₁ R.initialU R.axialStock (y, η) = _
  rw [logField, axialField, integrate_congr_of_le (by linarith : 0 ≤ R.bigTime + w₁)
      (fun _ ht ↦ angularSlope_before hw₂ _ ht) (by linarith : y ≤ R.bigTime + w₁),
    integrate_congr_of_le (hδ.le.trans hb) (fun _ ht ↦ axialSlope_before hw₁ _ ht)
      (hy.trans hb)]
  refine ⟨key ?_ fun t ht ↦ (ofNatural_stock_slopes F hΛ hsmall hδ hδT hP0 t ht hη).1,
    key ?_ fun t ht ↦ (ofNatural_stock_slopes F hΛ hsmall hδ hδT hP0 t ht hη).2⟩
  · change Real.log (N.refF δ (N.endpoint, η)) = StressActivation.FromReference.refLog N δ (0, η)
    rw [N.refF_eq_logtime hδ hδT hη N.endpoint_pos, Real.log_exp, ht]
    rfl
  · change N.refU δ (N.endpoint, η) = StressActivation.FromReference.refAxial N δ (0, η)
    rw [N.refU_eq_logtime hδ hδT hη N.endpoint_pos, ht]
    rfl

/-- At positive radius, the continued amplitude is `exp` of the log amplitude, and the continued
axial velocity is the integrated control, both read through the inverse chart. -/
theorem physical_eq_log {T κ w₁ w₂ : ℝ} (hT : 0 < T)
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {p : Point}
    (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    R.physicalF T κ w₁ w₂ p = Real.exp (R.logAmplitude T κ w₁ w₂ (R.logPoint p)) ∧
      R.physicalU T κ w₁ p = R.axialVelocity T κ w₁ (R.logPoint p) := by
  let N := Input.ofNatural hΛ F
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  change R.physicalF T κ w₁ w₂ p = Real.exp (R.logAmplitude T κ w₁ w₂ (N.logTime p.1, p.2)) ∧
    R.physicalU T κ w₁ p = R.axialVelocity T κ w₁ (N.logTime p.1, p.2)
  by_cases hx : p.1 ≤ R.radius0
  · have ht : N.logTime p.1 ≤ 0 := (N.logTime_le_iff hX).mpr
      (by simp only [Real.exp_zero, mul_one]; exact hx)
    have hl := log_fields_eq_activation F hΛ hsmall hδ hδT hP0 (T := T) (κ := κ) hb hw₁ hw₂
      (ht.trans hδ.le) hη
    rw [R.physicalF_before T κ w₁ w₂ hx, R.physicalU_before T κ w₁ hx, hl.1, hl.2,
      controlled_eq_reference_before hT κ parameterInterval_open
        (StressActivation.FromReference.refLog_smooth N hδ hδT) ht hη,
      controlled_eq_reference_before hT κ parameterInterval_open
        (StressActivation.FromReference.refAxial_smooth N hδ hδT) ht hη]
    exact ⟨N.refF_eq_logtime hδ hδT hη hX, N.refU_eq_logtime hδ hδT hη hX⟩
  · exact ⟨ite_eq_right hx, ite_eq_right hx⟩

/-- The continued amplitude is smooth across `X₀`, because it agrees with the activation field on
the collar. -/
theorem physicalF_smooth {T κ w₁ w₂ : ℝ} (hT : 0 < T)
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ContDiffOn ℝ ∞ ((ofNatural F hΛ hsmall hδ hδT hP0).physicalF T κ w₁ w₂)
      (Input.ofNatural hΛ F).radialDomain.carrier :=
  (ofNatural F hΛ hsmall hδ hδT hP0).contDiffOn_of_glue parameterInterval_open (fun _ hp ↦ hp.2)
    (ofNatural F hΛ hsmall hδ hδT hP0).profiles.f_smooth
    ((ofNatural F hΛ hsmall hδ hδT hP0).logAmplitude_smooth parameterInterval_open T κ w₁ w₂).exp
    (fun _ hp ↦ (ofNatural F hΛ hsmall hδ hδT hP0).physicalF_before T κ w₁ w₂ hp)
    (fun _ hη hX ↦ (physical_eq_log F hΛ hsmall hδ hδT hP0 hT hb hw₁ hw₂ hη hX).1)

/-- The continued axial velocity is smooth across `X₀`. -/
theorem physicalU_smooth {T κ w₁ w₂ : ℝ} (hT : 0 < T)
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ContDiffOn ℝ ∞ ((ofNatural F hΛ hsmall hδ hδT hP0).physicalU T κ w₁)
      (Input.ofNatural hΛ F).radialDomain.carrier :=
  (ofNatural F hΛ hsmall hδ hδT hP0).contDiffOn_of_glue parameterInterval_open (fun _ hp ↦ hp.2)
    (ofNatural F hΛ hsmall hδ hδT hP0).profiles.U_smooth
    ((ofNatural F hΛ hsmall hδ hδT hP0).axialVelocity_smooth parameterInterval_open T κ w₁)
    (fun _ hp ↦ (ofNatural F hΛ hsmall hδ hδT hP0).physicalU_before T κ w₁ hp)
    (fun _ hη hX ↦ (physical_eq_log F hΛ hsmall hδ hδT hP0 hT hb hw₁ hw₂ hη hX).2)

/-- The continued amplitude is positive for `X ≥ 0`. -/
theorem physicalF_positive (T κ w₁ w₂ : ℝ) {p : Point}
    (hp : p ∈ (Input.ofNatural hΛ F).radialDomain.carrier) (hX : 0 ≤ p.1) :
    0 < (ofNatural F hΛ hsmall hδ hδT hP0).physicalF T κ w₁ w₂ p := by
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  by_cases hx : p.1 ≤ R.radius0
  · rw [R.physicalF_before T κ w₁ w₂ hx]
    exact (Input.ofNatural hΛ F).refF_pos δ hp hX
  · change 0 < (if p.1 ≤ R.radius0 then _ else _)
    rw [ite_eq_right hx]
    exact Real.exp_pos _

/-- The continued profiles `(φ, U)`; the pressure and all moments are recomputed from these fields
and used by the cone and matching modules. -/
@[expose] noncomputable def physicalProfiles {T κ w₁ w₂ : ℝ} (hT : 0 < T)
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) : Profiles (Input.ofNatural hΛ F).radialDomain where
  f := (ofNatural F hΛ hsmall hδ hδT hP0).physicalF T κ w₁ w₂
  U := (ofNatural F hΛ hsmall hδ hδT hP0).physicalU T κ w₁
  f_smooth := physicalF_smooth F hΛ hsmall hδ hδT hP0 hT hb hw₁ hw₂
  U_smooth := physicalU_smooth F hΛ hsmall hδ hδT hP0 hT hb hw₁ hw₂
  pressure0 := P0
  pressure0_smooth := fun _ _ ↦ hP0.contDiffAt

/-- Up to the analytic endpoint, the continued fields are the natural axis fields. -/
theorem physical_fields_natural (T κ w₁ w₂ : ℝ) {p : Point}
    (hp : p.1 ≤ (Input.ofNatural hΛ F).endpoint) :
    (ofNatural F hΛ hsmall hδ hδT hP0).physicalF T κ w₁ w₂ p = F.f p ∧
      (ofNatural F hΛ hsmall hδ hδT hP0).physicalU T κ w₁ p = F.U p := by
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  rw [R.physicalF_before T κ w₁ w₂ hp, R.physicalU_before T κ w₁ hp]
  exact ⟨(Input.ofNatural hΛ F).refF_eq_natural_initial δ hp,
    (Input.ofNatural hΛ F).refU_eq_natural_initial δ hp⟩

/-- Up to `X₀ e^δ`, the continued fields coincide with the activation fields of `StressActivation`.
-/
theorem physical_fields_eq_activation {T κ w₁ w₂ : ℝ} (hT : 0 < T)
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {p : Point} (hη : p.2 ∈ parameterInterval)
    (hX : p.1 ≤ (Input.ofNatural hΛ F).endpoint * Real.exp δ) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    let N := Input.ofNatural hΛ F
    R.physicalF T κ w₁ w₂ p = StressActivation.FromReference.f N T κ δ p ∧
      R.physicalU T κ w₁ p = StressActivation.FromReference.U N T κ δ p := by
  intro R N
  by_cases hx : p.1 ≤ R.radius0
  · exact ⟨(R.physicalF_before T κ w₁ w₂ hx).trans
      (StressActivation.FromReference.f_eq_reference N T κ δ hx).symm,
      (R.physicalU_before T κ w₁ hx).trans
      (StressActivation.FromReference.U_eq_reference N T κ δ hx).symm⟩
  · have hpos := R.radius0_pos.trans (lt_of_not_ge hx)
    have ht : N.logTime p.1 ≤ δ := (N.logTime_le_iff hpos).mpr hX
    have heq := log_fields_eq_activation F hΛ hsmall hδ hδT hP0 (T := T) (κ := κ) hb hw₁ hw₂ ht hη
    have hl := physical_eq_log F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂ hη hpos
    rw [hl.1, hl.2, StressActivation.FromReference.f_eq_logtime N hT hδ hδT κ hη hpos,
      StressActivation.FromReference.U_eq_logtime N hT hδ hδT κ hη hpos]
    exact ⟨congrArg Real.exp heq.1, heq.2⟩

/-- The continued fields satisfy the log-clock equations `D_X log φ = angularSlope` and
`D_X U = axialSlope`, with the reference stocks as coefficients after the reference freezes. -/
theorem physical_radial_equations {T κ w₁ w₂ : ℝ} (hT : 0 < T)
    (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {p : Point}
    (hη : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    p.1 * radialPartial (R.physicalF T κ w₁ w₂) p / R.physicalF T κ w₁ w₂ p =
      angularSlope T κ R.bigTime w₁ w₂ R.angularStock (R.logPoint p) ∧
    p.1 * radialPartial (R.physicalU T κ w₁) p =
      axialSlope T κ R.bigTime w₁ R.axialStock (R.logPoint p) := by
  let N := Input.ofNatural hΛ F
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  have hp : p ∈ N.radialDomain.carrier :=
    ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg hΛ.le hX.le), hη⟩
  have hfp := physicalF_positive F hΛ hsmall hδ hδT hP0 T κ w₁ w₂ hp hX.le
  have he (X : ℝ) (hX : 0 < X) := physical_eq_log F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂
    (p := (X, p.2)) hη hX
  have hfd : HasDerivAt (fun X ↦ R.physicalF T κ w₁ w₂ (X, p.2))
      (R.physicalF T κ w₁ w₂ p * angularSlope T κ R.bigTime w₁ w₂ R.angularStock (R.logPoint p) /
        p.1) p.1 := by
    have hd := ((integrate_hasDerivAt parameterInterval_open R.initialLog
      (angularSlope_smooth T κ R.bigTime w₁ w₂ parameterInterval_open
        (R.angularStock_smooth parameterInterval_open)) (N.logTime p.1) hη).comp p.1
          (N.logTime_hasDerivAt hX)).exp
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (by filter_upwards [Ioi_mem_nhds hX] with X hX' using (he X hX').1)
    rw [(he p.1 hX).1]
    change HasDerivAt _ (Real.exp (R.logAmplitude T κ w₁ w₂ (N.logTime p.1, p.2)) *
      angularSlope T κ R.bigTime w₁ w₂ R.angularStock (N.logTime p.1, p.2) / p.1) p.1
    convert! hd using 1
    simp only [Function.comp_apply, StockReference.logAmplitude, logField]
    ring
  have hud : HasDerivAt (fun X ↦ R.physicalU T κ w₁ (X, p.2))
      (axialSlope T κ R.bigTime w₁ R.axialStock (R.logPoint p) / p.1) p.1 := by
    have hd := (integrate_hasDerivAt parameterInterval_open R.initialU
      (axialSlope_smooth T κ R.bigTime w₁ parameterInterval_open
        (R.axialStock_smooth parameterInterval_open)) (N.logTime p.1) hη).comp p.1
          (N.logTime_hasDerivAt hX)
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (by filter_upwards [Ioi_mem_nhds hX] with X hX' using (he X hX').2)
    change HasDerivAt _ (axialSlope T κ R.bigTime w₁ R.axialStock (N.logTime p.1, p.2) / p.1) p.1
    convert! hd using 1
    ring
  have hf := (radialPartial_hasDerivAt N.radialDomain
    (physicalF_smooth F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂) hp).unique hfd
  have hu := (radialPartial_hasDerivAt N.radialDomain
    (physicalU_smooth F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂) hp).unique hud
  change p.1 * radialPartial (R.physicalF T κ w₁ w₂) p / R.physicalF T κ w₁ w₂ p = _ ∧
    p.1 * radialPartial (R.physicalU T κ w₁) p = _
  rw [hf, hu]
  exact ⟨by field_simp [hX.ne', hfp.ne']; exact mul_div_cancel_left₀ _ hfp.ne',
    by field_simp [hX.ne']; rfl⟩

end Natural

end NavierStokes.TransitionRamp

end
