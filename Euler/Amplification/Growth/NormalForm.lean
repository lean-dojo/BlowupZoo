/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.CEGA
public import CAS.IntegrationTactic
public import PDE.Analysis.ODE.SturmComparison
public import Euler.Amplification.Growth.ReferenceBounds
public import Euler.Amplification.Growth.QuadraticWeight
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Core.Numerics.CertifiedBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar amplification equation in normal form

The scalar estimates of §4.4 and §4.5 of the Euler paper, for the flux equation (4.21),
`(D V')' = 2 (1 - ε⁴τ²) V` with `D = 1 + ε⁴τ⁴` and `ε² = β`. The Liouville substitution
`w = m V`, `p = (D V' + ε⁴τ³ V)/m` with `m = D^{1/4}` turns it into the planar system

`w' = ρ p`, `p' = ρ κ w`, `ρ = D^{-1/2}`, `κ = 2 + ε⁴τ²/(1 + ε⁴τ⁴)`,

so in the clock `θ(τ) = ∫₀^τ D^{-1/2}` the equation is `w_θθ = κ w` with `2 ≤ κ ≤ 2 + ε²/2` on the
whole half line `τ ≥ 0` (`solves_normalForm`). Amplification and direction estimates use the
comparison theorems of `PDE.Analysis.ODE.Sturm`, with rates `√2` and `√(2 + ε²/2)`. Relative
propagation instead uses exact contraction after division by a positive solution. Reduction of
order constructs that reference from the existing zero-slope solution; the relative estimate
uses no bound on the clock. Positivity, monotonicity and uniqueness hold for every real `ε`;
the quantitative estimates assume `0 < ε ≤ 1/4`.

## Main definitions

* `Euler.PacketGrowth.weight`, `rate`, `stiffness`, `clock`: `m`, `ρ`, `κ` and `θ`.
* `Euler.PacketGrowth.amplitude`, `momentum`: the normal-form pair `(w, p)` of a solution.

## Main results

* `Euler.PacketGrowth.solves_normalForm`: the normal form of (4.21).
* `Euler.PacketGrowth.scalarODE_global_positive`, `scalarODE_flux_nonneg`: `V > 0` and `p ≥ 0`.
* `Euler.PacketGrowth.scalarODE_size_monotoneOn`: `√D V` is nondecreasing.
* `Euler.PacketGrowth.scalarODE_exp_le`: the amplification (4.22), `exp (1/(4ε)) ≤ ετ V(τ)` for
  `τ ≥ 1/ε`.
* `Euler.PacketGrowth.normalForm_direction`, `scalarODE_direction`: the direction estimate
  (4.24), on `0 < ρ ≤ 1`.
* `Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational`: `V_λ ≥ 0.6257391613 (1 + λ) V₀`
  after scaled time one, the bound (4.26).
* `Euler.PacketGrowth.scalarODE_eq_of_initial`: uniqueness.
* `Euler.PacketGrowth.scalarODE_propagator_le_positive`: the relative propagator bound
  with coefficient `(11/2) √(1 + ε⁴s⁴)`.
* `Euler.PacketGrowth.scalarODE_relative_propagator_quadratic`: the stronger horizon loss
  `6 Θ² V₀(t)/V₀(s)`. The previous constant-12 and power-eight theorem statements remain as
  compatibility corollaries.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.4 and 4.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 4 and 5.1 to 5.5.
-/

public section

noncomputable section

namespace Euler.PacketGrowth

open Set Real PDE.Analysis.ODE.Sturm

/-- A function with a nonnegative derivative at every point of `[a, b]` is nondecreasing there. -/
private theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hf)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hf' t (interior_subset ht))

/-- Recovering the ordinary second derivative from the differentiated flux. -/
theorem scalarODE_second_derivative
    {β t : ℝ} {V V₁ : ℝ → ℝ}
    (hflux : HasDerivAt (fun s ↦ (1 + (β * s ^ 2) ^ 2) * V₁ s)
      (2 * (1 - β * (β * t ^ 2)) * V t) t) :
    HasDerivAt V₁
      ((2 * (1 - β * (β * t ^ 2)) * V t - 4 * β ^ 2 * t ^ 3 * V₁ t) /
        (1 + (β * t ^ 2) ^ 2)) t := by
  have hD : HasDerivAt (fun s : ℝ ↦ 1 + (β * s ^ 2) ^ 2)
      (4 * β ^ 2 * t ^ 3) t := by
    cas
  have hDne : ∀ s : ℝ, 1 + (β * s ^ 2) ^ 2 ≠ 0 := fun _ ↦ ne_of_gt (by positivity)
  have hq := hflux.div hD (hDne t)
  convert! hq using 1
  · ext s
    change V₁ s = ((1 + (β * s ^ 2) ^ 2) * V₁ s) / (1 + (β * s ^ 2) ^ 2)
    field_simp [hDne s]
  · field_simp

/-! ### The weight, the rate and the clock -/

/-- The Liouville weight `m = (1 + ε⁴t⁴)^{1/4}` of the flux equation (4.21). -/
def weight (ε t : ℝ) : ℝ := (1 + (ε ^ 2 * t ^ 2) ^ 2) ^ (1 / 4 : ℝ)

/-- The weight is positive. -/
theorem weight_pos (ε t : ℝ) : 0 < weight ε t := rpow_pos_of_pos (by positivity) _

/-- `m⁴ = 1 + ε⁴t⁴`. -/
theorem weight_pow_four (ε t : ℝ) : weight ε t ^ 4 = 1 + (ε ^ 2 * t ^ 2) ^ 2 := by
  rw [weight, ← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num

/-- `m ≥ 1`. -/
theorem one_le_weight (ε t : ℝ) : 1 ≤ weight ε t :=
  one_le_rpow (by nlinarith [sq_nonneg (ε ^ 2 * t ^ 2)]) (by norm_num)

/-- `m(0) = 1`. -/
theorem weight_zero (ε : ℝ) : weight ε 0 = 1 := by simp [weight]

/-- The weight is nondecreasing on `t ≥ 0`. -/
theorem weight_le_weight (ε : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    weight ε s ≤ weight ε t :=
  rpow_le_rpow (by positivity) (by gcongr) (by norm_num)

/-- `√(1 + ε⁴t⁴) = m²`. -/
theorem sqrt_eq_weight_sq (ε t : ℝ) : √(1 + (ε ^ 2 * t ^ 2) ^ 2) = weight ε t ^ 2 := by
  rw [← weight_pow_four, show weight ε t ^ 4 = (weight ε t ^ 2) ^ 2 by ring,
    sqrt_sq (by positivity)]

/-- The square of the Liouville weight has only quadratic horizon growth. -/
theorem weight_sq_le_quadratic {ε Θ t : ℝ}
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ht : 0 ≤ t) (htΘ : t ≤ Θ) : weight ε t ^ 2 ≤ (17 / 16) * Θ ^ 2 := by
  rw [← sqrt_eq_weight_sq]
  exact sqrt_flux_le_quadratic hε hεsmall hΘ ht htΘ

/-- `m' = ε⁴t³/m³`. -/
theorem hasDerivAt_weight (ε t : ℝ) :
    HasDerivAt (weight ε) (ε ^ 4 * t ^ 3 / weight ε t ^ 3) t := by
  have hD : HasDerivAt (fun s : ℝ ↦ 1 + (ε ^ 2 * s ^ 2) ^ 2) (4 * ε ^ 4 * t ^ 3) t := by cas
  have hpos : (0 : ℝ) < 1 + (ε ^ 2 * t ^ 2) ^ 2 := by positivity
  have hm := weight_pos ε t
  refine (hD.rpow_const (p := 1 / 4) (Or.inl hpos.ne')).congr_deriv ?_
  rw [rpow_sub_one hpos.ne', show (1 + (ε ^ 2 * t ^ 2) ^ 2) ^ (1 / 4 : ℝ) = weight ε t from rfl,
    ← weight_pow_four]
  field_simp

/-- The clock rate `ρ = 1/m² = (1 + ε⁴t⁴)^{-1/2}`. -/
def rate (ε t : ℝ) : ℝ := 1 / weight ε t ^ 2

/-- The rate is positive. -/
theorem rate_pos (ε t : ℝ) : 0 < rate ε t := one_div_pos.mpr (pow_pos (weight_pos ε t) 2)

/-- `ρ ≤ 1`. -/
theorem rate_le_one (ε t : ℝ) : rate ε t ≤ 1 :=
  (div_le_one (pow_pos (weight_pos ε t) 2)).mpr (one_le_pow₀ (one_le_weight ε t))

/-- `c ≤ ρ(t)` when `c² (1 + ε⁴t⁴) ≤ 1`. -/
theorem le_rate {ε t c : ℝ} (hc : 0 ≤ c) (h : c ^ 2 * (1 + (ε ^ 2 * t ^ 2) ^ 2) ≤ 1) :
    c ≤ rate ε t := by
  have hm := weight_pos ε t
  rw [rate, le_div_iff₀ (pow_pos hm 2)]
  refine (sq_le_one_iff₀ (by positivity)).mp ?_
  rw [← weight_pow_four] at h
  calc (c * weight ε t ^ 2) ^ 2 = c ^ 2 * weight ε t ^ 4 := by ring
    _ ≤ 1 := h

/-- The rate is continuous. -/
theorem continuous_rate (ε : ℝ) : Continuous (rate ε) :=
  continuous_const.div
    ((continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_weight ε t).continuousAt).pow 2)
    fun t ↦ (pow_pos (weight_pos ε t) 2).ne'

/-- The Liouville clock `θ(t) = ∫₀ᵗ (1 + ε⁴s⁴)^{-1/2} ds`. -/
def clock (ε t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, rate ε s

/-- `θ' = ρ`. -/
theorem hasDerivAt_clock (ε t : ℝ) : HasDerivAt (clock ε) (rate ε t) t :=
  ((continuous_rate ε).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `θ(0) = 0`. -/
theorem clock_zero (ε : ℝ) : clock ε 0 = 0 := intervalIntegral.integral_same

/-- The clock is nondecreasing. -/
theorem clock_mono (ε : ℝ) : Monotone (clock ε) :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_clock ε t).differentiableAt)
    fun t ↦ by rw [(hasDerivAt_clock ε t).deriv]; exact (rate_pos ε t).le

/-- `θ(t) ≥ 0` for `t ≥ 0`. -/
theorem clock_nonneg (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ clock ε t :=
  (clock_zero ε).symm.le.trans (clock_mono ε ht)

/-- `θ(t) ≤ t` for `t ≥ 0`. -/
theorem clock_le_self (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) : clock ε t ≤ t := by
  have hmono := monotoneOn_of_hasDerivAt_nonneg (a := 0) (b := t)
    (fun s _ ↦ (hasDerivAt_id s).sub (hasDerivAt_clock ε s))
    (fun s _ ↦ sub_nonneg.mpr (rate_le_one ε s))
  have h := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [Pi.sub_apply, id_eq, clock_zero, sub_zero] at h
  linarith

/-- `c t ≤ θ(t)` on `[0, T]` when `c² (1 + ε⁴T⁴) ≤ 1`. -/
theorem mul_le_clock {ε T c : ℝ} (hc : 0 ≤ c) (hT : c ^ 2 * (1 + (ε ^ 2 * T ^ 2) ^ 2) ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : c * t ≤ clock ε t := by
  have hmono := monotoneOn_of_hasDerivAt_nonneg (a := 0) (b := T)
    (fun s _ ↦ (hasDerivAt_clock ε s).sub ((hasDerivAt_id s).const_mul c))
    (fun s hs ↦ sub_nonneg.mpr (by
      rw [mul_one]
      refine le_rate hc ((mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)).trans hT)
      have := hs.1
      have := hs.2
      gcongr))
  have h := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [Pi.sub_apply, id_eq, clock_zero, mul_zero, sub_zero] at h
  linarith

/-- The clock is bounded: `θ(t) ≤ 3/ε` for `t ≥ 0`. -/
theorem clock_le_three_div {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : clock ε t ≤ 3 / ε := by
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun r : ℝ ↦ 3 * r / (1 + ε * r) - clock ε r)
      (3 / (1 + ε * s) ^ 2 - rate ε s) s := by
    intro s hs
    have hpos : 0 < 1 + ε * s := by nlinarith [hs.1]
    have h1 : HasDerivAt (fun r : ℝ ↦ 3 * r) 3 s := by
      simpa using (hasDerivAt_id s).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ ↦ 1 + ε * r) ε s := by
      simpa using ((hasDerivAt_id s).const_mul ε).const_add 1
    refine ((h1.div h2 hpos.ne').sub (hasDerivAt_clock ε s)).congr_deriv ?_
    field_simp
    ring
  have hmono := monotoneOn_of_hasDerivAt_nonneg hd (fun s hs ↦ sub_nonneg.mpr (by
    have hpos : 0 < 1 + ε * s := by nlinarith [hs.1]
    have hm := weight_pos ε s
    rw [rate, div_le_div_iff₀ (pow_pos hm 2) (pow_pos hpos 2), one_mul]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have h8 : (1 + ε * s) ^ 4 ≤ 8 * (1 + (ε ^ 2 * s ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (ε * s - 1), sq_nonneg ((ε * s) ^ 2 - 1),
        mul_nonneg (sq_nonneg (ε * s)) (sq_nonneg (ε * s - 1))]
    rw [← weight_pow_four] at h8
    nlinarith [pow_pos hm 4]))
  have h := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [clock_zero, mul_zero, zero_div, sub_zero] at h
  have hpos : 0 < 1 + ε * t := by nlinarith
  have hle : 3 * t / (1 + ε * t) ≤ 3 / ε := by
    rw [div_le_div_iff₀ hpos hε]
    nlinarith
  linarith

/-- The coefficient `κ = 2 + ε⁴t²/(1 + ε⁴t⁴)` of the normal form `w_θθ = κ w`. -/
def stiffness (ε t : ℝ) : ℝ := 2 + ε ^ 4 * t ^ 2 / (1 + (ε ^ 2 * t ^ 2) ^ 2)

/-- `κ ≥ 2`. -/
theorem two_le_stiffness (ε t : ℝ) : 2 ≤ stiffness ε t :=
  le_add_of_nonneg_right (by positivity)

/-- `κ ≤ 2 + ε²/2`. -/
theorem stiffness_le (ε t : ℝ) : stiffness ε t ≤ 2 + ε ^ 2 / 2 := by
  refine add_le_add_right ?_ 2
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (ε ^ 2 * t ^ 2 - 1))]

/-- `κ ≤ 2 + ε⁴` on `[0, 1]`. -/
theorem stiffness_le_of_mem_Icc {ε t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : stiffness ε t ≤ 2 + ε ^ 4 := by
  refine add_le_add_right ?_ 2
  rw [div_le_iff₀ (by positivity)]
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  nlinarith [mul_nonneg (pow_nonneg (sq_nonneg ε) 2) (sq_nonneg (ε ^ 2 * t ^ 2)),
    mul_le_mul_of_nonneg_left ht2 (pow_nonneg (sq_nonneg ε) 2)]

/-- `κ` in terms of the weight. -/
private theorem stiffness_eq (ε t : ℝ) :
    stiffness ε t = 2 + ε ^ 4 * t ^ 2 - ε ^ 8 * t ^ 6 / weight ε t ^ 4 := by
  rw [weight_pow_four, stiffness]
  field_simp
  ring

/-- The upper rate `√(2 + ε²/2)` of the normal form. The lower rate is `√2`. -/
def upperRate (ε : ℝ) : ℝ := √(2 + ε ^ 2 / 2)

/-- `√2² ≤ κ ≤ upperRate²`. -/
theorem stiffness_mem (ε t : ℝ) :
    √2 ^ 2 ≤ stiffness ε t ∧ stiffness ε t ≤ upperRate ε ^ 2 := by
  rw [sq_sqrt (by norm_num), upperRate, sq_sqrt (by positivity)]
  exact ⟨two_le_stiffness ε t, stiffness_le ε t⟩

/-- `7/5 ≤ √2`. -/
private theorem seven_fifths_le_sqrt_two : (7 / 5 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)

/-- `√2 ≤ upperRate ε`. -/
theorem sqrt_two_le_upperRate (ε : ℝ) : √2 ≤ upperRate ε :=
  sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

/-- `upperRate ε ≤ 3/2` for `ε² ≤ 1/2`. -/
theorem upperRate_le {ε : ℝ} (hε : ε ^ 2 ≤ 1 / 2) : upperRate ε ≤ 3 / 2 :=
  sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩

/-- The two rates differ by at most `ε²/4`. -/
theorem upperRate_sub_le (ε : ℝ) : upperRate ε - √2 ≤ ε ^ 2 / 4 := by
  have h1 : upperRate ε ^ 2 = 2 + ε ^ 2 / 2 := sq_sqrt (by positivity)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr (sqrt_two_le_upperRate ε))
    (by linarith [seven_fifths_le_sqrt_two, sqrt_two_le_upperRate ε] :
      (0 : ℝ) ≤ upperRate ε + √2 - 2)]

/-! ### The normal form -/

/-- The normal-form amplitude `w = m V`. -/
@[expose] def amplitude (ε : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ := weight ε t * V t

/-- The explicit amplitude formula, available across module boundaries. -/
theorem amplitude_eq (ε : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    amplitude ε V t = weight ε t * V t := rfl

/-- The normal-form momentum `p = ((1 + ε⁴t⁴) V' + ε⁴t³ V)/m`. -/
@[expose] def momentum (ε : ℝ) (V V₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((1 + (ε ^ 2 * t ^ 2) ^ 2) * V₁ t + ε ^ 4 * t ^ 3 * V t) / weight ε t

/-- The momentum formula in terms of the fourth power of the weight. -/
theorem momentum_eq (ε : ℝ) (V V₁ : ℝ → ℝ) (t : ℝ) :
    momentum ε V V₁ t =
      (weight ε t ^ 4 * V₁ t + ε ^ 4 * t ^ 3 * V t) / weight ε t := by
  rw [momentum, weight_pow_four]

/-- `w(0) = V(0)`. -/
theorem amplitude_zero (ε : ℝ) (V : ℝ → ℝ) : amplitude ε V 0 = V 0 := by
  simp [amplitude, weight_zero]

/-- `p(0) = V'(0)`. -/
theorem momentum_zero (ε : ℝ) (V V₁ : ℝ → ℝ) : momentum ε V V₁ 0 = V₁ 0 := by
  simp [momentum, weight_zero]

/-- **Normal form of (4.21).** For a solution `V` of `((1 + ε⁴t⁴) V')' = 2 (1 - ε⁴t²) V` on
`[a, b]`, the pair `w = m V`, `p = ((1 + ε⁴t⁴) V' + ε⁴t³ V)/m` solves `w' = ρ p`, `p' = ρ κ w` with
`ρ = 1/m²` and `κ = 2 + ε⁴t²/(1 + ε⁴t⁴)`. -/
theorem solves_normalForm {ε a b : ℝ} {V V₁ : ℝ → ℝ}
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (V₁ t) t)
    (hflux : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t) :
    Solves (rate ε) (stiffness ε) (amplitude ε V) (momentum ε V V₁) a b := by
  constructor
  · intro t ht
    have hm := weight_pos ε t
    refine ((hasDerivAt_weight ε t).mul (hV t ht)).congr_deriv ?_
    rw [rate, momentum, ← weight_pow_four]
    field_simp
    ring
  · intro t ht
    have hm := weight_pos ε t
    have hcube : HasDerivAt (fun s : ℝ ↦ ε ^ 4 * s ^ 3) (3 * ε ^ 4 * t ^ 2) t := by cas
    refine (((hflux t ht).add (hcube.mul (hV t ht))).div (hasDerivAt_weight ε t)
      hm.ne').congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [stiffness_eq, rate, amplitude, ← weight_pow_four]
    field_simp
    ring

/-- The Liouville substitution with independent forcing in both scalar
state equations. This is the exact convention used in perturbation theory. -/
theorem forced_normalForm {ε t : ℝ} {Y Y₁ : ℝ → ℝ} {f g : ℝ}
    (hY : HasDerivAt Y (Y₁ t + f) t)
    (hflux : HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t +
        (1 + (ε ^ 2 * t ^ 2) ^ 2) * g) t) :
    HasDerivAt (amplitude ε Y)
      (rate ε t * momentum ε Y Y₁ t + weight ε t * f) t ∧
    HasDerivAt (momentum ε Y Y₁)
      (rate ε t * stiffness ε t * amplitude ε Y t +
        (ε ^ 4 * t ^ 3 / weight ε t * f + weight ε t ^ 3 * g)) t := by
  have hm := weight_pos ε t
  constructor
  · apply ((hasDerivAt_weight ε t).mul hY).congr_deriv
    rw [rate, momentum, ← weight_pow_four]
    field_simp
    ring
  · have hcube : HasDerivAt (fun s : ℝ ↦ ε ^ 4 * s ^ 3) (3 * ε ^ 4 * t ^ 2) t := by cas
    apply (((hflux.add (hcube.mul hY)).div (hasDerivAt_weight ε t) hm.ne')).congr_deriv
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [stiffness_eq, rate, amplitude, ← weight_pow_four]
    field_simp
    ring

/-- The clock has derivative `rate ε` on every interval. -/
private theorem clock_on (ε a b : ℝ) : ∀ t ∈ Icc a b, HasDerivAt (clock ε) (rate ε t) t :=
  fun t _ ↦ hasDerivAt_clock ε t

/-- The rate is nonnegative on every interval. -/
private theorem rate_on (ε a b : ℝ) : ∀ t ∈ Icc a b, 0 ≤ rate ε t :=
  fun t _ ↦ (rate_pos ε t).le

/-- The stiffness lies between the squared rates on every interval. -/
private theorem stiffness_on (ε a b : ℝ) :
    ∀ t ∈ Icc a b, √2 ^ 2 ≤ stiffness ε t ∧ stiffness ε t ≤ upperRate ε ^ 2 :=
  fun t _ ↦ stiffness_mem ε t

/-- `exp (-v) ≤ 1/v` for `v > 0`. -/
private theorem exp_neg_le_one_div {v : ℝ} (hv : 0 < v) : exp (-v) ≤ 1 / v := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hv (by linarith [add_one_le_exp v])

/-- If `exp (-2u) ≤ δ`, then `(1 - δ) cosh u ≤ (1 + δ) sinh u`: this is `tanh u ≥ (1-δ)/(1+δ)`
and `coth u ≤ (1+δ)/(1-δ)`. -/
private theorem cosh_le_sinh_of_exp_le {u δ : ℝ} (h : exp (-(2 * u)) ≤ δ) :
    (1 - δ) * cosh u ≤ (1 + δ) * sinh u := by
  have he : exp (-u) = exp (-(2 * u)) * exp u := by
    rw [← exp_add]
    ring_nf
  rw [cosh_eq, sinh_eq, he]
  nlinarith [mul_le_mul_of_nonneg_right h (exp_pos u).le]

/-- `4 ε⁴t³ ≤ 1 + ε⁴t⁴` for `0 < ε ≤ 1/4` and `t ≥ 0`. -/
theorem four_mul_le_weight_pow {ε t : ℝ} (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (ht : 0 ≤ t) :
    4 * (ε ^ 4 * t ^ 3) ≤ 1 + (ε ^ 2 * t ^ 2) ^ 2 := by
  have hx : 0 ≤ ε * t := by positivity
  have h1 : (ε * t) ^ 3 ≤ 1 + (ε * t) ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (ε * t - 1))
      (by positivity : (0 : ℝ) ≤ (ε * t) ^ 2 + ε * t + 1)]
  calc 4 * (ε ^ 4 * t ^ 3) = 4 * ε * (ε * t) ^ 3 := by ring
    _ ≤ (ε * t) ^ 3 := by nlinarith [pow_nonneg hx 3]
    _ ≤ 1 + (ε * t) ^ 4 := h1
    _ = 1 + (ε ^ 2 * t ^ 2) ^ 2 := by ring

/-- `θ(t) ≥ 7/(10ε)` for `t ≥ 1/ε`. -/
private theorem clock_ge {ε t : ℝ} (hε : 0 < ε) (ht : 1 / ε ≤ t) : 7 / (10 * ε) ≤ clock ε t := by
  have h1 : 7 / 10 * (1 / ε) ≤ clock ε (1 / ε) :=
    mul_le_clock (by norm_num) (by
      have h : ε ^ 2 * (1 / ε) ^ 2 = 1 := by field_simp
      rw [h]
      norm_num) ⟨by positivity, le_rfl⟩
  calc 7 / (10 * ε) = 7 / 10 * (1 / ε) := by field_simp
    _ ≤ clock ε (1 / ε) := h1
    _ ≤ clock ε t := clock_mono ε ht

section Primary

variable {ε : ℝ} {V V₁ : ℝ → ℝ}
  (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
  (hflux : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
    (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
  (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0)

include hV hflux

/-- The normal form of a solution on `t ≥ 0`, on `[0, T]`. -/
private theorem solvesOn (T : ℝ) :
    Solves (rate ε) (stiffness ε) (amplitude ε V) (momentum ε V V₁) 0 T :=
  solves_normalForm (fun t ht ↦ hV t ht.1) (fun t ht ↦ hflux t ht.1)

include hV0 hV₁0

/-- For `V(0) = 1` and `V'(0) ≥ 0` the normal-form pair stays in the quadrant `w > 0`, `p ≥ 0`,
for all `t ≥ 0` and every real `ε`. -/
theorem normalForm_pos : ∀ t, 0 ≤ t → 0 < amplitude ε V t ∧ 0 ≤ momentum ε V V₁ t := fun t ht ↦
  (solvesOn hV hflux t).pos (rate_on ε 0 t) (fun s _ ↦ zero_le_two.trans (two_le_stiffness ε s))
    (by rw [amplitude_zero, hV0]; exact one_pos) (by rwa [momentum_zero]) t ⟨ht, le_rfl⟩

/-- A solution of (4.21) with `V(0) = 1` and `V'(0) ≥ 0` is positive for all `t ≥ 0`. -/
theorem scalarODE_global_positive : ∀ t, 0 ≤ t → 0 < V t := fun t ht ↦
  (mul_pos_iff_of_pos_left (weight_pos ε t)).mp (normalForm_pos hV hflux hV0 hV₁0 t ht).1

/-- The momentum is nonnegative: `(1 + ε⁴t⁴) V' + ε⁴t³ V ≥ 0` for all `t ≥ 0`. -/
theorem scalarODE_flux_nonneg :
    ∀ t, 0 ≤ t → 0 ≤ (1 + (ε ^ 2 * t ^ 2) ^ 2) * V₁ t + ε ^ 4 * t ^ 3 * V t := by
  intro t ht
  have h := mul_nonneg (normalForm_pos hV hflux hV0 hV₁0 t ht).2 (weight_pos ε t).le
  rwa [momentum, div_mul_cancel₀ _ (weight_pos ε t).ne'] at h

/-- The ideal size `√(1 + ε⁴t⁴) V(t)` is nondecreasing on `t ≥ 0`: it is the weight times the
amplitude, and both are nondecreasing. -/
theorem scalarODE_size_monotoneOn :
    MonotoneOn (fun t ↦ √(1 + (ε ^ 2 * t ^ 2) ^ 2) * V t) (Ici 0) := by
  intro s hs t _ hst
  have hs0 : (0 : ℝ) ≤ s := hs
  have hmono := ((solvesOn hV hflux t).monotoneOn (rate_on ε 0 t)
    (fun r _ ↦ zero_le_two.trans (two_le_stiffness ε r))
    (by rw [amplitude_zero, hV0]; exact one_pos) (by rwa [momentum_zero])).1
  have hw : amplitude ε V s ≤ amplitude ε V t := hmono ⟨hs0, hst⟩ ⟨hs0.trans hst, le_rfl⟩ hst
  have hpos := (normalForm_pos hV hflux hV0 hV₁0 s hs0).1
  simp only [sqrt_eq_weight_sq]
  calc weight ε s ^ 2 * V s = weight ε s * amplitude ε V s := by rw [amplitude]; ring
    _ ≤ weight ε t * amplitude ε V t :=
      mul_le_mul (weight_le_weight ε hs0 hst) hw hpos.le (weight_pos ε t).le
    _ = weight ε t ^ 2 * V t := by rw [amplitude]; ring

/-- Amplification (4.22), carried past `x = 1`: `exp (1/(4ε)) ≤ ε T V(T)` for `T ≥ 1/ε`. The
amplitude dominates `cosh (√2 θ)`, and `θ(T) ≥ 7/(10ε)`. -/
theorem scalarODE_exp_le (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) {T : ℝ} (hT : 1 / ε ≤ T) :
    exp (1 / (4 * ε)) ≤ ε * T * V T := by
  have hT0 : 0 < T := (by positivity : 0 < 1 / ε).trans_le hT
  have hx : 1 ≤ ε * T := by
    have := (div_le_iff₀ hε).mp hT
    linarith
  have hgrow := (solvesOn hV hflux T).cosh_le (clock_on ε 0 T) (rate_on ε 0 T)
    (stiffness_on ε 0 T) (by rw [amplitude_zero, hV0]; exact one_pos) (by rwa [momentum_zero])
    T ⟨hT0.le, le_rfl⟩
  rw [amplitude_zero, hV0, clock_zero, sub_zero, one_mul] at hgrow
  have harg : 49 / (50 * ε) ≤ √2 * clock ε T :=
    calc 49 / (50 * ε) = 7 / 5 * (7 / (10 * ε)) := by
          field_simp
          norm_num
      _ ≤ √2 * clock ε T :=
        mul_le_mul seven_fifths_le_sqrt_two (clock_ge hε hT) (by positivity) (sqrt_nonneg 2)
  have hcosh : exp (49 / (50 * ε)) / 2 ≤ cosh (√2 * clock ε T) := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr harg, exp_pos (-(√2 * clock ε T))]
  have hm := weight_pos ε T
  have hmle : weight ε T ≤ 6 / 5 * (ε * T) := by
    refine (pow_le_pow_iff_left₀ hm.le (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    have hx4 : 1 ≤ (ε * T) ^ 4 := one_le_pow₀ hx
    rw [weight_pow_four]
    nlinarith
  have hVpos := scalarODE_global_positive hV hflux hV0 hV₁0 T hT0.le
  have hw : amplitude ε V T ≤ 6 / 5 * (ε * T * V T) := by
    rw [amplitude]
    nlinarith [mul_le_mul_of_nonneg_right hmle hVpos.le]
  have hsplit : exp (49 / (50 * ε)) = exp (1 / (4 * ε)) * exp (73 / (100 * ε)) := by
    rw [← exp_add]
    congr 1
    field_simp
    norm_num
  have hbig : 12 / 5 ≤ exp (73 / (100 * ε)) := by
    have h73 : (73 / 25 : ℝ) ≤ 73 / (100 * ε) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith [add_one_le_exp (73 / (100 * ε))]
  nlinarith [mul_le_mul_of_nonneg_left hbig (exp_pos (1 / (4 * ε))).le]

/-- **Direction in the normal form**, the estimates (4.23) and (4.24). For `t ≥ 1/ε` the ratio
`R = p/w` satisfies `√2 (1 - ε) ≤ (1 + ε) R` and `(1 - ε) R ≤ √(2 + ε²/2) (1 + ε)`, uniformly in the
initial slope `V'(0) ≥ 0`. -/
theorem normalForm_direction (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) {t : ℝ} (ht : 1 / ε ≤ t) :
    √2 * (1 - ε) * amplitude ε V t ≤ (1 + ε) * momentum ε V V₁ t ∧
      (1 - ε) * momentum ε V V₁ t ≤ upperRate ε * (1 + ε) * amplitude ε V t := by
  have ht0 : 0 < t := (by positivity : 0 < 1 / ε).trans_le ht
  have hmem : t ∈ Icc 0 t := ⟨ht0.le, le_rfl⟩
  have hS := solvesOn hV hflux t
  have hw0 : 0 < amplitude ε V 0 := by rw [amplitude_zero, hV0]; exact one_pos
  have hp0 : 0 ≤ momentum ε V V₁ 0 := by rwa [momentum_zero]
  obtain ⟨hw, -⟩ := normalForm_pos hV hflux hV0 hV₁0 t ht0.le
  have hθ := clock_ge hε ht
  have hθ0 : 0 < clock ε t := lt_of_lt_of_le (by positivity) hθ
  have hhi := sqrt_two_le_upperRate ε
  have h2 : (0 : ℝ) < √2 := by positivity
  have hdecay : ∀ c : ℝ, √2 ≤ c → exp (-(2 * (c * clock ε t))) ≤ ε := by
    intro c hc
    have harg : 1 / ε ≤ 2 * (c * clock ε t) := by
      have h1 : 7 / 5 * (7 / (10 * ε)) ≤ c * clock ε t :=
        mul_le_mul (seven_fifths_le_sqrt_two.trans hc) hθ (by positivity) (h2.le.trans hc)
      have h3 : 1 / ε ≤ 2 * (7 / 5 * (7 / (10 * ε))) := by
        rw [div_le_iff₀ hε]
        field_simp
        norm_num
      linarith
    calc exp (-(2 * (c * clock ε t))) ≤ exp (-(1 / ε)) := exp_le_exp.mpr (by linarith)
      _ ≤ 1 / (1 / ε) := exp_neg_le_one_div (by positivity)
      _ = ε := one_div_one_div ε
  have hlo := hS.tanh_le (clock_on ε 0 t) (rate_on ε 0 t) (stiffness_on ε 0 t) hw0 hp0 t hmem
  have hup := hS.le_coth (clock_on ε 0 t) (rate_on ε 0 t) (stiffness_on ε 0 t) (h2.le.trans hhi)
    hw0 hp0 t hmem
  rw [clock_zero, sub_zero] at hlo hup
  have hcl := cosh_le_sinh_of_exp_le (hdecay √2 le_rfl)
  have hcu := cosh_le_sinh_of_exp_le (hdecay (upperRate ε) hhi)
  constructor
  · refine le_of_mul_le_mul_right ?_ (cosh_pos (√2 * clock ε t))
    nlinarith [mul_le_mul_of_nonneg_left hcl (mul_nonneg h2.le hw.le),
      mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ 1 + ε)]
  · refine le_of_mul_le_mul_right ?_
      (sinh_pos_iff.mpr (mul_pos (h2.trans_le hhi) hθ0))
    nlinarith [mul_le_mul_of_nonneg_left hcu (mul_nonneg (h2.le.trans hhi) hw.le),
      mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℝ) ≤ 1 - ε)]

/-- **The direction estimate (4.24).** With `t = 1/(εy)`, the reciprocal slope
`z = (V'(t)/V(t) + εy)/y²` of §4.4 satisfies `0 ≤ z ≤ 4` and `|z² - 2/(1 + y⁴)| ≤ 360 ε` for all
`0 < y ≤ 1`, uniformly in the initial slope. In the normal form
`z = R/√(1 + y⁴) + ε y³/(1 + y⁴)` with `R = p/w`. -/
theorem scalarODE_direction (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    0 ≤ (V₁ (y⁻¹ / ε) / V (y⁻¹ / ε) + ε * y) / y ^ 2 ∧
      (V₁ (y⁻¹ / ε) / V (y⁻¹ / ε) + ε * y) / y ^ 2 ≤ 4 ∧
      |((V₁ (y⁻¹ / ε) / V (y⁻¹ / ε) + ε * y) / y ^ 2) ^ 2 - 2 / (1 + y ^ 4)| ≤ 360 * ε := by
  obtain ⟨t, ht_def⟩ : ∃ t, t = y⁻¹ / ε := ⟨_, rfl⟩
  rw [← ht_def]
  obtain ⟨z, hz_def⟩ : ∃ z, z = (V₁ t / V t + ε * y) / y ^ 2 := ⟨_, rfl⟩
  rw [← hz_def]
  have ht : 1 / ε ≤ t := by
    rw [ht_def]
    exact div_le_div_of_nonneg_right ((one_le_inv₀ hy).mpr hy1) hε.le
  have ht0 : 0 < t := (by positivity : 0 < 1 / ε).trans_le ht
  obtain ⟨hlo, hup⟩ := normalForm_direction hV hflux hV0 hV₁0 hε hεsmall ht
  obtain ⟨hw, hp⟩ := normalForm_pos hV hflux hV0 hV₁0 t ht0.le
  have hVpos := scalarODE_global_positive hV hflux hV0 hV₁0 t ht0.le
  have hm := weight_pos ε t
  have hym : y ^ 4 * weight ε t ^ 4 = y ^ 4 + 1 := by
    rw [weight_pow_four, ht_def]
    field_simp
  have hc : ε ^ 4 * t ^ 3 = ε / y ^ 3 := by
    rw [ht_def]
    field_simp
  -- The ratio `R = p/w` and its bounds.
  obtain ⟨R, hRdef⟩ : ∃ R, R = momentum ε V V₁ t / amplitude ε V t := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hRdef ▸ div_nonneg hp hw.le
  have hRlo : √2 * (1 - ε) ≤ (1 + ε) * R := by
    rw [hRdef, mul_div_assoc', le_div_iff₀ hw]
    exact hlo
  have hRhi : (1 - ε) * R ≤ upperRate ε * (1 + ε) := by
    rw [hRdef, mul_div_assoc', div_le_iff₀ hw]
    exact hup
  have hhi32 := upperRate_le (ε := ε) (by nlinarith only [hε, hεsmall])
  have hhi0 : 0 ≤ upperRate ε := sqrt_nonneg _
  have hR52 : R ≤ 5 / 2 := by nlinarith only [hRhi, hR0, hhi32, hhi0, hε, hεsmall]
  have hRsq_lo : 2 - 20 * ε ≤ R ^ 2 := by
    have hsq : (√2 * (1 - ε)) ^ 2 ≤ ((1 + ε) * R) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg 2) (by linarith only [hεsmall])) hRlo 2
    rw [mul_pow, sq_sqrt (by norm_num), mul_pow] at hsq
    have hpoly : (1 + ε) ^ 2 * (2 - 20 * ε) ≤ 2 * (1 - ε) ^ 2 := by
      nlinarith only [hε, pow_pos hε 2, pow_pos hε 3]
    exact le_of_mul_le_mul_left (hpoly.trans hsq) (by positivity)
  have hRsq_hi : R ^ 2 ≤ 2 + 20 * ε := by
    have hsq : ((1 - ε) * R) ^ 2 ≤ (upperRate ε * (1 + ε)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith only [hεsmall]) hR0) hRhi 2
    rw [mul_pow, mul_pow, upperRate, sq_sqrt (by positivity)] at hsq
    have hpoly : (2 + ε ^ 2 / 2) * (1 + ε) ^ 2 ≤ (1 - ε) ^ 2 * (2 + 20 * ε) := by
      nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hεsmall),
        mul_nonneg (pow_nonneg hε.le 3) (sub_nonneg.mpr hεsmall), hε, pow_pos hε 3]
    exact le_of_mul_le_mul_left (hsq.trans hpoly)
      (pow_pos (by linarith only [hεsmall] : (0 : ℝ) < 1 - ε) 2)
  -- The reciprocal slope in terms of `R` and `a = 1/(y² m²) = 1/√(1 + y⁴)`.
  obtain ⟨a, hadef⟩ : ∃ a, a = 1 / (y ^ 2 * weight ε t ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := hadef ▸ by positivity
  have ha2 : a ^ 2 = 1 / (1 + y ^ 4) := by
    have h : (y ^ 2 * weight ε t ^ 2) ^ 2 = y ^ 4 * weight ε t ^ 4 := by ring
    rw [hadef, div_pow, one_pow, h, hym, add_comm]
  have ha2le : a ^ 2 ≤ 1 := by
    rw [ha2, div_le_one (by positivity)]
    linarith only [pow_pos hy 4]
  have ha1 : a ≤ 1 := (sq_le_one_iff₀ ha0.le).mp ha2le
  have hz : z = R * a + ε * y ^ 3 * a ^ 2 := by
    have hR : R = weight ε t ^ 2 * (V₁ t / V t) + ε / y ^ 3 / weight ε t ^ 2 := by
      rw [hRdef, momentum, amplitude, ← weight_pow_four, hc]
      field_simp
    have hminv : 1 / weight ε t ^ 4 = y ^ 4 / (y ^ 4 + 1) := by
      rw [← hym]
      field_simp
    calc z = V₁ t / V t / y ^ 2 + (ε / y ^ 5 + ε / y) * (y ^ 4 / (y ^ 4 + 1)) := by
          rw [hz_def]
          field_simp
          ring
      _ = V₁ t / V t / y ^ 2 + (ε / y ^ 5 + ε / y) * (1 / weight ε t ^ 4) := by rw [hminv]
      _ = R * a + ε * y ^ 3 * a ^ 2 := by
          rw [hR, hadef]
          field_simp
          ring
  have hy3 : y ^ 3 ≤ 1 := pow_le_one₀ hy.le hy1
  have hterm : 0 ≤ ε * y ^ 3 * a ^ 2 ∧ ε * y ^ 3 * a ^ 2 ≤ ε := by
    have h1 : y ^ 3 * a ^ 2 ≤ 1 * 1 := mul_le_mul hy3 ha2le (sq_nonneg a) zero_le_one
    exact ⟨by positivity, by nlinarith only [mul_le_mul_of_nonneg_left h1 hε.le]⟩
  have hRa : 0 ≤ R * a ∧ R * a ≤ 5 / 2 :=
    ⟨mul_nonneg hR0 ha0.le,
      by nlinarith only [mul_le_mul hR52 ha1 ha0.le (by norm_num : (0 : ℝ) ≤ 5 / 2)]⟩
  refine ⟨by rw [hz]; linarith only [hterm.1, hRa.1],
    by rw [hz]; linarith only [hterm.2, hRa.2, hεsmall], ?_⟩
  have hid : z ^ 2 - 2 / (1 + y ^ 4) =
      (R ^ 2 - 2) * a ^ 2 + 2 * (R * a) * (ε * y ^ 3 * a ^ 2) + (ε * y ^ 3 * a ^ 2) ^ 2 := by
    rw [hz, show (2 : ℝ) / (1 + y ^ 4) = 2 * (1 / (1 + y ^ 4)) by ring, ← ha2]
    ring
  have h1 : |(R ^ 2 - 2) * a ^ 2| ≤ 20 * ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    have hR : |R ^ 2 - 2| ≤ 20 * ε :=
      abs_le.mpr ⟨by linarith only [hRsq_lo], by linarith only [hRsq_hi]⟩
    have := mul_le_mul hR ha2le (sq_nonneg a) (by positivity : (0 : ℝ) ≤ 20 * ε)
    linarith only [this]
  have h2 : 0 ≤ 2 * (R * a) * (ε * y ^ 3 * a ^ 2) ∧
      2 * (R * a) * (ε * y ^ 3 * a ^ 2) ≤ 5 * ε := by
    refine ⟨mul_nonneg (mul_nonneg zero_le_two hRa.1) hterm.1, ?_⟩
    nlinarith only [mul_le_mul hRa.2 hterm.2 hterm.1 (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  have h3 : 0 ≤ (ε * y ^ 3 * a ^ 2) ^ 2 ∧ (ε * y ^ 3 * a ^ 2) ^ 2 ≤ ε := by
    refine ⟨sq_nonneg _, ?_⟩
    nlinarith only [mul_le_mul hterm.2 hterm.2 hterm.1 hε.le, hε, hεsmall]
  rw [hid]
  have h1' := abs_le.mp h1
  exact abs_le.mpr ⟨by linarith only [h1'.1, h2.1, h3.1, hε],
    by linarith only [h1'.2, h2.2, h3.2, hε]⟩

/-- For `t ≥ 1` the momentum is at most three times the amplitude: in the original variables,
`(1 + ε⁴t⁴) V' + ε⁴t³ V ≤ 3 √(1 + ε⁴t⁴) V`. With `scalarODE_flux_nonneg` this bounds the
logarithmic derivative `V'/V` uniformly in the initial slope. -/
theorem scalarODE_flux_le (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) : ∀ t, 1 ≤ t →
    (1 + (ε ^ 2 * t ^ 2) ^ 2) * V₁ t + ε ^ 4 * t ^ 3 * V t ≤
      3 * (√(1 + (ε ^ 2 * t ^ 2) ^ 2) * V t) := by
  intro t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hmem : t ∈ Icc 0 t := ⟨ht0, le_rfl⟩
  obtain ⟨hw, -⟩ := normalForm_pos hV hflux hV0 hV₁0 t ht0
  have hθ : 499 / 500 ≤ clock ε t := by
    have h1 : 499 / 500 * 1 ≤ clock ε 1 :=
      mul_le_clock (by norm_num) (by
        have h4 : ε ^ 4 ≤ 1 / 256 := by
          have := pow_le_pow_left₀ hε.le hεsmall 4
          norm_num at this
          exact this
        nlinarith) ⟨zero_le_one, le_rfl⟩
    linarith [clock_mono ε ht]
  have hhi := sqrt_two_le_upperRate ε
  have hhi32 := upperRate_le (ε := ε) (by nlinarith)
  have hu : 1 ≤ upperRate ε * clock ε t := by
    nlinarith [seven_fifths_le_sqrt_two,
      mul_le_mul (seven_fifths_le_sqrt_two.trans hhi) hθ (by norm_num) (sqrt_nonneg _)]
  have hdecay : exp (-(2 * (upperRate ε * clock ε t))) ≤ 1 / 3 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [add_one_le_exp (2 * (upperRate ε * clock ε t))])
  have hcs := cosh_le_sinh_of_exp_le hdecay
  have hup := (solvesOn hV hflux t).le_coth (clock_on ε 0 t) (rate_on ε 0 t)
    (stiffness_on ε 0 t) (sqrt_nonneg _) (by rw [amplitude_zero, hV0]; exact one_pos)
    (by rwa [momentum_zero]) t hmem
  rw [clock_zero, sub_zero] at hup
  have hs : 0 < sinh (upperRate ε * clock ε t) := sinh_pos_iff.mpr (by linarith)
  have hhi0 : 0 ≤ upperRate ε := sqrt_nonneg _
  have hp3 : momentum ε V V₁ t ≤ 3 * amplitude ε V t := by
    refine le_of_mul_le_mul_left ?_ hs
    linarith only [hup, mul_le_mul_of_nonneg_left hcs (mul_nonneg hhi0 hw.le),
      mul_le_mul_of_nonneg_right hhi32 (mul_nonneg hs.le hw.le)]
  have h := mul_le_mul_of_nonneg_right hp3 (weight_pos ε t).le
  rw [momentum, div_mul_cancel₀ _ (weight_pos ε t).ne', amplitude] at h
  rw [sqrt_eq_weight_sq]
  linarith

end Primary

/-- A fixed upper bound for the zero-slope reference solution on `[0,1]`. -/
theorem scalarODE_zero_slope_prefix_upper {ε : ℝ} {U U₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hU : ∀ t ∈ Icc 0 1, HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t ∈ Icc 0 1,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) :
    ∀ t ∈ Icc 0 1, U t ≤ exp 3 := by
  intro t ht
  have hS := solves_normalForm hU hfluxU
  have hw0 : 0 < amplitude ε U 0 := by rw [amplitude_zero, hU0]; exact one_pos
  have hp0 : momentum ε U U₁ 0 = 0 := by rw [momentum_zero, hU₁0]
  have hhi0 : 0 < upperRate ε := lt_of_lt_of_le (by positivity) (sqrt_two_le_upperRate ε)
  have hhi32 := upperRate_le (ε := ε) (by nlinarith)
  have hup := hS.le_cosh_add_sinh (clock_on ε 0 1) (rate_on ε 0 1) (stiffness_on ε 0 1) hhi0 hw0
    hp0.ge t ht
  rw [hp0, zero_div, zero_mul, add_zero, amplitude_zero, hU0, one_mul, clock_zero, sub_zero] at hup
  have hx0 : 0 ≤ upperRate ε * clock ε t := mul_nonneg hhi0.le (clock_nonneg ε ht.1)
  have hx : upperRate ε * clock ε t ≤ 3 := by
    nlinarith [mul_le_mul hhi32 ((clock_le_self ε ht.1).trans ht.2) (clock_nonneg ε ht.1)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hcosh : cosh (upperRate ε * clock ε t) ≤ exp 3 := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr hx,
      exp_le_exp.mpr (by linarith : -(upperRate ε * clock ε t) ≤ 3)]
  have hpos := (hS.pos (rate_on ε 0 1) (fun s _ ↦ zero_le_two.trans (two_le_stiffness ε s)) hw0
    hp0.ge t ht).1
  have hUt : 0 < U t := (mul_pos_iff_of_pos_left (weight_pos ε t)).mp hpos
  have hle : U t ≤ amplitude ε U t := by
    rw [amplitude]
    nlinarith [one_le_weight ε t]
  linarith

section Pair

variable {ε : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
  (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
  (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
  (hfluxF : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * F₁ s)
    (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * F t) t)
  (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
    (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)

include hF hZ hfluxF hfluxZ

/-- Uniqueness for (4.21): two solutions with the same value and derivative at `0` agree, with
their derivatives, for all `t ≥ 0` and every real `ε`. The squared norm of the normal form of the
difference is at most `exp (2 hi θ)` times its initial value, which is zero. -/
theorem scalarODE_eq_of_initial (h0 : F 0 = Z 0) (h1 : F₁ 0 = Z₁ 0) :
    ∀ t, 0 ≤ t → F t = Z t ∧ F₁ t = Z₁ t := by
  intro t ht
  have hhi : 0 < upperRate ε := lt_of_lt_of_le (by positivity) (sqrt_two_le_upperRate ε)
  have hE := ((solvesOn hF hfluxF t).sub (solvesOn hZ hfluxZ t)).energy_le
    (clock_on ε 0 t) (rate_on ε 0 t) (stiffness_on ε 0 t) hhi t ⟨ht, le_rfl⟩
  rw [amplitude_zero, amplitude_zero, momentum_zero, momentum_zero, h0, h1, sub_self, sub_self,
    zero_div, zero_pow two_ne_zero, add_zero, mul_zero] at hE
  have hw : amplitude ε F t = amplitude ε Z t :=
    sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (by
      linarith only [hE, sq_nonneg (amplitude ε F t - amplitude ε Z t),
        sq_nonneg ((momentum ε F F₁ t - momentum ε Z Z₁ t) / upperRate ε)]))
  have hp : momentum ε F F₁ t = momentum ε Z Z₁ t :=
    sub_eq_zero.mp (((div_eq_zero_iff.mp ((pow_eq_zero_iff two_ne_zero).mp (by
      linarith only [hE, sq_nonneg (amplitude ε F t - amplitude ε Z t),
        sq_nonneg ((momentum ε F F₁ t - momentum ε Z Z₁ t) / upperRate ε)])))).resolve_right
          hhi.ne')
  have hm := weight_pos ε t
  have hFZ : F t = Z t := mul_left_cancel₀ hm.ne' hw
  refine ⟨hFZ, ?_⟩
  rw [momentum, momentum, hFZ, div_left_inj' hm.ne', add_left_inj] at hp
  exact mul_left_cancel₀ (by positivity) hp

/-- A larger initial slope gives faster growth: for `F(0) = Z(0) = 1` and `0 ≤ F'(0) ≤ Z'(0)`
the quotient `Z/F` is nondecreasing on `t ≥ 0`. -/
theorem scalarODE_div_monotoneOn (hF0 : F 0 = 1) (hZ0 : Z 0 = 1) (hF₁0 : 0 ≤ F₁ 0)
    (hslope : F₁ 0 ≤ Z₁ 0) : MonotoneOn (fun t ↦ Z t / F t) (Ici 0) := by
  intro s hs t _ hst
  have hs0 : (0 : ℝ) ≤ s := hs
  have hmono := (solvesOn hF hfluxF t).div_monotoneOn (solvesOn hZ hfluxZ t) (rate_on ε 0 t)
    (fun _ _ ↦ le_rfl) (fun r hr ↦ (normalForm_pos hF hfluxF hF0 hF₁0 r hr.1).1)
    (fun r hr ↦ (normalForm_pos hZ hfluxZ hZ0 (hF₁0.trans hslope) r hr.1).1.le)
    (by rw [amplitude_zero, amplitude_zero, momentum_zero, momentum_zero, hF0, hZ0]; linarith)
  have h := hmono ⟨hs0, hst⟩ ⟨hs0.trans hst, le_rfl⟩ hst
  simpa only [amplitude, mul_div_mul_left _ _ (weight_pos ε _).ne'] using h

/-- After time `1`, the solution with slope `lam ≥ 0` dominates the reference solution by
`6257391613/10000000000` times `(1 + lam)`, the bound (4.26). On `[0, 1]` the two normal forms
separate at least like `tanh (hi θ)/hi` with `hi = √2 m(1)²`, and `hi θ(1) ≥ √2`. -/
theorem scalarODE_slope_uniform_lower_rational {lam : ℝ} (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hlam : 0 ≤ lam) (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam) :
    ∀ t, 1 ≤ t → ((6257391613 / 10000000000) * (1 + lam)) * F t ≤ Z t := by
  intro t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hFpos := scalarODE_global_positive hF hfluxF hF0 hF₁0.ge
  obtain ⟨r, hr⟩ : ∃ r, r = weight ε 1 ^ 2 := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 1 + ε ^ 4 := by
    rw [hr, ← pow_mul, weight_pow_four]
    ring
  have hr1 : 1 ≤ r := hr ▸ one_le_pow₀ (one_le_weight ε 1)
  have hε4 : ε ^ 4 ≤ 1 / 256 := by
    have := pow_le_pow_left₀ hε.le hεsmall 4
    norm_num at this
    exact this
  have hrle : r ≤ 257 / 256 := by nlinarith
  have h2 : (0 : ℝ) < √2 := by positivity
  have hκ : ∀ s ∈ Icc (0 : ℝ) 1, (0 : ℝ) ^ 2 ≤ stiffness ε s ∧ stiffness ε s ≤ (√2 * r) ^ 2 := by
    intro s hs
    refine ⟨by linarith [two_le_stiffness ε s], ?_⟩
    rw [mul_pow, sq_sqrt (by norm_num), hr2]
    linarith [stiffness_le_of_mem_Icc (ε := ε) hs, pow_nonneg hε.le 4]
  have hsep := (solvesOn hF hfluxF 1).div_add_tanh_le (solvesOn hZ hfluxZ 1) (clock_on ε 0 1)
    (rate_on ε 0 1) hκ (by positivity) (by rw [amplitude_zero, hF0]; exact one_pos)
    (by rw [momentum_zero, hF₁0]) (by rw [momentum_zero, hZ₁0]; exact hlam) 1
    ⟨zero_le_one, le_rfl⟩
  rw [amplitude_zero, amplitude_zero, momentum_zero, hF0, hZ0, hZ₁0, clock_zero, sub_zero,
    div_one, div_one] at hsep
  have hθ : 1 / r ≤ clock ε 1 := by
    have h := mul_le_clock (ε := ε) (T := 1) (c := 1 / r) (by positivity) (by
      have : (ε ^ 2 * (1 : ℝ) ^ 2) ^ 2 = ε ^ 4 := by ring
      rw [this, ← hr2]
      field_simp
      exact le_rfl) (t := 1) ⟨zero_le_one, le_rfl⟩
    simpa using h
  have hx : √2 ≤ √2 * r * clock ε 1 := by
    have h1 : 1 ≤ r * clock ε 1 := by
      have := mul_le_mul_of_nonneg_left hθ (by linarith : (0 : ℝ) ≤ r)
      rwa [mul_one_div_cancel (by linarith : r ≠ 0)] at this
    nlinarith
  have htanh : tanh √2 ≤ sinh (√2 * r * clock ε 1) / cosh (√2 * r * clock ε 1) := by
    rw [tanh_eq_sinh_div_cosh, div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
    have h := sinh_nonneg_iff.mpr (sub_nonneg.mpr hx)
    rw [sinh_sub] at h
    linarith
  have hT0 : 0 ≤ tanh √2 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr h2.le) (cosh_pos _).le
  have hc : (6257391613 / 10000000000 : ℝ) ≤
      sinh (√2 * r * clock ε 1) / (√2 * r * cosh (√2 * r * clock ε 1)) :=
    calc (6257391613 / 10000000000 : ℝ) ≤ 256 / 257 * tanh √2 / √2 :=
          Core.CertifiedBounds.euler_reduction_integral_lower.le
      _ ≤ tanh √2 / (√2 * r) := by
          rw [div_le_div_iff₀ h2 (by positivity)]
          nlinarith [mul_nonneg hT0 h2.le]
      _ ≤ sinh (√2 * r * clock ε 1) / cosh (√2 * r * clock ε 1) / (√2 * r) :=
          div_le_div_of_nonneg_right htanh (by positivity)
      _ = _ := by rw [div_div, mul_comm (cosh _)]
  have h1 : 1 + lam * (6257391613 / 10000000000) ≤ Z 1 / F 1 := by
    have hrat : amplitude ε Z 1 / amplitude ε F 1 = Z 1 / F 1 := by
      simp only [amplitude, mul_div_mul_left _ _ (weight_pos ε _).ne']
    rw [← hrat]
    nlinarith [mul_le_mul_of_nonneg_left hc hlam]
  have h2' : Z 1 / F 1 ≤ Z t / F t :=
    scalarODE_div_monotoneOn hF hZ hfluxF hfluxZ hF0 hZ0 hF₁0.ge (by rw [hF₁0, hZ₁0]; exact hlam)
      (show (1 : ℝ) ∈ Ici 0 from zero_le_one) (show t ∈ Ici 0 from ht0) ht
  have h3 := (le_div_iff₀ (hFpos t ht0)).mp (h1.trans h2')
  linarith only [h3, hFpos t ht0]

end Pair

/-- The normal-form coefficients lie strictly between the constant ratio
barriers one and three halves in the actual small-parameter range. -/
theorem stiffness_between_reference_barriers {ε : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (t : ℝ) :
    (1 : ℝ) ^ 2 < stiffness ε t ∧ stiffness ε t < (3 / 2 : ℝ) ^ 2 := by
  have he2 : ε ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hεsmall 2
  constructor
  · linarith [two_le_stiffness ε t]
  · nlinarith [stiffness_le ε t]

/-- A uniformly balanced normal-form reference is available from the
zero-slope scalar solution alone; no second-solution hypothesis is added. -/
theorem scalarODE_exists_balanced_reference
    {ε : ℝ} {U U₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) :
    ∃ W P : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt W (rate ε t * P t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt P (rate ε t * stiffness ε t * W t) t) ∧
      ∀ t, 0 ≤ t →
        0 < W t ∧ W t ≤ P t ∧ P t ≤ (3 / 2) * W t ∧
          amplitude ε U t ≤ W t ∧ W t ≤ 2 * amplitude ε U t := by
  have hsol : ∀ T : ℝ,
      Solves (rate ε) (stiffness ε) (amplitude ε U) (momentum ε U U₁) 0 T :=
    fun T ↦ solves_normalForm (fun t ht ↦ hU t ht.1) (fun t ht ↦ hfluxU t ht.1)
  exact exists_balanced_reference (continuous_rate ε) (fun t _ ↦ rate_pos ε t)
    (fun t _ ↦ stiffness_between_reference_barriers hε hεsmall t)
    (fun t ht ↦ (hsol t).fst t ⟨ht, le_rfl⟩)
    (fun t ht ↦ (hsol t).snd t ⟨ht, le_rfl⟩)
    (fun t _ ↦ hasDerivAt_clock ε t)
    (fun t ht ↦ (normalForm_pos hU hfluxU hU0 hU₁0.ge t ht).1)
    (by simpa only [amplitude_zero] using hU0)
    (by simpa only [momentum_zero] using hU₁0)

/-- Positive-reference propagation improves the relative coefficient from
12 to 11/2, without comparing two exponential rates or bounding the clock. -/
theorem scalarODE_propagator_le_positive
    {ε a b : ℝ} {U U₁ Y Y₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (ha : 0 ≤ a) (hab : a ≤ b)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t) t) :
    |Y b| + |Y₁ b| ≤ (11 / 2) * √(1 + (ε ^ 2 * a ^ 2) ^ 2) *
      (U b / U a) * (|Y a| + |Y₁ a|) := by
  obtain ⟨W, P, hW, hP, hbounds⟩ :=
    scalarODE_exists_balanced_reference hε hεsmall hU hfluxU hU0 hU₁0
  have hb0 := ha.trans hab
  have hma := weight_pos ε a
  have hmb := weight_pos ε b
  have hUa := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge a ha
  have hUb := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge b hb0
  have hWa := (hbounds a ha).1
  have hWb := (hbounds b hb0).1
  let N := |Y a| + |Y₁ a|
  let M := weight ε a ^ 3 * N / W a
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMW : M * W a = weight ε a ^ 3 * N := div_mul_cancel₀ _ hWa.ne'
  have hda : 4 * (ε ^ 4 * a ^ 3) ≤ weight ε a ^ 4 :=
    (four_mul_le_weight_pow hε hεsmall ha).trans (weight_pow_four ε a).ge
  have hdb : 4 * (ε ^ 4 * b ^ 3) ≤ weight ε b ^ 4 :=
    (four_mul_le_weight_pow hε hεsmall hb0).trans (weight_pow_four ε b).ge
  have hinit := normalForm_components_le_state (Y := Y a) (Y₁ := Y₁ a)
    (one_le_weight ε a) (by positivity : 0 ≤ ε ^ 4 * a ^ 3)
    (by nlinarith [show 0 ≤ ε ^ 4 * a ^ 3 by positivity])
  have href : Solves (rate ε) (stiffness ε) W P a b :=
    ⟨fun t ht ↦ hW t (ha.trans ht.1), fun t ht ↦ hP t (ha.trans ht.1)⟩
  have hprop := href.abs_le_mul_of_initial_le (solves_normalForm hY hfluxY)
    (fun t _ ↦ (rate_pos ε t).le)
    (fun t _ ↦ (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_stiffness ε t))
    (fun t ht ↦ (hbounds t (ha.trans ht.1)).1)
    (fun t ht ↦ (hbounds t (ha.trans ht.1)).1.trans_le (hbounds t (ha.trans ht.1)).2.1)
    (show |amplitude ε Y a| ≤ M * W a by
      rw [hMW]
      exact hinit.1)
    (show |momentum ε Y Y₁ a| ≤ M * P a by
      have hi : |momentum ε Y Y₁ a| ≤ M * W a := by
        rw [hMW, momentum, ← weight_pow_four]
        exact hinit.2
      exact hi.trans (mul_le_mul_of_nonneg_left (hbounds a ha).2.1 hM)) b ⟨hab, le_rfl⟩
  let H := M * W b / weight ε b
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hmH : weight ε b * H = M * W b := by dsimp [H]; field_simp
  have hstate : |Y b| + |Y₁ b| ≤ (11 / 4) * H := by
    apply state_le_normalForm_components (one_le_weight ε b)
      (by positivity : 0 ≤ ε ^ 4 * b ^ 3) hdb hH
    · rw [hmH]
      exact hprop.1
    · have hh := hprop.2.trans
        (mul_le_mul_of_nonneg_left (hbounds b hb0).2.2.1 hM)
      change |(weight ε b ^ 4 * Y₁ b + ε ^ 4 * b ^ 3 * Y b) / weight ε b| ≤
        (3 / 2) * weight ε b * H
      dsimp [momentum] at hh
      rw [← weight_pow_four] at hh
      nlinarith [hmH]
  have hMle : M ≤ weight ε a ^ 2 * N / U a := by
    have hmUa : 0 < weight ε a * U a := mul_pos hma hUa
    have hh := div_le_div_of_nonneg_left (mul_nonneg (pow_pos hma 3).le hN)
      hmUa (hbounds a ha).2.2.2.1
    have heq : weight ε a ^ 3 * N / (weight ε a * U a) =
        weight ε a ^ 2 * N / U a := by field_simp
    exact hh.trans_eq heq
  have hWle : W b / weight ε b ≤ 2 * U b := by
    apply (div_le_iff₀ hmb).mpr
    have hh := (hbounds b hb0).2.2.2.2
    simpa only [amplitude, mul_assoc, mul_comm, mul_left_comm] using hh
  have hHle : H ≤ 2 * weight ε a ^ 2 * (U b / U a) * N := by
    calc H = M * (W b / weight ε b) := by dsimp [H]; ring
      _ ≤ M * (2 * U b) := mul_le_mul_of_nonneg_left hWle hM
      _ ≤ (weight ε a ^ 2 * N / U a) * (2 * U b) :=
        mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = _ := by ring
  rw [sqrt_eq_weight_sq]
  exact hstate.trans (by nlinarith [hHle])

/-- Compatibility form of the positive-reference propagator bound. -/
theorem scalarODE_propagator_le
    {ε a b : ℝ} {U U₁ Y Y₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (ha : 0 ≤ a) (hab : a ≤ b)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t) t) :
    |Y b| + |Y₁ b| ≤ 12 * √(1 + (ε ^ 2 * a ^ 2) ^ 2) * (U b / U a) * (|Y a| + |Y₁ a|) := by
  have hpos := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  have hUa := hpos a ha
  have hUb := hpos b (ha.trans hab)
  refine (scalarODE_propagator_le_positive hε hεsmall ha hab hU hfluxU hU0 hU₁0
    hY hfluxY).trans ?_
  gcongr
  norm_num

/-- The positive-reference propagator has a quadratic horizon loss, with
constant six. All hypotheses match the original relative estimate. -/
theorem scalarODE_relative_propagator_quadratic
    {ε Θ a b : ℝ} {U U₁ Y Y₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t) t) :
    |Y b| + |Y₁ b| ≤ 6 * Θ ^ 2 * (U b / U a) * (|Y a| + |Y₁ a|) := by
  have hUpos := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  have hfac : 0 ≤ U b / U a * (|Y a| + |Y₁ a|) :=
    mul_nonneg (div_nonneg (hUpos b (ha.trans hab)).le (hUpos a ha).le) (by positivity)
  have hsqrt := sqrt_flux_le_quadratic hε.le hεsmall hΘ ha (hab.trans hb)
  have hroot : (11 / 2) * √(1 + (ε ^ 2 * a ^ 2) ^ 2) ≤ 6 * Θ ^ 2 := by
    nlinarith [sq_nonneg Θ]
  calc |Y b| + |Y₁ b|
      ≤ (11 / 2) * √(1 + (ε ^ 2 * a ^ 2) ^ 2) *
          (U b / U a * (|Y a| + |Y₁ a|)) := by
        rw [← mul_assoc]
        exact scalarODE_propagator_le_positive hε hεsmall ha hab
          hU hfluxU hU0 hU₁0 hY hfluxY
    _ ≤ 6 * Θ ^ 2 * (U b / U a * (|Y a| + |Y₁ a|)) :=
        mul_le_mul_of_nonneg_right hroot hfac
    _ = _ := by ring

/-- The original power-eight interface, retained as a compatibility
corollary of the stronger quadratic estimate. -/
theorem scalarODE_relative_propagator
    {ε Θ a b : ℝ} {U U₁ Y Y₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t) t) :
    |Y b| + |Y₁ b| ≤ 20 * Θ ^ 8 * (U b / U a) * (|Y a| + |Y₁ a|) := by
  have hUpos := scalarODE_global_positive hU hfluxU hU0 hU₁0.ge
  have hfac : 0 ≤ U b / U a * (|Y a| + |Y₁ a|) :=
    mul_nonneg (div_nonneg (hUpos b (ha.trans hab)).le (hUpos a ha).le) (by positivity)
  have hpow : Θ ^ 2 ≤ Θ ^ 8 := pow_le_pow_right₀ hΘ (by norm_num)
  have hcoef : 6 * Θ ^ 2 ≤ 20 * Θ ^ 8 := by nlinarith [sq_nonneg Θ]
  calc |Y b| + |Y₁ b|
      ≤ 6 * Θ ^ 2 * (U b / U a * (|Y a| + |Y₁ a|)) := by
        rw [← mul_assoc]
        exact scalarODE_relative_propagator_quadratic hε hεsmall hΘ ha hab hb
          hU hfluxU hU0 hU₁0 hY hfluxY
    _ ≤ 20 * Θ ^ 8 * (U b / U a * (|Y a| + |Y₁ a|)) :=
        mul_le_mul_of_nonneg_right hcoef hfac
    _ = _ := by ring

end Euler.PacketGrowth
