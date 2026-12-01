/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Propagate
public import Wave.Blowup
import PDE.Analysis.SpecialFunctions.Exponential.FlatDerivative

/-!
# The numbers of level 2.5 in the web of constants

## Motivation

Which numbers do the wave theorems of level 2.5 carry, and what moves when one of them gets
better? John's theorem covers the powers below an exponent. Levine's lifespan bound turns the
energy and two integrals of the data into a time. The explicit data of `Wave.Blowup` come with a
lifespan and, for the smooth bump, with an amplitude and an energy that are bounded through three
values of its profile. This module registers these numbers in the web of constants of
`Constants.Web`, with the theorems that link them, so that `propagate_constants` proves the best
values in Lean and the site shows what depends on what.

## The idea

The constants, with `ψ = expNegInvGlue`, the profile of the smooth bump:

* `wave.strauss` (lower): the exponent below which John's theorem holds; `Wave.john` gives
  `1 + √2`. The condition `wave.quadratic` asks for `2` below it, as the theorems on the power
  `u²` need.
* `wave.glue.top` (upper) `ψ(1) = e⁻¹`, `wave.glue.slope` (upper) the largest slope `4 e⁻²` of
  `ψ`, and `wave.glue.low` (lower) `ψ(3/4) = e^(-4/3)`.
* `wave.smooth.energy`, `wave.smooth.mass` (upper): the energy of the data
  `u = u_t = 100 smoothBump 1` for `u_tt - Δu = u³` and the integral of `smoothBump 1 ^ 2`.
* `wave.smooth.amplitude` (upper): an amplitude above which `A smoothBump 1`, `A smoothBump 1`
  have negative energy.
* `wave.smooth.lifespan`, `wave.bump.lifespan` (upper): the time of the unbounded solution of
  `u_tt - Δu = u³` from `u = u_t = 100 smoothBump 1`, and the durations of the classical
  solutions from `u = u_t = 10 bump 1`.

Each link is a theorem for every value of its inputs: the three values of `ψ` bound the energy
and the amplitude (`Wave.energy_smoothBump_le`) and the mass (`integral_smoothBump_sq_le`), and
the energy and the mass bound the lifespan by Levine's bound with the energy
(`Wave.lifespan_le_sqrt`, through `lifespan_le_of_mul_sqrt`). For the bump the energy and the
mass are exact (`Wave.energy_bump`, `Wave.integral_bump_sq`), so its lifespan is a closed value.

## Main results

The lemmas hold for **all** values that satisfy their hypotheses:

* `lifespan_le_of_mul_sqrt`: data `A φ`, `B φ` with `A > 0`, `0 < ∫ φ² ≤ k` and energy at most
  `e < 0` have no classical solution beyond `4 A / ((p - 1) (√(B² - 2 e / k) + B))`.
* `bump_lifespan_le_sqrt`: the data `A bump R`, `B bump R` of negative energy, `A > 0`, have no
  classical solution of `u_tt - Δu = u³` beyond `2 A / (√(κ A⁴ - 114 A² / (7 R²)) + B)`, with
  `κ = 425984/2171085`, for every sign of `B`.
* `integral_smoothBump_sq_le`: `∫ smoothBump R ² ≤ 4 π R³ t² / 3` when `ψ(1) ≤ t`.

The web, on one **example** each: `strauss_ge`, `quadratic`; `glue_top_le`, `glue_slope_le`,
`glue_low_ge`; the derivations `smooth_energy_le`, `smooth_mass_le`, `smooth_amplitude_lt` and
`smooth_lifespan_le`; the values of the theorems of `Wave.Blowup`, `smooth_amplitude_of_neg`
(`√3750`), `smooth_lifespan_le_one` and `bump_lifespan_le_one` (`1`); and
`bump_lifespan_le_levine` (`≈ 0.70766`). `propagate_constants` at the end proves, in the
namespace `Wave.Constants.certified`, the energy at most `-45632.9512`, the mass at most
`0.566891109`, the amplitude `52.7194040`, the lifespan of the smooth data at most `0.389473425`
and the condition `wave.quadratic` with margin `√2 - 1`.

## Relations

The constants are those of `Wave.john`, `Wave.lifespan_le_sqrt`, `Wave.energy_bump`,
`Wave.energy_smoothBump_le`, `Wave.energy_smoothBump_neg`, `Wave.bump_lifespan_le` and
`Wave.smoothBump_lifespan_le` (`Wave/Blowup.lean`), and of LeanPDE's `expNegInvGlue.deriv_le`. The
general lemmas that the derivations use, `Wave.lifespan_le_of_mul_sqrt`,
`Wave.bump_lifespan_le_sqrt`, `Wave.integral_smoothBump_sq_le` and the bounds of the profile
`Wave.glue_sq_le`, `Wave.glue_deriv_sq_le` and `Wave.le_glue_pow_four`, are in `Wave/Blowup.lean`.
`Wave.energy_smoothBump_neg` uses the weaker values `ψ(1)² ≤ 3/20`, `ψ'² ≤ 5/16` and
`ψ(3/4)⁴ ≥ 12/3125`; with the values of the web its amplitude `√3750 ≈ 61.24` becomes `52.72`.
The level's lifespans `T ≤ 1` of `Wave.bump_levine_maximal_le_one` and
`Wave.smoothBump_levine_unbounded_le_one` use `Wave.lifespan_le`, which does not see the energy;
`Wave.lifespan_le_sqrt` gives `0.70766` and `0.389473425`. No module of the library imports this
one; the script that writes the record of the web, `scripts/ConstantsWeb.lean`, imports it.

## What stays open

The energy and the mass of the smooth bump are bounded through the largest and smallest values of
its profile, which is crude: numerical quadrature at 30 digits, outside Lean, gives the energy
`-162551.41`, the mass `0.0961027` and the amplitude `19.4508`, and with these two values the
lifespan bound would be `≈ 0.103`. A proof of such values needs a certified quadrature of the
three radial integrals. The exponent `1 + √2` cannot be raised: John's paper also has global
solutions from small data above it, which Lean does not prove. No lower bound of a lifespan is
proved, so every lifespan here is an upper bound.
-/

@[expose] public noncomputable section

namespace Wave.Constants

open MeasureTheory Set Real
open WaveEquation.SmallData.Classical (IsSolutionBefore existenceTimes)
open PDE.Hyperbolic.NonlinearWave.Cauchy (IsUnboundedWave)

/-! ## John's exponent -/

/-- John's conclusion at the exponent `p`, in `ℝ³`: compactly supported data `g ∈ C³`, `h ∈ C²`
with `∫ g ≥ 0` and `∫ h > 0` bound the durations of the classical solutions of
`u_tt - Δu = |u|^p`. -/
def JohnBlowup (p : ℝ) : Prop :=
  ∀ g h : ℝ^3 → ℝ, ContDiff ℝ 3 g → ContDiff ℝ 2 h → HasCompactSupport g → HasCompactSupport h →
    0 ≤ ∫ x, g x → 0 < ∫ x, h x → BddAbove (existenceTimes (fun z ↦ -|z| ^ p) g h)

register_constant wave.strauss "the exponent below which John's theorem holds in ℝ³: for every \
  power 1 < p below it, compactly supported data with ∫ g ≥ 0 and ∫ h > 0 have no arbitrarily \
  long classical solution of u_tt - Δu = |u|^p" lower
  mono (fun _ _ hv hwv p hp hpw ↦ hv p hp (hpw.trans_le hwv))
  := fun v ↦ ∀ p : ℝ, 1 < p → p < v → JohnBlowup p
register_condition wave.quadratic "the power p = 2 lies below the exponent of John's theorem, as \
  the theorems on u_tt - Δu = u² need (john_unbounded, bump_john_maximal_sq, \
  smoothBump_john_unbounded)"
  := JohnBlowup 2

constant_source wave.strauss "F. John, Manuscripta Math. 28 (1979), Theorem I: no global solution \
  for 1 < p < 1 + √2 in ℝ³" printed := 1 + √2
constant_source wave.strauss "W. A. Strauss, J. Funct. Anal. 41 (1981): the critical exponent in \
  ℝⁿ is the positive root of (n - 1) p² - (n + 1) p - 2 = 0, which is 1 + √2 for n = 3"

/-- **John's exponent.** John's theorem holds for every `1 < p < 1 + √2` (`Wave.john`). -/
@[bounds wave.strauss] theorem strauss_ge : ∀ p : ℝ, 1 < p → p < 1 + √2 → JohnBlowup p :=
  fun _ hp hp' _ _ hg hh hgc hhc hG hH ↦ john hp hp' hg hh hgc hhc hG hH

/-- **The quadratic power.** If John's theorem holds for every power `1 < p < v` and `2 < v`, it
holds at `p = 2`, the power `u²` of `Wave.john_unbounded`, `Wave.bump_john_maximal_sq` and
`Wave.smoothBump_john_unbounded`. The margin is `v - 2`. -/
@[closes wave.quadratic] theorem quadratic (v : ℝ) (hv : ∀ p : ℝ, 1 < p → p < v → JohnBlowup p)
    (h : 2 < v) : JohnBlowup 2 :=
  hv 2 one_lt_two h

/-! ## The profile of the smooth bump -/

register_constant wave.glue.top "the value ψ(1) of the profile ψ = expNegInvGlue of the smooth \
  bump, its largest value on (-∞, 1]" upper := expNegInvGlue 1
register_constant wave.glue.slope "the largest slope ψ' of the profile ψ = expNegInvGlue of the \
  smooth bump" upper
  mono (fun _ _ hv hvw P ↦ (hv P).trans hvw)
  := fun v ↦ ∀ P : ℝ, deriv expNegInvGlue P ≤ v
register_constant wave.glue.low "the value ψ(3/4) of the profile ψ = expNegInvGlue of the smooth \
  bump, its smallest value on [3/4, 1]" lower := expNegInvGlue (3 / 4)

constant_source wave.glue.top "Mathlib, expNegInvGlue: exp (-1 / P) for P > 0"
constant_source wave.glue.slope "LeanPDE, expNegInvGlue.deriv_le: the maximum of \
  exp (-1 / P) / P², at P = 1/2"
constant_source wave.glue.low "Mathlib, expNegInvGlue: exp (-1 / P) for P > 0"

/-- `ψ(1) = e⁻¹` for `ψ = expNegInvGlue`. -/
@[bounds wave.glue.top] theorem glue_top_le : expNegInvGlue 1 ≤ exp (-1) := by
  norm_num [expNegInvGlue]

/-- `ψ' ≤ 4 e⁻²` for `ψ = expNegInvGlue`, LeanPDE's `expNegInvGlue.deriv_le`; it is the value at
`P = 1/2`. -/
@[bounds wave.glue.slope] theorem glue_slope_le : ∀ P : ℝ, deriv expNegInvGlue P ≤ 4 * exp (-2) :=
  expNegInvGlue.deriv_le

/-- `ψ(3/4) = e^(-4/3)` for `ψ = expNegInvGlue`. -/
@[bounds wave.glue.low] theorem glue_low_ge : exp (-(4 / 3)) ≤ expNegInvGlue (3 / 4) := by
  norm_num [expNegInvGlue]

/-! ## The data `100 smoothBump 1` -/

register_constant wave.smooth.energy "the energy of the data u = u_t = 100 smoothBump 1 for \
  u_tt - Δu = u³" upper
  := energy 3 (fun x ↦ 100 * smoothBump 1 x) (fun x ↦ 100 * smoothBump 1 x)
register_constant wave.smooth.mass "the integral of smoothBump 1 ^ 2 over ℝ³" upper
  := ∫ x, smoothBump 1 x ^ 2
register_constant wave.smooth.amplitude "an amplitude A above which the data u = u_t = \
  A smoothBump 1 have negative energy for u_tt - Δu = u³" upper
  mono (fun _ _ hv hvw A hA ↦ hv A (hvw.trans_lt hA))
  := fun v ↦ ∀ A : ℝ, v < A →
    energy 3 (fun x ↦ A * smoothBump 1 x) (fun x ↦ A * smoothBump 1 x) < 0
register_constant wave.smooth.lifespan "the time T of the unbounded solution of u_tt - Δu = u³ \
  in ℝ³ from u = u_t = 100 smoothBump 1" upper
  mono (fun _ _ hv hvw T u hu ↦ (hv T u hu).trans hvw)
  := fun v ↦ ∀ T u, IsUnboundedWave (fun z ↦ -z ^ 3) (fun x ↦ 100 * smoothBump 1 x)
    (fun x ↦ 100 * smoothBump 1 x) T u → T ≤ v

/-- **The energy from the profile.** If `ψ(1) ≤ t`, `ψ' ≤ d` and `0 ≤ q ≤ ψ(3/4)` for
`ψ = expNegInvGlue`, the data `u = u_t = 100 smoothBump 1` have energy at most
`4 π (10⁴ t² / 6 + 2 · 10⁴ d² / 5 - 10⁸ q⁴ / 96)` for `u_tt - Δu = u³`. This is
`Wave.energy_smoothBump_le` with `t²`, `d²` and `q⁴`. -/
@[derives wave.smooth.energy] theorem smooth_energy_le (t d q : ℝ) (ht : expNegInvGlue 1 ≤ t)
    (hd : ∀ P, deriv expNegInvGlue P ≤ d) (hq : q ≤ expNegInvGlue (3 / 4)) (hq0 : 0 ≤ q) :
    energy 3 (fun x ↦ 100 * smoothBump 1 x) (fun x ↦ 100 * smoothBump 1 x) ≤
      4 * π * (t ^ 2 * 10000 / 6 + 2 * d ^ 2 * 10000 / 5 - q ^ 4 * 100000000 / 96) :=
  (energy_smoothBump_le one_pos (glue_sq_le ht) (glue_deriv_sq_le hd)
    (le_glue_pow_four hq hq0)).trans_eq (by ring)

/-- **The mass from the profile.** If `ψ(1) ≤ t` for `ψ = expNegInvGlue`, then
`∫ smoothBump 1 ^ 2 ≤ 4 π t² / 3` (`integral_smoothBump_sq_le`). -/
@[derives wave.smooth.mass] theorem smooth_mass_le (t : ℝ) (ht : expNegInvGlue 1 ≤ t) :
    ∫ x, smoothBump 1 x ^ 2 ≤ 4 * π * t ^ 2 / 3 :=
  (integral_smoothBump_sq_le one_pos ht).trans_eq (by ring)

/-- **The amplitude from the profile.** If `ψ(1) ≤ t`, `ψ' ≤ d` and `0 < q ≤ ψ(3/4)` for
`ψ = expNegInvGlue`, the data `u = u_t = A smoothBump 1` have negative energy for
`u_tt - Δu = u³` for every `A > √(16 t² + 192 d² / 5) / q²`. Proof: the bound of
`Wave.energy_smoothBump_le` is `4 π A² (16 t² + 192 d² / 5 - q⁴ A²) / 96`. -/
@[derives wave.smooth.amplitude] theorem smooth_amplitude_lt (t d q : ℝ)
    (ht : expNegInvGlue 1 ≤ t) (hd : ∀ P, deriv expNegInvGlue P ≤ d)
    (hq : q ≤ expNegInvGlue (3 / 4)) (hq0 : 0 < q) :
    ∀ A : ℝ, √(16 * t ^ 2 + 192 * d ^ 2 / 5) / q ^ 2 < A →
      energy 3 (fun x ↦ A * smoothBump 1 x) (fun x ↦ A * smoothBump 1 x) < 0 := by
  intro A hA
  set K := 16 * t ^ 2 + 192 * d ^ 2 / 5 with hK
  have hK0 : 0 ≤ K := by positivity
  have hq2 : 0 < q ^ 2 := by positivity
  have h1 : √K < A * q ^ 2 := by rwa [div_lt_iff₀ hq2] at hA
  have hAq : 0 < A * q ^ 2 := (Real.sqrt_nonneg _).trans_lt h1
  have hA0 : 0 < A := (pos_iff_pos_of_mul_pos hAq).mpr hq2
  have h2 : K < (A * q ^ 2) ^ 2 := by
    have := Real.sq_sqrt hK0
    nlinarith [mul_pos (sub_pos.mpr h1) (add_pos_of_pos_of_nonneg hAq (Real.sqrt_nonneg K))]
  refine (energy_smoothBump_le one_pos (glue_sq_le ht) (glue_deriv_sq_le hd)
    (le_glue_pow_four hq hq0.le)).trans_lt ?_
  rw [show t ^ 2 * A ^ 2 / 6 + 2 * d ^ 2 * A ^ 2 / (5 * 1 ^ 2) - q ^ 4 * A ^ 4 / 96 =
    A ^ 2 * (K - (A * q ^ 2) ^ 2) / 96 by rw [hK]; ring]
  exact mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by norm_num))

/-- The amplitude `√3750` of `Wave.energy_smoothBump_neg` for `B = A` and `R = 1`, where its
condition `625 B² R² + 3125 A² < A⁴ R²` is `3750 < A²`. -/
@[bounds wave.smooth.amplitude] theorem smooth_amplitude_of_neg :
    ∀ A : ℝ, √3750 < A →
      energy 3 (fun x ↦ A * smoothBump 1 x) (fun x ↦ A * smoothBump 1 x) < 0 := by
  intro A hA
  have h0 : 0 < A := (Real.sqrt_nonneg _).trans_lt hA
  have h1 : 3750 < A ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3750 by norm_num)
    nlinarith [Real.sqrt_nonneg 3750]
  have h2 : 0 < A ^ 2 * (A ^ 2 - 3750) := mul_pos (by positivity) (sub_pos.mpr h1)
  exact energy_smoothBump_neg one_pos (by nlinarith)

/-- **The lifespan from the energy and the mass.** If the data `u = u_t = 100 smoothBump 1` have
energy at most `e < 0` for `u_tt - Δu = u³` and `∫ smoothBump 1 ^ 2 ≤ k`, the unbounded solution
from them has `T ≤ 200 / (√(10⁴ - 2 e / k) + 100)`. This is `lifespan_le_of_mul_sqrt`, for the
classical solutions, and `IsUnboundedWave.time_le`. -/
@[derives wave.smooth.lifespan] theorem smooth_lifespan_le (e k : ℝ)
    (he : energy 3 (fun x ↦ 100 * smoothBump 1 x) (fun x ↦ 100 * smoothBump 1 x) ≤ e)
    (hk : ∫ x, smoothBump 1 x ^ 2 ≤ k) (he0 : e < 0) :
    ∀ T u, IsUnboundedWave (fun z ↦ -z ^ 3) (fun x ↦ 100 * smoothBump 1 x)
      (fun x ↦ 100 * smoothBump 1 x) T u → T ≤ 200 / (√(10000 - 2 * e / k) + 100) := by
  intro T u hu
  refine hu.time_le (by fun_prop) fun S hS ↦ ?_
  rw [← focusing_three] at hS
  obtain ⟨U, hU⟩ := hS
  exact (lifespan_le_of_mul_sqrt (p := 3) (by norm_num) (hasCompactSupport_smoothBump one_pos 100)
    (hasCompactSupport_smoothBump one_pos 100) (by norm_num)
    (integral_smoothBump_pow_pos one_pos two_ne_zero) hk he he0 hU).trans_eq (by
      rw [show (100 : ℝ) ^ 2 = 10000 by norm_num, show (4 : ℝ) * 100 = 2 * 200 by norm_num,
        show (3 : ℝ) - 1 = 2 by norm_num, mul_div_mul_left _ _ two_ne_zero])

/-- The bound `T ≤ A / B = 1` of `Wave.smoothBump_lifespan_le` for `u = u_t = 100 smoothBump 1`,
which does not see the energy. -/
@[bounds wave.smooth.lifespan] theorem smooth_lifespan_le_one :
    ∀ T u, IsUnboundedWave (fun z ↦ -z ^ 3) (fun x ↦ 100 * smoothBump 1 x)
      (fun x ↦ 100 * smoothBump 1 x) T u → T ≤ 1 := fun _ _ hu ↦
  (smoothBump_lifespan_le one_pos (by norm_num) (by norm_num) hu).trans_eq (by norm_num)

/-! ## The data `10 bump 1` -/

register_constant wave.bump.lifespan "the lifespan of the classical solutions of u_tt - Δu = u³ \
  in ℝ³ from u = u_t = 10 bump 1" upper
  mono (fun _ _ hv hvw T u hu ↦ (hv T u hu).trans hvw)
  := fun v ↦ ∀ T u, IsSolutionBefore (fun z ↦ -z ^ 3) (fun x ↦ 10 * bump 1 x)
    (fun x ↦ 10 * bump 1 x) T u → T ≤ v

constant_source wave.bump.lifespan "H. A. Levine, Trans. Amer. Math. Soc. 192 (1974), \
  Theorem I(A), p. 5: T < α⁻¹ (u₀, P u₀) / ([β₀ (u₀, P u₀) + (u₀, P v₀)²]^(1/2) + (u₀, P v₀)), \
  which for P the identity, β₀ = -2E and α = (p - 1)/4 is \
  α⁻¹ ∫ g² / (√(-2 E ∫ g² + (∫ g h)²) + ∫ g h)"

/-- The bound `T ≤ A / B = 1` of `Wave.bump_lifespan_le` for `u = u_t = 10 bump 1`, which does
not see the energy. -/
@[bounds wave.bump.lifespan] theorem bump_lifespan_le_one :
    ∀ T u, IsSolutionBefore (fun z ↦ -z ^ 3) (fun x ↦ 10 * bump 1 x)
      (fun x ↦ 10 * bump 1 x) T u → T ≤ 1 := fun _ _ hu ↦
  (bump_lifespan_le one_pos (by norm_num) (by norm_num) hu).trans_eq (by norm_num)

/-- **Levine's bound with the energy for `u = u_t = 10 bump 1`:**
`T ≤ 20 / (√(425984/2171085 · 10⁴ - 11400/7) + 10) ≈ 0.70766` (`bump_lifespan_le_sqrt`). -/
@[bounds wave.bump.lifespan] theorem bump_lifespan_le_levine :
    ∀ T u, IsSolutionBefore (fun z ↦ -z ^ 3) (fun x ↦ 10 * bump 1 x)
      (fun x ↦ 10 * bump 1 x) T u →
        T ≤ 20 / (√(425984 / 2171085 * 10 ^ 4 - 11400 / 7) + 10) := fun _ _ hu ↦
  (bump_lifespan_le_sqrt one_pos (by norm_num) (by norm_num) hu).trans_eq (by norm_num)

propagate_constants

end Wave.Constants
