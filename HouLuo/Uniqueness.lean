/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Regularity
import CAS.ExactTactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import PDE.Analysis.Calculus.CompactParametricIntegral.Interval
import PDE.Analysis.Calculus.MeanValue.ClosedInterval
import PDE.Analysis.Calculus.Periodic
import PDE.Analysis.Evolution.Time.GronwallInterior
import PDE.Analysis.Fourier.HilbertTransform.Periodic.Multiplier

/-!
# Uniqueness for the Hou–Luo model

Two solutions of the Hou–Luo model (1.7) on `[0, T]`, in the class `HouLuo.IsSolution`, with the
same initial vorticity and the same initial temperature coincide on `[0, T]`
(`HouLuo.IsSolution.eq_of_initial_eq`). Choi, Hou, Kiselev, Luo, Šverák and Yao use this without
proof in Section 4, where "the evolution preserves the assumptions": the reflection of a
solution is a solution, so it is the solution when the data are symmetric.

## How it works

Let `(ω₁, θ₁)` and `(ω₂, θ₂)` be two solutions with velocities `u₁` and `u₂`, and let
`a = ω₁ - ω₂` and `b = θ₁ₓ - θ₂ₓ`. The energy `E (t) = ∫₀ᴸ (a² + b²) dx` is
`HouLuo.differenceEnergy`. It is continuous on `[0, T]`, and for `0 < t < T` it has the derivative
`∫₀ᴸ (2 a a_t + 2 b b_t) dx`, where `a_t` and `b_t` are the differences of the right-hand sides
`θₓ - u ωₓ` and `-(u θₓ)ₓ` of (1.7a) and of the `x`-derivative of (1.7b).
`HouLuo.integral_rate_le` bounds this integral by `K E`, with `K = 3 M + 1 + 2 M (L log 2 / π)²`
when `M` bounds `u₁ₓ`, `ω₂ₓ`, `θ₂ₓ` and `θ₂ₓₓ`: with `v = u₁ - u₂`, the velocity of `a`, the
integrand is

`u₁ₓ a² - 2 a v ω₂ₓ + 2 a b - u₁ₓ b² - 2 b vₓ θ₂ₓ - 2 b v θ₂ₓₓ - (u₁ (a² + b²))ₓ`.

The last term has integral zero over a period. By Young's inequality the other six terms are at
most `(2 M + 1) a² + (3 M + 1) b² + 2 M v² + M vₓ²`, and `∫₀ᴸ v² ≤ (L log 2 / π)² ∫₀ᴸ a²` and
`∫₀ᴸ vₓ² ≤ ∫₀ᴸ a²` by LeanPDE's `PDE.Analysis.integral_sq_logSinePotential_le` and
`PDE.Analysis.integral_sq_logSinePotential_deriv_le`. Since `E (0) = 0`, Grönwall's inequality in
the form
`PDE.Analysis.Evolution.eq_zero_on_Icc_of_deriv_le_mul` of LeanPDE gives `E = 0` on `[0, T]`
(`HouLuo.IsSolution.differenceEnergy_eq_zero`), so `ω₁ = ω₂` and `θ₁ₓ = θ₂ₓ`. Then
`(θ₁ - θ₂)_t = -u₁ θ₁ₓ + u₂ θ₂ₓ = 0` by (1.7b), and `θ₁ = θ₂` by LeanPDE's
`PDE.constantOn_Icc_of_hasDerivAt_zero`.

## Main results

* `HouLuo.integral_rate_le`: the energy estimate, for functions of `x`.
* `HouLuo.IsSolution.differenceEnergy_eq_zero`: two solutions with the same data have zero
  difference energy on `[0, T]`.
* `HouLuo.IsSolution.eq_of_initial_eq`: two solutions with the same data coincide on `[0, T]`.

## References

* K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák, and Y. Yao, "On the finite-time blowup of a
  one-dimensional model for the three-dimensional axisymmetric Euler equations", *Comm. Pure
  Appl. Math.* 70 (2017), no. 11, 2218-2243; numbering of arXiv:1407.4776v2, (1.7) and Section 4.
  <https://doi.org/10.1002/cpa.21697> <https://arxiv.org/abs/1407.4776v2>
-/

@[expose] public noncomputable section

open Set Real MeasureTheory
open PDE.Analysis (logSinePotential logSinePotential_sub periodic_logSinePotential
  continuous_logSinePotential continuous_logSinePotential_deriv hasDerivAt_logSinePotential
  integral_sq_logSinePotential_le integral_sq_logSinePotential_deriv_le
  integral_deriv_eq_zero_of_periodic eq_zero_of_integral_eq_zero_of_periodic)

namespace HouLuo

variable {L : ℝ}

/-- **The energy estimate.** Let `ω₁`, `ω₂`, `p₁`, `p₂` be `C¹` of period `L`, with velocities
`u₁ = logSinePotential L ω₁` and `u₂ = logSinePotential L ω₂`, and let `M` bound `|u₁ₓ|`,
`|ω₂ₓ|`, `|p₂|` and `|p₂ₓ|`. Then, with `F = p - u ωₓ` and `G = -(u p)ₓ`, which are the
right-hand sides of the Hou–Luo model for `ω` and `p = θₓ`,

`∫₀ᴸ (2 (ω₁ - ω₂) (F₁ - F₂) + 2 (p₁ - p₂) (G₁ - G₂)) ≤ K ∫₀ᴸ ((ω₁ - ω₂)² + (p₁ - p₂)²)`,

where `K = 3 M + 1 + 2 M (L log 2 / π)²`. -/
theorem integral_rate_le (hL : 0 < L) {ω₁ ω₂ p₁ p₂ : ℝ → ℝ} {M : ℝ}
    (hω₁ : ContDiff ℝ 1 ω₁) (hω₁per : ω₁.Periodic L) (hω₂ : ContDiff ℝ 1 ω₂)
    (hω₂per : ω₂.Periodic L) (hp₁ : ContDiff ℝ 1 p₁) (hp₁per : p₁.Periodic L)
    (hp₂ : ContDiff ℝ 1 p₂) (hp₂per : p₂.Periodic L)
    (hM : ∀ x, |logSinePotential L (deriv ω₁) x| ≤ M ∧ |deriv ω₂ x| ≤ M ∧ |p₂ x| ≤ M ∧
      |deriv p₂ x| ≤ M) :
    ∫ x in (0 : ℝ)..L,
        (2 * (ω₁ x - ω₂ x) * (p₁ x - logSinePotential L ω₁ x * deriv ω₁ x -
            (p₂ x - logSinePotential L ω₂ x * deriv ω₂ x)) +
          2 * (p₁ x - p₂ x) *
            (-(logSinePotential L (deriv ω₁) x * p₁ x + logSinePotential L ω₁ x * deriv p₁ x) -
              -(logSinePotential L (deriv ω₂) x * p₂ x + logSinePotential L ω₂ x * deriv p₂ x))) ≤
      (3 * M + 1 + 2 * M * (L * log 2 / π) ^ 2) *
        ∫ x in (0 : ℝ)..L, ((ω₁ x - ω₂ x) ^ 2 + (p₁ x - p₂ x) ^ 2) := by
  -- Young's inequality for the six terms that remain after the integration by parts
  have key : ∀ a b v w U W p q : ℝ, |U| ≤ M → |W| ≤ M → |p| ≤ M → |q| ≤ M →
      U * a ^ 2 - 2 * a * v * W + 2 * a * b - U * b ^ 2 - 2 * b * w * p - 2 * b * v * q ≤
        (2 * M + 1) * a ^ 2 + (3 * M + 1) * b ^ 2 + 2 * M * v ^ 2 + M * w ^ 2 := by
    intro a b v w U W p q hU hW hp hq
    rw [abs_le] at hU hW hp hq
    cas using [mul_nonneg (sub_nonneg.2 hU.2) (sq_nonneg a),
      mul_nonneg (sub_nonneg.2 hU.1) (sq_nonneg b), sq_nonneg (a - b),
      mul_nonneg (sub_nonneg.2 hW.2) (sq_nonneg (a - v)),
      mul_nonneg (sub_nonneg.2 hW.1) (sq_nonneg (a + v)),
      mul_nonneg (sub_nonneg.2 hp.2) (sq_nonneg (b - w)),
      mul_nonneg (sub_nonneg.2 hp.1) (sq_nonneg (b + w)),
      mul_nonneg (sub_nonneg.2 hq.2) (sq_nonneg (b - v)),
      mul_nonneg (sub_nonneg.2 hq.1) (sq_nonneg (b + v))]
  -- the velocity of `ω₁ - ω₂` and its `L²` bounds
  have ha : ContDiff ℝ 1 fun x ↦ ω₁ x - ω₂ x := hω₁.sub hω₂
  have haper : (fun x ↦ ω₁ x - ω₂ x).Periodic L := hω₁per.sub hω₂per
  have hW₁ (x : ℝ) : HasDerivAt ω₁ (deriv ω₁ x) x := (hω₁.differentiable one_ne_zero x).hasDerivAt
  have hW₂ (x : ℝ) : HasDerivAt ω₂ (deriv ω₂ x) x := (hω₂.differentiable one_ne_zero x).hasDerivAt
  have hq₁ (x : ℝ) : HasDerivAt p₁ (deriv p₁ x) x := (hp₁.differentiable one_ne_zero x).hasDerivAt
  have hq₂ (x : ℝ) : HasDerivAt p₂ (deriv p₂ x) x := (hp₂.differentiable one_ne_zero x).hasDerivAt
  have hda : deriv (fun x ↦ ω₁ x - ω₂ x) = fun x ↦ deriv ω₁ x - deriv ω₂ x :=
    funext fun x ↦ ((hW₁ x).fun_sub (hW₂ x)).deriv
  have hU := integral_sq_logSinePotential_le hL ha.continuous haper
  have hV := integral_sq_logSinePotential_deriv_le hL ha haper
  simp only [logSinePotential_sub hω₁.continuous hω₂.continuous] at hU
  simp only [hda, logSinePotential_sub hω₁.continuous_deriv_one hω₂.continuous_deriv_one] at hV
  have hu₁ := hasDerivAt_logSinePotential hL hω₁ hω₁per
  have hu₁per := periodic_logSinePotential L ω₁
  have hu₁c := continuous_logSinePotential hL hω₁.continuous hω₁per
  have hu₂c := continuous_logSinePotential hL hω₂.continuous hω₂per
  have hU₁c := continuous_logSinePotential_deriv hL hω₁ hω₁per
  have hU₂c := continuous_logSinePotential_deriv hL hω₂ hω₂per
  have hW₁c := hω₁.continuous_deriv_one
  have hW₂c := hω₂.continuous_deriv_one
  have hq₁c := hp₁.continuous_deriv_one
  have hq₂c := hp₂.continuous_deriv_one
  have hC : 0 ≤ (L * log 2 / π) ^ 2 := sq_nonneg _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  -- from here on the velocities and the derivatives are arbitrary continuous functions
  generalize logSinePotential L (deriv ω₁) = U₁ at hu₁ hU₁c hV hM ⊢
  generalize logSinePotential L (deriv ω₂) = U₂ at hU₂c hV ⊢
  generalize logSinePotential L ω₁ = u₁ at hu₁ hu₁per hu₁c hU ⊢
  generalize logSinePotential L ω₂ = u₂ at hu₂c hU ⊢
  generalize deriv ω₁ = W₁ at hW₁ hW₁c ⊢
  generalize deriv ω₂ = W₂ at hW₂ hW₂c hM ⊢
  generalize deriv p₁ = q₁ at hq₁ hq₁c ⊢
  generalize deriv p₂ = q₂ at hq₂ hq₂c hM ⊢
  generalize (L * log 2 / π) ^ 2 = C at hU hC ⊢
  -- the integral of the derivative of `u₁ ((ω₁ - ω₂)² + (p₁ - p₂)²)` over a period
  have hflux : ∫ x in (0 : ℝ)..L, (U₁ x * ((ω₁ x - ω₂ x) ^ 2 + (p₁ x - p₂ x) ^ 2) +
      u₁ x * (2 * (ω₁ x - ω₂ x) * (W₁ x - W₂ x) + 2 * (p₁ x - p₂ x) * (q₁ x - q₂ x))) = 0 := by
    refine integral_deriv_eq_zero_of_periodic
      (f := fun x ↦ u₁ x * ((ω₁ x - ω₂ x) ^ 2 + (p₁ x - p₂ x) ^ 2))
      (fun x ↦ ?_) (fun x ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    · cas using [hu₁ x, hW₁ x, hW₂ x, hq₁ x, hq₂ x]
    · simp only [hu₁per x, hω₁per x, hω₂per x, hp₁per x, hp₂per x]
  have hsplit : ∫ x in (0 : ℝ)..L, ((2 * M + 1) * (ω₁ x - ω₂ x) ^ 2 +
        (3 * M + 1) * (p₁ x - p₂ x) ^ 2 + 2 * M * (u₁ x - u₂ x) ^ 2 + M * (U₁ x - U₂ x) ^ 2 -
        (U₁ x * ((ω₁ x - ω₂ x) ^ 2 + (p₁ x - p₂ x) ^ 2) +
          u₁ x * (2 * (ω₁ x - ω₂ x) * (W₁ x - W₂ x) + 2 * (p₁ x - p₂ x) * (q₁ x - q₂ x)))) =
      (2 * M + 1) * (∫ x in (0 : ℝ)..L, (ω₁ x - ω₂ x) ^ 2) +
        (3 * M + 1) * (∫ x in (0 : ℝ)..L, (p₁ x - p₂ x) ^ 2) +
        2 * M * (∫ x in (0 : ℝ)..L, (u₁ x - u₂ x) ^ 2) +
        M * ∫ x in (0 : ℝ)..L, (U₁ x - U₂ x) ^ 2 := by
    rw [intervalIntegral.integral_sub, hflux, sub_zero, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const_mul]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hA : IntervalIntegrable (fun x ↦ (ω₁ x - ω₂ x) ^ 2) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hB : IntervalIntegrable (fun x ↦ (p₁ x - p₂ x) ^ 2) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hB0 : 0 ≤ ∫ x in (0 : ℝ)..L, (p₁ x - p₂ x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun x _ ↦ sq_nonneg _
  refine (intervalIntegral.integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ ?hpt).trans
    (hsplit.trans_le ?hfin)
  case hpt =>
    obtain ⟨h1, h2, h3, h4⟩ := hM x
    cas using key (ω₁ x - ω₂ x) (p₁ x - p₂ x) (u₁ x - u₂ x) (U₁ x - U₂ x) (U₁ x) (W₂ x) (p₂ x)
      (q₂ x) h1 h2 h3 h4
  case hfin =>
    rw [intervalIntegral.integral_add hA hB]
    cas using [mul_le_mul_of_nonneg_left hU hM0, mul_le_mul_of_nonneg_left hV hM0,
      mul_nonneg (mul_nonneg hM0 hC) hB0]

/-- The energy `∫₀ᴸ ((ω₁ - ω₂)² + (θ₁ₓ - θ₂ₓ)²) dx` at time `t` of the difference of two pairs of
fields. -/
def differenceEnergy (L : ℝ) (ω₁ θ₁ ω₂ θ₂ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ((ω₁ x t - ω₂ x t) ^ 2 + (deriv (θ₁ · t) x - deriv (θ₂ · t) x) ^ 2)

namespace IsSolution

variable {T : ℝ} {ω₁ θ₁ ω₂ θ₂ : ℝ → ℝ → ℝ}

/-- The difference energy of two solutions with the same initial vorticity and temperature is
zero on `[0, T]`. -/
theorem differenceEnergy_eq_zero (h₁ : IsSolution L T ω₁ θ₁) (h₂ : IsSolution L T ω₂ θ₂)
    (hL : 0 < L) (hT : 0 < T) (hω : ∀ x, ω₁ x 0 = ω₂ x 0) (hθ : ∀ x, θ₁ x 0 = θ₂ x 0) :
    ∀ t ∈ Icc 0 T, differenceEnergy L ω₁ θ₁ ω₂ θ₂ t = 0 := by
  obtain ⟨M₁, hM₁⟩ := h₁.exists_bound hL hT
  obtain ⟨M₂, hM₂⟩ := h₂.exists_bound hL hT
  -- the integrand `f` of the energy and its time derivative `D`, as functions of `t` and `x`
  let f : ℝ → ℝ → ℝ := fun t x ↦
    (ω₁ x t - ω₂ x t) ^ 2 + (deriv (θ₁ · t) x - deriv (θ₂ · t) x) ^ 2
  let D : ℝ → ℝ → ℝ := fun t x ↦
    2 * (ω₁ x t - ω₂ x t) * (deriv (θ₁ · t) x - logSinePotential L (ω₁ · t) x * deriv (ω₁ · t) x -
        (deriv (θ₂ · t) x - logSinePotential L (ω₂ · t) x * deriv (ω₂ · t) x)) +
      2 * (deriv (θ₁ · t) x - deriv (θ₂ · t) x) *
        (-(logSinePotential L (deriv (ω₁ · t)) x * deriv (θ₁ · t) x +
            logSinePotential L (ω₁ · t) x * deriv (fun y ↦ deriv (θ₁ · t) y) x) -
          -(logSinePotential L (deriv (ω₂ · t)) x * deriv (θ₂ · t) x +
            logSinePotential L (ω₂ · t) x * deriv (fun y ↦ deriv (θ₂ · t) y) x))
  have ca := h₁.contDiffOn_vorticity.continuousOn.fun_sub h₂.contDiffOn_vorticity.continuousOn
  have cb := (h₁.contDiffOn_deriv_temperature hT).continuousOn.fun_sub
    (h₂.contDiffOn_deriv_temperature hT).continuousOn
  have cF : ∀ {ω θ : ℝ → ℝ → ℝ}, IsSolution L T ω θ → ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (θ · p.2) p.1 - logSinePotential L (ω · p.2) p.1 * deriv (ω · p.2) p.1)
      (univ ×ˢ Icc 0 T) :=
    fun h ↦ (h.contDiffOn_deriv_temperature hT).continuousOn.fun_sub
      ((h.continuousOn_velocity hL).fun_mul (h.continuousOn_deriv_vorticity hT))
  have cG : ∀ {ω θ : ℝ → ℝ → ℝ}, IsSolution L T ω θ → ContinuousOn (fun p : ℝ × ℝ ↦
      -(logSinePotential L (deriv (ω · p.2)) p.1 * deriv (θ · p.2) p.1 +
        logSinePotential L (ω · p.2) p.1 * deriv (fun y ↦ deriv (θ · p.2) y) p.1))
      (univ ×ˢ Icc 0 T) :=
    fun h ↦ (((h.continuousOn_velocity_deriv hL hT).fun_mul
      (h.contDiffOn_deriv_temperature hT).continuousOn).fun_add
      ((h.continuousOn_velocity hL).fun_mul (h.continuousOn_deriv_deriv_temperature hT))).fun_neg
  have hswap : MapsTo Prod.swap (Icc (0 : ℝ) T ×ˢ closure (Ioc (0 : ℝ) L))
      (univ ×ˢ Icc (0 : ℝ) T) := fun p hp ↦ ⟨mem_univ _, hp.1⟩
  have hf : ContinuousOn f.uncurry (Icc 0 T ×ˢ closure (Ioc 0 L)) :=
    ((ca.fun_pow 2).fun_add (cb.fun_pow 2)).comp continuous_swap.continuousOn hswap
  have hD : ContinuousOn D.uncurry (Icc 0 T ×ˢ closure (Ioc 0 L)) :=
    (((ca.const_mul 2).fun_mul ((cF h₁).fun_sub (cF h₂))).fun_add
      ((cb.const_mul 2).fun_mul ((cG h₁).fun_sub (cG h₂)))).comp
      continuous_swap.continuousOn hswap
  have hd : ∀ x ∈ Ioc 0 L, ∀ t ∈ Ioo 0 T, HasDerivAt (fun r ↦ f r x) (D t x) t := by
    intro x _ t ht
    simp only [f, D]
    cas using [h₁.hasDerivAt_vorticity x ht, h₂.hasDerivAt_vorticity x ht,
      h₁.hasDerivAt_deriv_temperature hL x ht, h₂.hasDerivAt_deriv_temperature hL x ht]
  have hK : IsCompact (closure (Ioc (0 : ℝ) L)) := by
    rw [closure_Ioc hL.ne]
    exact isCompact_Icc
  have hE : ∀ t ∈ Ioo 0 T, HasDerivAt (differenceEnergy L ω₁ θ₁ ω₂ θ₂)
      (∫ x in (0 : ℝ)..L, D t x) t := by
    intro t ht
    have h := PDE.hasDerivAt_setIntegral_of_compact_interval (μ := volume) measurableSet_Ioc hK
      measure_Ioc_lt_top.ne hf hD hd ht
    simp only [← intervalIntegral.integral_of_le hL.le] at h
    exact h
  refine PDE.Analysis.Evolution.eq_zero_on_Icc_of_deriv_le_mul
    (E := differenceEnergy L ω₁ θ₁ ω₂ θ₂)
    (K := 3 * max M₁ M₂ + 1 + 2 * max M₁ M₂ * (L * log 2 / π) ^ 2) ?_
    (fun t _ ↦ intervalIntegral.integral_nonneg hL.le fun x _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun t ht ↦ (hE t ht).differentiableAt) (fun t ht ↦ ?_) ?_
  · have h := PDE.continuousOn_setIntegral_of_compact_interval (μ := volume) measurableSet_Ioc hK
      measure_Ioc_lt_top.ne hf
    simp only [← intervalIntegral.integral_of_le hL.le] at h
    exact h
  · have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hp₁ : ContDiff ℝ 1 (deriv (θ₁ · t)) := (h₁.contDiff_temperature ht').deriv'
    have hp₂ : ContDiff ℝ 1 (deriv (θ₂ · t)) := (h₂.contDiff_temperature ht').deriv'
    rw [(hE t ht).deriv]
    exact integral_rate_le hL (h₁.contDiff_vorticity ht') (h₁.periodic_vorticity t ht')
      (h₂.contDiff_vorticity ht') (h₂.periodic_vorticity t ht') hp₁
      (h₁.periodic_deriv_temperature ht') hp₂ (h₂.periodic_deriv_temperature ht') fun x ↦
      ⟨(hM₁ x t ht').2.2.2.2.2.trans (le_max_left _ _),
        (hM₂ x t ht').2.1.trans (le_max_right _ _),
        (hM₂ x t ht').2.2.1.trans (le_max_right _ _),
        (hM₂ x t ht').2.2.2.1.trans (le_max_right _ _)⟩
  · have hθ' : (θ₁ · 0) = (θ₂ · 0) := funext hθ
    rw [differenceEnergy, hθ']
    simp [hω]

/-- **Uniqueness for the Hou–Luo model.** Two solutions on `[0, T]` with the same initial
vorticity and the same initial temperature coincide on `[0, T]`. -/
theorem eq_of_initial_eq (hL : 0 < L) (h₁ : IsSolution L T ω₁ θ₁) (h₂ : IsSolution L T ω₂ θ₂)
    (hω : ∀ x, ω₁ x 0 = ω₂ x 0) (hθ : ∀ x, θ₁ x 0 = θ₂ x 0) :
    ∀ x, ∀ t ∈ Icc 0 T, ω₁ x t = ω₂ x t ∧ θ₁ x t = θ₂ x t := by
  rcases le_or_gt T 0 with hT | hT
  · intro x t ht
    obtain rfl : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    exact ⟨hω x, hθ x⟩
  have hE := h₁.differenceEnergy_eq_zero h₂ hL hT hω hθ
  -- the vorticities and the derivatives `θ₁ₓ`, `θ₂ₓ` coincide
  have hab : ∀ t ∈ Icc 0 T, ∀ x, ω₁ x t = ω₂ x t ∧ deriv (θ₁ · t) x = deriv (θ₂ · t) x := by
    intro t ht x
    have hc : Continuous fun x ↦
        (ω₁ x t - ω₂ x t) ^ 2 + (deriv (θ₁ · t) x - deriv (θ₂ · t) x) ^ 2 :=
      (((h₁.contDiff_vorticity ht).continuous.sub (h₂.contDiff_vorticity ht).continuous).pow
        2).add ((((h₁.contDiff_temperature ht).continuous_deriv one_le_two).sub
        ((h₂.contDiff_temperature ht).continuous_deriv one_le_two)).pow 2)
    have hper : (fun x ↦
        (ω₁ x t - ω₂ x t) ^ 2 + (deriv (θ₁ · t) x - deriv (θ₂ · t) x) ^ 2).Periodic L :=
      (((h₁.periodic_vorticity t ht).sub (h₂.periodic_vorticity t ht)).comp (· ^ 2)).add
        (((h₁.periodic_deriv_temperature ht).sub (h₂.periodic_deriv_temperature ht)).comp
          (· ^ 2))
    have h0 := eq_zero_of_integral_eq_zero_of_periodic hL hc
      (fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hper (hE t ht) x
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha), sub_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩
  intro x t ht
  refine ⟨(hab t ht x).1, ?_⟩
  -- `s ↦ θ₁ x s - θ₂ x s` is continuous on `[0, T]`, has zero derivative inside and starts at `0`
  have hc : ContinuousOn (fun s ↦ θ₁ x s - θ₂ x s) (Icc 0 T) :=
    (h₁.contDiffOn_temperature.continuousOn.uncurry_left x (mem_univ x)).sub
      (h₂.contDiffOn_temperature.continuousOn.uncurry_left x (mem_univ x))
  have hd : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s ↦ θ₁ x s - θ₂ x s) 0 s := by
    intro s hs
    have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have h := (h₁.hasDerivAt_temperature x hs).fun_sub (h₂.hasDerivAt_temperature x hs)
    rwa [funext fun y ↦ (hab s hs' y).1, (hab s hs' x).2, sub_self] at h
  have key : θ₁ x t - θ₂ x t = θ₁ x 0 - θ₂ x 0 :=
    PDE.constantOn_Icc_of_hasDerivAt_zero hT hc hd t ht
  exact sub_eq_zero.mp (key.trans (sub_eq_zero.mpr (hθ x)))

end IsSolution

end HouLuo
