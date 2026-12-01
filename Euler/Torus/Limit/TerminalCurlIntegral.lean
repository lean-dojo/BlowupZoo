/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalCurlIntegral.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.Maximality
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The vorticity integral diverges: the count over the activation intervals

On an interval `[t_j, t_{j+1})` where `‖curl (u s) 0‖ ≥ c μ_j^(1/8)`, the time integral of the sup
norm of the vorticity gains at least `c μ_j^(1/8) (t_{j+1} - t_j)`. If also
`2 L_j² ≤ r_j (t_{j+1} - t_j)` and `r_j ≤ C μ_j^(1/8) L_j` for all large `j`, with `L_j → ∞`, the
integral over `[0, T)` is infinite, by `TorusEuler.curlIntegral_eq_top_of_activation_bounds`. The
times `t_j`, frequencies `μ_j`, gains `L_j` and rates `r_j` are abstract sequences.
`Euler.Torus.Limit.InductiveActivationClock` applies the version with error terms,
`TorusEuler.curlIntegral_eq_top_of_activation_bounds_with_errors`, to the crossings of the waves.

## Motivation

Theorem 1.1 of the paper says that the integral over `[0, T)` of the sup norm of the vorticity
is infinite. In Corollary 8.3 (Section 8.2) the paper obtains this from the Beale, Kato and Majda
criterion. The library proves it from the construction: the vorticity at the origin is large on
each interval between two activation times, and these intervals are not too short. This module
is the count itself, for abstract sequences of times, frequencies, gains and rates.
Question `euler-singular-time` of the site.

## The idea

Let `t_j` be the activation times, and suppose that on `[t_j, t_{j+1})` the vorticity at the
origin is at least `c μ_j^(1/8)`. For a continuous field the essential supremum over the cell is
at least the value at the origin, so the interval contributes at least
`c μ_j^(1/8) (t_{j+1} - t_j)` to the integral. The clock of the wave gives
`2 L_j² ≤ r_j (t_{j+1} - t_j)`, and the rate satisfies `r_j ≤ C μ_j^(1/8) L_j`. Hence
`t_{j+1} - t_j ≥ 2 L_j / (C μ_j^(1/8))`, the factor `μ_j^(1/8)` cancels, and the contribution is at
least `(2c/C) L_j`. Since `L_j → ∞`, a single interval exceeds any finite value of the integral.
If the lower bound for the vorticity has the form `c μ^(1/8) - B μ^(1/32) - B`, the two error
terms take at most half of the leading term once `μ` is large.

## Main results

* **lemma** `TorusEuler.ofReal_norm_zero_le_torusLInf`: for every continuous `f` on `ℝ³`,
  `‖f 0‖ ≤ torusLInf f`.
* **family** `TorusEuler.curlIntegral_lower_bound_on_interval`: if `u t` is `C¹` for
  `t ∈ [0, T)`, `0 ≤ a`, `b ≤ T`, `m ≥ 0` and `‖curl (u t) 0‖ ≥ m` on `[a, b)`, then the integral
  over `[0, T)` of `torusLInf (curl (u t))` is at least `m (b - a)`.
* **family** `TorusEuler.curlIntegral_eq_top_of_activation_bounds`: let `u t` be `C¹` for
  `t ∈ [0, T)`, let the times `t j` be nondecreasing, `c, C > 0` and `L j → ∞`. If for all large
  `j`: `0 ≤ t j`, `t (j+1) ≤ T`, `μ j > 0`, `2 (L j)² ≤ r j (t (j+1) - t j)`,
  `r j ≤ C (μ j)^(1/8) L j`, and `‖curl (u s) 0‖ ≥ c (μ j)^(1/8)` on `[t j, t (j+1))`, then the
  integral over `[0, T)` of `torusLInf (curl (u s))` is infinite.
* **family** `TorusEuler.curlIntegral_eq_top_of_activation_bounds_with_errors`: the same with
  `μ j → ∞` and the lower bound `c (μ j)^(1/8) - B (μ j)^(1/32) - B` for the vorticity.
* **lemma** `TorusEuler.eventually_half_curl_power_lower_bound`: if `c > 0` and `μ j → ∞`, then
  for all large `j`: `(c/2) (μ j)^(1/8) ≤ c (μ j)^(1/8) - B (μ j)^(1/32) - B`.

## Relations

The module uses the statement file and the continuity of the curl from
`Euler.Torus.Limit.Maximality`. `TorusEuler.curlIntegral_eq_top_of_inductive_physical_crossings`
(`Euler.Torus.Limit.InductiveActivationClock`) applies the version with errors to the crossings
of the induction, and so does `TorusEuler.finiteTimeSingularity_of_quantitative_activation_bounds`
(`Euler.Torus.Limit.TerminalVorticityTransfer`). The absorption of the errors is used again for
the blowup of the vorticity at the origin in `Euler.Torus.Limit.InductiveStages`.

## What stays open

The clock bound, the rate bound and the lower bound for the vorticity are hypotheses. They are
proved in `Euler.Torus.Limit.InductiveActivationClock` and
`Euler.Torus.Limit.InductiveVorticityBounds`. The argument is specific to a velocity with such
bounds. The Beale, Kato and Majda criterion is neither used nor proved in the library. No rate
of divergence is stated.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TorusEuler

private theorem ball_origin_subset_centeredCell :
    Metric.ball (0 : Vec3) (1 / 2) ⊆ centeredCell := by
  intro x hx i
  have hnorm : ‖x‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hi : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact abs_le.mp (hi.trans hnorm.le)

/-- The essential spatial supremum controls the value of a continuous field at the origin: for
every continuous `f` on `ℝ³` with values in a normed group, `‖f 0‖ ≤ torusLInf f`, where
`torusLInf` is the essential supremum of `‖f‖` over the centered cell. It links the vorticity at
the origin with the sup norm in the integrals of Theorem 1.1. The proof: if the value at the
origin were larger, `‖f‖` would exceed the essential supremum on an open set of positive
measure inside the cell. -/
theorem ofReal_norm_zero_le_torusLInf {E : Type*} [NormedAddCommGroup E]
    {f : Vec3 → E} (hf : Continuous f) : ENNReal.ofReal ‖f 0‖ ≤ torusLInf f := by
  by_contra! h
  let U := Metric.ball (0 : Vec3) (1 / 2) ∩ {x | torusLInf f < ENNReal.ofReal ‖f x‖}
  have hU : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hf.norm))
  have hzero : (0 : Vec3) ∈ U := ⟨Metric.mem_ball_self (by norm_num), h⟩
  have hsub : U ⊆ centeredCell := fun _ hx => ball_origin_subset_centeredCell hx.1
  have hpos : 0 < (volume : Measure Vec3) U := hU.measure_pos _ ⟨0, hzero⟩
  have hae : ∀ᵐ x ∂(volume : Measure Vec3).restrict centeredCell,
      ENNReal.ofReal ‖f x‖ ≤ torusLInf f := by
    simpa only [ofReal_norm, torusLInf] using
      (ae_le_eLpNormEssSup (f := f) (μ := (volume : Measure Vec3).restrict centeredCell))
  have hnull : (volume : Measure Vec3).restrict centeredCell U = 0 := by
    have hn : ∀ᵐ x ∂(volume : Measure Vec3).restrict centeredCell, x ∉ U :=
      hae.mono fun _ hx hxU => (not_lt_of_ge hx) hxU.2
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hn
  rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr hsub] at hnull
  exact hpos.ne' hnull

/-- For a `C¹` velocity `v` the norm of the vorticity at the origin is at most the essential
supremum of the vorticity over the centered cell. -/
theorem ofReal_norm_curl_zero_le_torusLInf {v : Vec3 → Vec3} (hv : ContDiff ℝ 1 v) :
    ENNReal.ofReal ‖curl v 0‖ ≤ torusLInf (curl v) :=
  ofReal_norm_zero_le_torusLInf (continuous_curlOfDerivative.comp (hv.continuous_fderiv one_ne_zero))

/-- A whole interval with a lower bound on central curl gives a lower bound
for the time integral of the essential supremum: if `u t` is of class `C¹` for `t ∈ [0, T)`, and
`0 ≤ a`, `b ≤ T`, `m ≥ 0` and `m ≤ ‖curl (u t) 0‖` for `t ∈ [a, b)`, then
`m * (b - a) ≤ ∫⁻ t in [0, T), torusLInf (curl (u t))`. It is the contribution of one interval
between two activation times. The proof bounds the integrand below by `m` on `[a, b)`. -/
theorem curlIntegral_lower_bound_on_interval {T a b m : ℝ} {u : Velocity}
    (ha : 0 ≤ a) (hb : b ≤ T) (hm : 0 ≤ m)
    (hsmooth : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (u t))
    (hcurl : ∀ t ∈ Ico a b, m ≤ ‖curl (u t) 0‖) :
    ENNReal.ofReal (m * (b - a)) ≤ ∫⁻ t in Ico 0 T, torusLInf (curl (u t)) := by
  have hsub : Ico a b ⊆ Ico 0 T := Ico_subset_Ico ha hb
  calc
    ENNReal.ofReal (m * (b - a)) = ∫⁻ _ in Ico a b, ENNReal.ofReal m := by
      rw [setLIntegral_const, Real.volume_Ico, ENNReal.ofReal_mul hm]
    _ ≤ ∫⁻ t in Ico a b, torusLInf (curl (u t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      exact (ENNReal.ofReal_le_ofReal (hcurl t ht)).trans
        (ofReal_norm_curl_zero_le_torusLInf (hsmooth t (hsub ht)))
    _ ≤ ∫⁻ t in Ico 0 T, torusLInf (curl (u t)) := lintegral_mono_set hsub

private theorem activationInterval_curl_mass {c C l s r δ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hl : 0 < l) (hδ : 0 ≤ δ)
    (hcross : 2 * l ^ 2 ≤ r * δ) (hspeed : r ≤ C * s * l) :
    (2 * c / C) * l ≤ (c * s) * δ := by
  have h : 2 * l ≤ C * (s * δ) := by
    apply (mul_le_mul_iff_left₀ hl).mp
    calc
      (2 * l) * l = 2 * l ^ 2 := by ring
      _ ≤ r * δ := hcross
      _ ≤ (C * s * l) * δ := mul_le_mul_of_nonneg_right hspeed hδ
      _ = (C * (s * δ)) * l := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  calc
    2 * c * l = c * (2 * l) := by ring
    _ ≤ c * (C * (s * δ)) := mul_le_mul_of_nonneg_left h hc.le
    _ = (c * s * δ) * C := by ring

/-- Direct proof of the curl integral in Corollary 8.3 from Sections 7 and 8.
The normalized crossing time is at least `2 * L j ^ 2`. The factor
`μ j ^ (1/8)` cancels between the speed upper bound and the curl lower bound.

The hypotheses: `c > 0`, `C > 0`; the times `t j` are nondecreasing; `L j → ∞`; `u s` is of class
`C¹` for `s ∈ [0, T)`; and for all large `j`: `0 ≤ t j`, `t (j + 1) ≤ T`, `μ j > 0`,
`2 * L j ^ 2 ≤ r j * (t (j + 1) - t j)`, `r j ≤ C * μ j ^ (1/8) * L j`, and
`c * μ j ^ (1/8) ≤ ‖curl (u s) 0‖` for `s ∈ [t j, t (j + 1))`. The conclusion: the integral over
`[0, T)` of `torusLInf (curl (u s))` is `⊤`. This replaces the Beale, Kato and Majda criterion
that the paper quotes. The proof: the interval `[t j, t (j + 1))` contributes at least
`(2 c / C) * L j`, which exceeds any finite value of the integral for large `j`. -/
theorem curlIntegral_eq_top_of_activation_bounds {T c C : ℝ} {u : Velocity}
    {t μ L r : ℕ → ℝ} (hc : 0 < c) (hC : 0 < C) (ht : Monotone t)
    (hL : Tendsto L atTop atTop) (hsmooth : ∀ s ∈ Ico 0 T, ContDiff ℝ 1 (u s))
    (hbounds : ∀ᶠ j in atTop, 0 ≤ t j ∧ t (j + 1) ≤ T ∧ 0 < μ j ∧
      2 * L j ^ 2 ≤ r j * (t (j + 1) - t j) ∧
      r j ≤ C * μ j ^ (1 / 8 : ℝ) * L j ∧
      ∀ s ∈ Ico (t j) (t (j + 1)), c * μ j ^ (1 / 8 : ℝ) ≤ ‖curl (u s) 0‖) :
    (∫⁻ s in Ico 0 T, torusLInf (curl (u s))) = ⊤ := by
  let I := ∫⁻ s in Ico 0 T, torusLInf (curl (u s))
  change I = ⊤
  by_contra hI
  have hcoef : 0 < 2 * c / C := div_pos (mul_pos (by norm_num) hc) hC
  have hlarge := (hL.const_mul_atTop hcoef).eventually_ge_atTop (I.toReal + 1)
  have hLpos := hL.eventually_ge_atTop (1 : ℝ)
  obtain ⟨j, ⟨haj, hbj, hμj, hcross, hspeed, hcurl⟩, hj, hLj⟩ :=
    (hbounds.and (hlarge.and hLpos)).exists
  have hmass := activationInterval_curl_mass hc hC (zero_lt_one.trans_le hLj)
    (sub_nonneg.mpr (ht (Nat.le_succ j))) hcross hspeed
  have hbound := curlIntegral_lower_bound_on_interval haj hbj
    (mul_nonneg hc.le (Real.rpow_nonneg hμj.le _)) hsmooth hcurl
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hI).mp
    ((ENNReal.ofReal_le_ofReal hmass).trans hbound)
  exact (not_le_of_gt (lt_add_one _)) (hj.trans hreal)

/-- The lower-order terms in the central curl estimate can absorb at most half
of the leading power for sufficiently large frequencies: if `c > 0` and `μ j → ∞`, then for all
large `j`, `(c / 2) * μ j ^ (1/8) ≤ c * μ j ^ (1/8) - B * μ j ^ (1/32) - B`, for any real `B`. With
it the bound (8.2) of the paper gives both the blowup of the vorticity at the origin and the
divergence of its integral. The proof: `B μ^(1/32)` and `B` are each at most `(c/4) μ^(1/8)` once
`μ^(3/32)` and `μ^(1/8)` exceed `4B/c`. -/
theorem eventually_half_curl_power_lower_bound {c B : ℝ} {μ : ℕ → ℝ}
    (hc : 0 < c) (hμ : Tendsto μ atTop atTop) :
    ∀ᶠ j in atTop, (c / 2) * μ j ^ (1 / 8 : ℝ) ≤
      c * μ j ^ (1 / 8 : ℝ) - B * μ j ^ (1 / 32 : ℝ) - B := by
  have hgap := ((tendsto_rpow_atTop (by norm_num : 0 < (3 / 32 : ℝ))).comp hμ).eventually_ge_atTop
    (4 * B / c)
  have hmain := ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).comp hμ).eventually_ge_atTop
    (4 * B / c)
  filter_upwards [hμ.eventually_gt_atTop 0, hgap, hmain] with j hjμ hjgap hjmain
  have hpower : μ j ^ (3 / 32 : ℝ) * μ j ^ (1 / 32 : ℝ) = μ j ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hjμ]
    norm_num
  have hb₁ : B ≤ (c / 4) * μ j ^ (3 / 32 : ℝ) := by
    change 4 * B / c ≤ μ j ^ (3 / 32 : ℝ) at hjgap
    nlinarith only [(div_le_iff₀ hc).mp hjgap]
  have hb₂ : B ≤ (c / 4) * μ j ^ (1 / 8 : ℝ) := by
    change 4 * B / c ≤ μ j ^ (1 / 8 : ℝ) at hjmain
    nlinarith only [(div_le_iff₀ hc).mp hjmain]
  have herror : B * μ j ^ (1 / 32 : ℝ) ≤ (c / 4) * μ j ^ (1 / 8 : ℝ) := by
    rw [← hpower, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb₁ (Real.rpow_nonneg hjμ.le _)
  linarith only [herror, hb₂]

/-- The lower bound before absorbing the older gradients and uniformly bounded errors in
Section 8 suffices for the direct curl-integral argument.

The hypotheses are those of `curlIntegral_eq_top_of_activation_bounds`, with `μ j → ∞` in the
place of `μ j > 0` and with the lower bound
`c * μ j ^ (1/8) - B * μ j ^ (1/32) - B ≤ ‖curl (u s) 0‖` on `[t j, t (j + 1))`, which is the form
of the bound (8.2) of the paper. The conclusion is again that the integral over `[0, T)` of
`torusLInf (curl (u s))` is `⊤`. The limit theorem applies this version. The proof absorbs the
two error terms by `eventually_half_curl_power_lower_bound` and applies the previous theorem
with `c / 2`. -/
theorem curlIntegral_eq_top_of_activation_bounds_with_errors {T c C B : ℝ} {u : Velocity}
    {t μ L r : ℕ → ℝ} (hc : 0 < c) (hC : 0 < C) (ht : Monotone t)
    (hμ : Tendsto μ atTop atTop) (hL : Tendsto L atTop atTop)
    (hsmooth : ∀ s ∈ Ico 0 T, ContDiff ℝ 1 (u s))
    (hbounds : ∀ᶠ j in atTop, 0 ≤ t j ∧ t (j + 1) ≤ T ∧
      2 * L j ^ 2 ≤ r j * (t (j + 1) - t j) ∧
      r j ≤ C * μ j ^ (1 / 8 : ℝ) * L j ∧
      ∀ s ∈ Ico (t j) (t (j + 1)), c * μ j ^ (1 / 8 : ℝ) - B * μ j ^ (1 / 32 : ℝ) - B
        ≤ ‖curl (u s) 0‖) :
    (∫⁻ s in Ico 0 T, torusLInf (curl (u s))) = ⊤ := by
  apply curlIntegral_eq_top_of_activation_bounds (half_pos hc) hC ht hL hsmooth
  · filter_upwards [hbounds, hμ.eventually_gt_atTop 0,
      eventually_half_curl_power_lower_bound hc (B := B) hμ] with j hj hjμ hpower
    obtain ⟨haj, hbj, hcross, hspeed, hcurl⟩ := hj
    exact ⟨haj, hbj, hjμ, hcross, hspeed, fun s hs => hpower.trans (hcurl s hs)⟩

end TorusEuler
