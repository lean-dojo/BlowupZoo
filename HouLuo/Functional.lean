/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Symmetry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import HouLuo.Form
import HouLuo.HalfPeriod
import HouLuo.Regularity
import HouLuo.Representation
import CAS.ExactTactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PDE.Analysis.Integration.BoundedIntegrand
import PDE.Analysis.Integration.DerivativeEnergy

/-!
# The functionals `I` and `J` of the proof of Theorem 2.1

The proof of Theorem 2.1 of Choi, Hou, Kiselev, Luo, Šverák and Yao in the periodic case follows
two functionals of the temperature `θ` and the vorticity `ω` on the half period. With
`μ = π / L`,

`I (t) = ∫₀^{L/2} (θ (x, t) - θ (0, t)) cot (μ x) dx`, (4.7), and
`J (t) = (2 / π) ∫₀^{L/2} (θ (x, t) - θ (0, t)) ω (x, t) cot (μ x) dx`.

They are `HouLuo.moment` and `HouLuo.mixedMoment`. The paper normalizes `θ (0, t) = 0`; here the
value at `x = 0`, which a solution from admissible data keeps
(`HouLuo.IsSolution.temperature_zero`), is subtracted. For a solution of the class
`HouLuo.IsSolution` on `[0, T]` from data of the class `HouLuo.IsAdmissible`, and `0 < t < T`,
this file proves the two differential inequalities that lead to (4.9):

* `HouLuo.IsSolution.mixedMoment_le_deriv_moment`: `I' ≥ J`;
* `HouLuo.IsSolution.le_deriv_mixedMoment`: `J' ≥ (2 / L²) I²`.

It also proves what the comparison argument needs besides: `J ≥ 0`
(`HouLuo.IsSolution.mixedMoment_nonneg`), the continuity of `I` and `J` on `[0, T]`
(`HouLuo.IsSolution.continuousOn_moment`, `HouLuo.IsSolution.continuousOn_mixedMoment`), and the
time derivatives `I' = -∫₀^{L/2} u θ_x cot (μ x) dx` (`HouLuo.IsSolution.hasDerivAt_moment`) and
`J' = (2 / π) ∫₀^{L/2} (-u θ_x ω + (θ - θ (0)) (θ_x - u ω_x)) cot (μ x) dx`
(`HouLuo.IsSolution.hasDerivAt_mixedMoment`).

## How it works

The two inequalities are statements about one time. They are proved for every admissible pair
`(f, g)` with `f` of class `C¹` and period `L` and `g` of class `C¹`, with
`u = logSinePotential L f`:

* `HouLuo.IsAdmissible.mixedMoment_le`: `J ≤ -∫₀^{L/2} u g' cot (μ x) dx`. Lemma 4.1, in the form
  `HouLuo.two_div_pi_mul_integral_le`, bounds `-u (x) cot (μ x)` from below by
  `(2 / π) ∫ₓ^{L/2} f (y) cot (μ y) dy`; this is integrated against `g' ≥ 0`, and an integration
  by parts gives `J`.
* `HouLuo.IsAdmissible.two_div_sq_mul_moment_sq_le`: `(2 / L²) I²` is at most the integral that
  is `J'` along a solution. That integral is `T₁ + T₂` with
  `T₁ = -(2 / π) ∫₀^{L/2} u cot (μ x) ((g - g (0)) f)' dx` and
  `T₂ = (2 / π) ∫₀^{L/2} (g - g (0)) g' cot (μ x) dx`. After an integration by parts `T₁ ≥ 0` is
  Lemma 4.2 in the form `HouLuo.form_nonneg`, with the weight `g - g (0)`, which is (4.8)
  (`HouLuo.IsAdmissible.integral_velocity_mul_cot_mul_deriv_nonpos`). Another integration by
  parts (`HouLuo.two_mul_integral_sub_mul_deriv_mul_cot`) and the Cauchy–Schwarz inequality give
  `T₂ ≥ (2 / L²) I²` (`HouLuo.pi_div_sq_mul_moment_sq_le`). The Cauchy–Schwarz inequality against
  `cos (μ x)` in place of `1` gives twice as much, `T₂ ≥ (4 / L²) I²`
  (`HouLuo.two_mul_pi_div_sq_mul_moment_sq_le`), and
  `HouLuo.IsAdmissible.two_mul_div_sq_mul_moment_sq_le` takes the constant of either bound.

The weight `cot (μ x)` is not bounded at `x = 0`. The functions `g - g (0)`, `f` and `u` vanish
there, so their products with the weight are bounded on the half period, by Jordan's inequality
`sin (μ x) ≥ 2 x / L`. This gives the integrability of every integrand, the vanishing of the
boundary terms, and the constant bounds with which `I` and `J` are differentiated under the
integral sign by dominated convergence. In Lean `cot 0 = 0`, and the point `x = 0` plays no
role.

## References

* K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák, and Y. Yao, "On the finite-time blowup of a
  one-dimensional model for the three-dimensional axisymmetric Euler equations", *Comm. Pure
  Appl. Math.* 70 (2017), no. 11, 2218-2243; numbering of arXiv:1407.4776v2, Section 4, proof of
  Theorem 2.1, (4.7) to (4.9). <https://doi.org/10.1002/cpa.21697>
  <https://arxiv.org/abs/1407.4776v2>
-/

@[expose] public noncomputable section

open Set Real MeasureTheory Filter
open scoped Topology
open PDE.Analysis (logSinePotential continuous_logSinePotential continuous_logSinePotential_deriv
  hasDerivAt_logSinePotential sq_integral_le_mul_integral_sq continuousOn_integral_of_norm_le
  hasDerivAt_integral_of_norm_le)

namespace HouLuo

variable {L : ℝ} {f g : ℝ → ℝ}

/-! ### The functionals at a fixed time -/

/-- The functional `I = ∫₀^{L/2} (θ (x) - θ (0)) cot (μ x) dx` of (4.7), for a temperature `g`.
(The paper normalizes `θ (0) = 0`.) -/
def moment (L : ℝ) (g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * cot (π * x / L)

/-- The functional `J = (2 / π) ∫₀^{L/2} (θ (x) - θ (0)) ω (x) cot (μ x) dx` of the proof of
Theorem 2.1. -/
def mixedMoment (L : ℝ) (f g : ℝ → ℝ) : ℝ :=
  2 / π * ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * f x * cot (π * x / L)

/-- **The integration by parts of `T₂`.** For `L > 0` and a temperature `g` of class `C¹`,
`2 ∫₀^{L/2} (g - g (0)) g' cot (π x / L) dx = (π / L) ∫₀^{L/2} (g - g (0))² / sin² (π x / L) dx`.
Both integrands are integrable, and the boundary terms of `(g - g (0))² cot (π x / L)` vanish at
both ends of the half period. -/
theorem two_mul_integral_sub_mul_deriv_mul_cot (hL : 0 < L) (hg : ContDiff ℝ 1 g) :
    2 * ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * deriv g x * cot (π * x / L) =
      π / L * ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2 := by
  have hL2 : (0 : ℝ) < L / 2 := half_pos hL
  have hθ : Continuous fun x ↦ g x - g 0 := hg.continuous.sub continuous_const
  obtain ⟨M, hM⟩ := exists_abs_sub_le_mul hg (L / 2)
  have hs : IntervalIntegrable (fun x ↦ (g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2)
      volume 0 (L / 2) :=
    intervalIntegrable_mul_div_sin_sq hL hθ hθ hM hM
  have h9 := intervalIntegrable_sub_mul_deriv_mul_cot hL hg
  have hd : ∀ x ∈ Ioo 0 (L / 2),
      HasDerivAt (fun x ↦ (g x - g 0) * cot (π * x / L) * (g x - g 0))
        (2 * ((g x - g 0) * deriv g x * cot (π * x / L)) -
          π / L * ((g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2)) x := fun x hx ↦ by
    have hsin := (sin_pi_mul_div_pos hL ⟨hx.1, hx.2.trans (half_lt_self hL)⟩).ne'
    have hgx := (hg.differentiable_one x).hasDerivAt.sub_const (g 0)
    have h := (hgx.fun_mul (hasDerivAt_cot hsin)).fun_mul hgx
    convert h using 1
    cas
  have h0 : Tendsto (fun x ↦ (g x - g 0) * cot (π * x / L) * (g x - g 0)) (𝓝[>] 0) (𝓝 0) := by
    refine bdd_le_mul_tendsto_zero' (M * (L / 2)) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT hL2] with x hx
      exact abs_mul_cot_le hL hx (hM x (Ioc_subset_Icc_self hx))
    · have h := (hθ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [sub_self] at h
  have h2 : Tendsto (fun x ↦ (g x - g 0) * cot (π * x / L) * (g x - g 0)) (𝓝[<] (L / 2))
      (𝓝 0) := by
    have hc : ContinuousAt (fun x ↦ (g x - g 0) * cot (π * x / L) * (g x - g 0)) (L / 2) :=
      (hθ.continuousAt.mul ((continuousOn_cot hL).continuousAt
        (Ioo_mem_nhds hL2 (half_lt_self hL)))).mul hθ.continuousAt
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (L / 2)))
    rwa [cot_half hL.ne', mul_zero, zero_mul] at h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hL2 hd
    ((h9.const_mul 2).sub (hs.const_mul (π / L))) h0 h2
  rwa [intervalIntegral.integral_sub (h9.const_mul 2) (hs.const_mul (π / L)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_zero,
    sub_eq_zero] at h

/-- **The bound of `T₂`** in the proof of Theorem 2.1: for a temperature `g` of class `C¹`,
`(π / L²) I² ≤ ∫₀^{L/2} (g (x) - g (0)) g' (x) cot (π x / L) dx`. -/
theorem pi_div_sq_mul_moment_sq_le (hL : 0 < L) (hg : ContDiff ℝ 1 g) :
    π / L ^ 2 * moment L g ^ 2 ≤
      ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * deriv g x * cot (π * x / L) := by
  have hL2 : (0 : ℝ) < L / 2 := half_pos hL
  have hθ : Continuous fun x ↦ g x - g 0 := hg.continuous.sub continuous_const
  obtain ⟨M, hM⟩ := exists_abs_sub_le_mul hg (L / 2)
  have hq : IntervalIntegrable (fun x ↦ (g x - g 0) * cot (π * x / L)) volume 0 (L / 2) :=
    intervalIntegrable_mul_cot hL hθ hM
  have hs : IntervalIntegrable (fun x ↦ (g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2)
      volume 0 (L / 2) :=
    intervalIntegrable_mul_div_sin_sq hL hθ hθ hM hM
  have hq2 : IntervalIntegrable (fun x ↦ ((g x - g 0) * cot (π * x / L)) ^ 2) volume 0 (L / 2) :=
    (hs.mul_continuousOn (g := fun x ↦ cos (π * x / L) ^ 2) (by fun_prop)).congr
      fun _ _ ↦ (mul_cot_sq _ _).symm
  have hparts := two_mul_integral_sub_mul_deriv_mul_cot hL hg
  -- `cot² ≤ 1 / sin²` and the Cauchy–Schwarz inequality
  have hle : ∫ x in (0 : ℝ)..(L / 2), ((g x - g 0) * cot (π * x / L)) ^ 2 ≤
      ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2 := by
    refine intervalIntegral.integral_mono_on hL2.le hq2 hs fun x _ ↦ ?_
    rw [mul_cot_sq]
    exact mul_le_of_le_one_right (div_nonneg (mul_self_nonneg _) (sq_nonneg _)) (cos_sq_le_one _)
  have hcs := sq_integral_le_mul_integral_sq hL2.le hq hq2
  rw [sub_zero] at hcs
  have key : ∀ I Q S N : ℝ, I ^ 2 ≤ L / 2 * Q → Q ≤ S → 2 * N = π / L * S →
      π / L ^ 2 * I ^ 2 ≤ N := by
    intro I Q S N h1 h2 h3
    have h4 : π / L ^ 2 * I ^ 2 ≤ π / L ^ 2 * (L / 2 * Q) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : π / L ^ 2 * (L / 2 * Q) = π / L * Q / 2 := by cas using [hL.ne']
    have h6 : π / L * Q ≤ π / L * S := mul_le_mul_of_nonneg_left h2 (div_pos pi_pos hL).le
    cas
  exact key _ _ _ _ hcs hle hparts

/-- **The Cauchy–Schwarz step with the constant `2`.** For `L > 0` and a temperature `g` of class
`C¹`, `(2 π / L²) I² ≤ ∫₀^{L/2} (g (x) - g (0)) g' (x) cot (π x / L) dx`, where `I` is
`HouLuo.moment L g`. This is twice the bound of `pi_div_sq_mul_moment_sq_le`, which drops
`cos² ≤ 1`. After the integration by parts `two_mul_integral_sub_mul_deriv_mul_cot`, the
Cauchy–Schwarz inequality for `(g - g (0)) / sin (π x / L)` and `cos (π x / L)`, with
`∫₀^{L/2} cos² (π x / L) dx = L / 4`, then bounds `I²` by `L / 4` times the last integral. -/
theorem two_mul_pi_div_sq_mul_moment_sq_le (hL : 0 < L) (hg : ContDiff ℝ 1 g) :
    2 * π / L ^ 2 * moment L g ^ 2 ≤
      ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * deriv g x * cot (π * x / L) := by
  have hL2 : (0 : ℝ) < L / 2 := half_pos hL
  have hθ : Continuous fun x ↦ g x - g 0 := hg.continuous.sub continuous_const
  obtain ⟨M, hM⟩ := exists_abs_sub_le_mul hg (L / 2)
  have hq : IntervalIntegrable (fun x ↦ (g x - g 0) * cot (π * x / L)) volume 0 (L / 2) :=
    intervalIntegrable_mul_cot hL hθ hM
  have hs : IntervalIntegrable (fun x ↦ (g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2)
      volume 0 (L / 2) :=
    intervalIntegrable_mul_div_sin_sq hL hθ hθ hM hM
  have hc : IntervalIntegrable (fun x ↦ cos (π * x / L) ^ 2) volume 0 (L / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hparts := two_mul_integral_sub_mul_deriv_mul_cot hL hg
  -- `∫₀^{L/2} cos² (π x / L) dx = L / 4`
  have hcos : ∫ x in (0 : ℝ)..(L / 2), cos (π * x / L) ^ 2 = L / 4 := by
    have hc0 : π / L ≠ 0 := (div_pos pi_pos hL).ne'
    have e : (fun x : ℝ ↦ cos (π * x / L) ^ 2) = fun x ↦ cos (π / L * x) ^ 2 := by
      funext x
      rw [mul_div_right_comm]
    rw [e, intervalIntegral.integral_comp_mul_left (fun x ↦ cos x ^ 2) hc0, integral_cos_sq,
      show π / L * (L / 2) = π / 2 by field_simp, mul_zero, cos_pi_div_two, sin_zero,
      smul_eq_mul]
    field_simp
    ring
  -- the Cauchy–Schwarz inequality for `(g - g (0)) / sin` and `cos`
  set S := ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ S - 2 * t * moment L g + t ^ 2 * (L / 4) := fun t ↦ by
    have hpt : ∀ x : ℝ, ((g x - g 0) / sin (π * x / L) - t * cos (π * x / L)) ^ 2 =
        (g x - g 0) * (g x - g 0) / sin (π * x / L) ^ 2 -
          2 * t * ((g x - g 0) * cot (π * x / L)) + t ^ 2 * cos (π * x / L) ^ 2 := fun x ↦ by
      rw [cot_eq_cos_div_sin]
      ring
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hL2.le
      fun x (_ : x ∈ Icc 0 (L / 2)) ↦
        sq_nonneg ((g x - g 0) / sin (π * x / L) - t * cos (π * x / L))
    simp_rw [hpt] at hnn
    rwa [intervalIntegral.integral_add (hs.sub (hq.const_mul (2 * t))) (hc.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hs (hq.const_mul (2 * t)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hcos] at hnn
  have hB : (0 : ℝ) < L / 4 := by positivity
  have hcs : moment L g ^ 2 ≤ S * (L / 4) := by
    have h := mul_nonneg (hquad (moment L g / (L / 4))) hB.le
    have e : (S - 2 * (moment L g / (L / 4)) * moment L g +
        (moment L g / (L / 4)) ^ 2 * (L / 4)) * (L / 4) = S * (L / 4) - moment L g ^ 2 := by
      field_simp
      ring
    rw [e] at h
    linarith
  have h3 : 2 * π / L ^ 2 * moment L g ^ 2 ≤ 2 * π / L ^ 2 * (S * (L / 4)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have h4 : 2 * π / L ^ 2 * (S * (L / 4)) = π / L * S / 2 := by
    field_simp
    ring
  linarith

namespace IsAdmissible

/-- On the half period the vorticity and the velocity of an admissible pair grow at most
linearly from `x = 0`: there is `M` with `|f x| ≤ M x` and `|u x| ≤ M x` on `[0, L / 2]`. -/
theorem exists_abs_le_mul (ha : IsAdmissible L f g) (hL : 0 < L) (hf : ContDiff ℝ 1 f)
    (hper : f.Periodic L) :
    ∃ M, ∀ x ∈ Icc 0 (L / 2), |f x| ≤ M * x ∧ |logSinePotential L f x| ≤ M * x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L / 2)).exists_bound_of_continuousOn
    (hf.continuous_deriv_one.prodMk (continuous_logSinePotential_deriv hL hf hper)).continuousOn
  exact ⟨M, fun x hx ↦ ⟨abs_le_mul_of_hasDerivAt ha.odd.map_zero
      (fun y ↦ (hf.differentiable_one y).hasDerivAt)
      (fun y hy ↦ (norm_fst_le _).trans (hM y hy)) hx,
    abs_le_mul_of_hasDerivAt (ha.velocity_zero hper)
      (hasDerivAt_logSinePotential hL hf hper) (fun y hy ↦ (norm_snd_le _).trans (hM y hy)) hx⟩⟩

/-- For an admissible pair `(f, g)` with velocity `u = logSinePotential L f`,
`u cot (π x / L) ((g - g (0)) f)'` is integrable on `(0, L / 2)`. -/
theorem intervalIntegrable_velocity_mul_cot_mul_deriv (ha : IsAdmissible L f g) (hL : 0 < L)
    (hf : ContDiff ℝ 1 f) (hper : f.Periodic L) (hg : ContDiff ℝ 1 g) :
    IntervalIntegrable (fun x ↦ logSinePotential L f x * cot (π * x / L) *
      (deriv g x * f x + (g x - g 0) * deriv f x)) volume 0 (L / 2) := by
  obtain ⟨M, hM⟩ := ha.exists_abs_le_mul hL hf hper
  have hθ : Continuous fun x ↦ g x - g 0 := hg.continuous.sub continuous_const
  exact (intervalIntegrable_mul_cot hL (continuous_logSinePotential hL hf.continuous hper)
    fun x hx ↦ (hM x hx).2).mul_continuousOn
    ((hg.continuous_deriv_one.mul hf.continuous).add (hθ.mul hf.continuous_deriv_one)).continuousOn

/-- The functional `J` of an admissible pair is nonnegative. -/
theorem mixedMoment_nonneg (ha : IsAdmissible L f g) (hL : 0 < L) (hg : Differentiable ℝ g) :
    0 ≤ mixedMoment L f g := by
  have h0 : (0 : ℝ) ∈ Icc 0 (L / 2) := left_mem_Icc.2 (half_pos hL).le
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (half_pos hL).le
    fun x hx ↦ mul_nonneg (mul_nonneg ?_ (ha.nonneg x hx)) (cot_nonneg hL hx))
  exact sub_nonneg.2 (ha.monotoneOn hg h0 hx hx.1)

/-- **The inequality `I' ≥ J` at a fixed time.** For an admissible pair `(f, g)` with velocity
`u = logSinePotential L f`, `J ≤ -∫₀^{L/2} u g' cot (π x / L) dx`. The right side is the time
derivative of `I` along a solution. -/
theorem mixedMoment_le (ha : IsAdmissible L f g) (hL : 0 < L) (hf : ContDiff ℝ 1 f)
    (hper : f.Periodic L) (hg : ContDiff ℝ 1 g) :
    mixedMoment L f g ≤
      -∫ x in (0 : ℝ)..(L / 2), logSinePotential L f x * deriv g x * cot (π * x / L) := by
  obtain ⟨M, hM⟩ := ha.exists_abs_le_mul hL hf hper
  obtain ⟨N, hN⟩ := exists_abs_sub_le_mul hg (L / 2)
  have hL2 : (0 : ℝ) < L / 2 := half_pos hL
  have hg' := hg.continuous_deriv_one
  have hθ : Continuous fun x ↦ g x - g 0 := hg.continuous.sub continuous_const
  have hc : IntervalIntegrable (fun y ↦ f y * cot (π * y / L)) volume 0 (L / 2) :=
    intervalIntegrable_mul_cot hL hf.continuous fun x hx ↦ (hM x hx).1
  have hθfc : IntervalIntegrable (fun x ↦ (g x - g 0) * f x * cot (π * x / L))
      volume 0 (L / 2) :=
    ((intervalIntegrable_mul_cot hL hθ hN).mul_continuousOn hf.continuous.continuousOn).congr
      fun _ _ ↦ mul_right_comm _ _ _
  have hugc : IntervalIntegrable (fun x ↦ logSinePotential L f x * deriv g x * cot (π * x / L))
      volume 0 (L / 2) :=
    ((intervalIntegrable_mul_cot hL (continuous_logSinePotential hL hf.continuous hper)
      fun x hx ↦ (hM x hx).2).mul_continuousOn hg'.continuousOn).congr
      fun _ _ ↦ mul_right_comm _ _ _
  -- `Φ (x) = ∫ₓ^{L/2} f (y) cot (π y / L) dy`
  let Φ : ℝ → ℝ := fun x ↦ ∫ y in x..(L / 2), f y * cot (π * y / L)
  have hΦc : ContinuousOn Φ (Icc 0 (L / 2)) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left
      ((intervalIntegrable_iff' eNorm_ne_top).1 hc)
    rwa [uIcc_of_le hL2.le] at h
  have hΦ' : ∀ x ∈ Ioo 0 (L / 2), HasDerivAt Φ (-(f x * cot (π * x / L))) x := fun x hx ↦ by
    have hxL : x ∈ Ioo 0 L := ⟨hx.1, hx.2.trans (half_lt_self hL)⟩
    have hcont : ContinuousOn (fun y ↦ f y * cot (π * y / L)) (Ioo 0 L) :=
      hf.continuous.continuousOn.mul (continuousOn_cot hL)
    exact intervalIntegral.integral_hasDerivAt_left
      (hc.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hx.1.le hx.2.le) right_mem_uIcc))
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hxL)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hxL))
  have hgΦ : IntervalIntegrable (fun x ↦ deriv g x * Φ x) volume 0 (L / 2) :=
    (hg'.continuousOn.mul hΦc).intervalIntegrable_of_Icc hL2.le
  -- integration by parts: `∫ g' Φ = ∫ (g - g (0)) f cot`
  have hparts : ∫ x in (0 : ℝ)..(L / 2), deriv g x * Φ x =
      ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * f x * cot (π * x / L) := by
    have hd : ∀ x ∈ Ioo 0 (L / 2), HasDerivAt (fun x ↦ (g x - g 0) * Φ x)
        (deriv g x * Φ x - (g x - g 0) * f x * cot (π * x / L)) x := fun x hx ↦ by
      have h := ((hg.differentiable_one x).hasDerivAt.sub_const (g 0)).fun_mul (hΦ' x hx)
      convert h using 1
      cas
    have hcF : ContinuousOn (fun x ↦ (g x - g 0) * Φ x) (Icc 0 (L / 2)) :=
      hθ.continuousOn.mul hΦc
    have h0 : Tendsto (fun x ↦ (g x - g 0) * Φ x) (𝓝[>] 0) (𝓝 0) := by
      have h := (hcF 0 (left_mem_Icc.2 hL2.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hL2))
      rwa [sub_self, zero_mul] at h
    have h2 : Tendsto (fun x ↦ (g x - g 0) * Φ x) (𝓝[<] (L / 2)) (𝓝 0) := by
      have h := (hcF (L / 2) (right_mem_Icc.2 hL2.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hL2))
      have hΦ2 : Φ (L / 2) = 0 := intervalIntegral.integral_same
      rwa [hΦ2, mul_zero] at h
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hL2 hd
      (hgΦ.sub hθfc) h0 h2
    rwa [intervalIntegral.integral_sub hgΦ hθfc, sub_zero, sub_eq_zero] at h
  -- Lemma 4.1, integrated against `g' ≥ 0`
  have h1 : ∫ x in (0 : ℝ)..(L / 2), 2 / π * (deriv g x * Φ x) ≤
      ∫ x in (0 : ℝ)..(L / 2), -(logSinePotential L f x * deriv g x * cot (π * x / L)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hL2.le (hgΦ.const_mul _) hugc.neg
      fun x hx ↦ ?_
    have h2 := mul_le_mul_of_nonneg_left
      (two_div_pi_mul_integral_le hL hf.continuous hper ha.odd ha.nonneg hx)
      (ha.deriv_nonneg x (Ioo_subset_Icc_self hx))
    calc 2 / π * (deriv g x * Φ x) = deriv g x * (2 / π * Φ x) := by cas
      _ ≤ deriv g x * -(logSinePotential L f x * cot (π * x / L)) := h2
      _ = -(logSinePotential L f x * deriv g x * cot (π * x / L)) := by cas
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hparts] at h1
  exact h1

/-- **The bound `T₁ ≥ 0`**, (4.8), before the integration by parts: for an admissible pair
`(f, g)` with velocity `u = logSinePotential L f`,
`∫₀^{L/2} u cot (π x / L) ((g - g (0)) f)' dx ≤ 0`. After the integration by parts this is
`HouLuo.form_nonneg` with the weight `g - g (0)`. -/
theorem integral_velocity_mul_cot_mul_deriv_nonpos (ha : IsAdmissible L f g) (hL : 0 < L)
    (hf : ContDiff ℝ 1 f) (hper : f.Periodic L) (hg : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..(L / 2), logSinePotential L f x * cot (π * x / L) *
      (deriv g x * f x + (g x - g 0) * deriv f x) ≤ 0 := by
  obtain ⟨M, hM⟩ := ha.exists_abs_le_mul hL hf hper
  obtain ⟨N, hN⟩ := exists_abs_sub_le_mul hg (L / 2)
  have hL2 : (0 : ℝ) < L / 2 := half_pos hL
  have hu := continuous_logSinePotential hL hf.continuous hper
  have hθ : Continuous fun x ↦ g x - g 0 := hg.continuous.sub continuous_const
  have hG : ∀ x ∈ Ioc 0 (L / 2), HasDerivAt (fun y ↦ logSinePotential L f y * cot (π * y / L))
      (logSinePotential L (deriv f) x * cot (π * x / L) +
        logSinePotential L f x * (-(π / L) / sin (π * x / L) ^ 2)) x := fun x hx ↦
    (hasDerivAt_logSinePotential hL hf hper x).fun_mul
      (hasDerivAt_cot (sin_pi_mul_div_pos hL (Ioc_half_subset hL hx)).ne')
  have h7 := ha.intervalIntegrable_velocity_mul_cot_mul_deriv hL hf hper hg
  have h8 : IntervalIntegrable (fun x ↦ (g x - g 0) * f x *
      deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x) volume 0 (L / 2) := by
    have hA := (intervalIntegrable_mul_cot hL hθ hN).mul_continuousOn
      (g := fun x ↦ f x * logSinePotential L (deriv f) x)
      (hf.continuous.mul (continuous_logSinePotential_deriv hL hf hper)).continuousOn
    have hB := (intervalIntegrable_mul_div_sin_sq hL hθ hu hN
      fun x hx ↦ (hM x hx).2).mul_continuousOn (g := fun x ↦ f x * (π / L))
      (hf.continuous.mul continuous_const).continuousOn
    refine (hA.sub hB).congr fun x hx ↦ ?_
    rw [uIoc_of_le hL2.le] at hx
    rw [(hG x hx).deriv]
    cas
  -- integration by parts: `∫ (g - g (0)) f (u cot)' + ∫ u cot ((g - g (0)) f)' = 0`
  have hparts : (∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * f x *
      deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x) +
      ∫ x in (0 : ℝ)..(L / 2), logSinePotential L f x * cot (π * x / L) *
        (deriv g x * f x + (g x - g 0) * deriv f x) = 0 := by
    have hd : ∀ x ∈ Ioo 0 (L / 2),
        HasDerivAt (fun x ↦ logSinePotential L f x * cot (π * x / L) * ((g x - g 0) * f x))
          ((g x - g 0) * f x * deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x +
            logSinePotential L f x * cot (π * x / L) *
              (deriv g x * f x + (g x - g 0) * deriv f x)) x := fun x hx ↦ by
      have h := (hG x (Ioo_subset_Ioc_self hx)).differentiableAt.hasDerivAt.fun_mul
        (((hg.differentiable_one x).hasDerivAt.sub_const (g 0)).fun_mul
          (hf.differentiable_one x).hasDerivAt)
      convert h using 1
      cas
    have h0 : Tendsto (fun x ↦ logSinePotential L f x * cot (π * x / L) * ((g x - g 0) * f x))
        (𝓝[>] 0) (𝓝 0) := by
      refine bdd_le_mul_tendsto_zero' (M * (L / 2)) ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT hL2] with x hx
        exact abs_mul_cot_le hL hx (hM x (Ioc_subset_Icc_self hx)).2
      · have h := ((hθ.fun_mul hf.continuous).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [sub_self, zero_mul] at h
    have h2 : Tendsto (fun x ↦ logSinePotential L f x * cot (π * x / L) * ((g x - g 0) * f x))
        (𝓝[<] (L / 2)) (𝓝 0) := by
      have hc : ContinuousAt
          (fun x ↦ logSinePotential L f x * cot (π * x / L) * ((g x - g 0) * f x)) (L / 2) :=
        (hu.continuousAt.mul ((continuousOn_cot hL).continuousAt
          (Ioo_mem_nhds hL2 (half_lt_self hL)))).mul (hθ.mul hf.continuous).continuousAt
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (L / 2)))
      rwa [ha.velocity_half hper, zero_mul, zero_mul] at h
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hL2 hd (h8.add h7) h0 h2
    rwa [intervalIntegral.integral_add h8 h7, sub_zero] at h
  -- Lemma 4.2 with the weight `g - g (0)`
  have hm := ha.monotoneOn hg.differentiable_one
  have hform : 0 ≤ ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * f x *
      deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x :=
    form_nonneg hL hf hper ha.odd ha.nonneg (w := fun x ↦ g x - g 0) (C := g (L / 2) - g 0)
      (fun x hx y hy hxy ↦
        sub_le_sub_right (hm (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy) _)
      (fun x hx ↦ sub_nonneg.2 (hm (left_mem_Icc.2 hL2.le) (Ioo_subset_Icc_self hx) hx.1.le))
      (fun x hx ↦
        sub_le_sub_right (hm (Ioo_subset_Icc_self hx) (right_mem_Icc.2 hL2.le) hx.2.le) _)
  cas

/-- **The inequality `J' ≥ (2 m / L²) I²` at a fixed time**, for every constant `m` of the bound
of `T₂`: if `(m π / L²) I² ≤ ∫₀^{L/2} (g - g (0)) g' cot (π x / L) dx`, then for an admissible
pair `(f, g)` with velocity `u = logSinePotential L f`, `f` of class `C¹` and period `L` and `g`
of class `C¹`,
`(2 m / L²) I² ≤ (2 / π) ∫₀^{L/2} (-u g' f + (g - g (0)) (g' - u f')) cot (π x / L) dx`. The right
side is the time derivative of `J` along a solution. The paper's `m = 1` is
`two_div_sq_mul_moment_sq_le`, and `two_mul_pi_div_sq_mul_moment_sq_le` gives `m = 2`. -/
theorem two_mul_div_sq_mul_moment_sq_le {m : ℝ}
    (hm : m * π / L ^ 2 * moment L g ^ 2 ≤
      ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * deriv g x * cot (π * x / L))
    (ha : IsAdmissible L f g) (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hper : f.Periodic L)
    (hg : ContDiff ℝ 1 g) :
    2 * m / L ^ 2 * moment L g ^ 2 ≤ 2 / π * ∫ x in (0 : ℝ)..(L / 2),
      (-(logSinePotential L f x * deriv g x) * f x +
        (g x - g 0) * (deriv g x - logSinePotential L f x * deriv f x)) * cot (π * x / L) := by
  have hsplit : ∫ x in (0 : ℝ)..(L / 2), (-(logSinePotential L f x * deriv g x) * f x +
      (g x - g 0) * (deriv g x - logSinePotential L f x * deriv f x)) * cot (π * x / L) =
      (∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * deriv g x * cot (π * x / L)) -
        ∫ x in (0 : ℝ)..(L / 2), logSinePotential L f x * cot (π * x / L) *
          (deriv g x * f x + (g x - g 0) * deriv f x) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_sub_mul_deriv_mul_cot hL hg)
      (ha.intervalIntegrable_velocity_mul_cot_mul_deriv hL hf hper hg)]
    exact intervalIntegral.integral_congr fun x _ ↦ by cas
  have h1 := ha.integral_velocity_mul_cot_mul_deriv_nonpos hL hf hper hg
  rw [hsplit]
  calc 2 * m / L ^ 2 * moment L g ^ 2 = 2 / π * (m * π / L ^ 2 * moment L g ^ 2) := by
        cas using [hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The inequality `J' ≥ (2 / L²) I²` at a fixed time.** For an admissible pair `(f, g)` with
velocity `u = logSinePotential L f`,
`(2 / L²) I² ≤ (2 / π) ∫₀^{L/2} (-u g' f + (g - g (0)) (g' - u f')) cot (π x / L) dx`. The right
side is the time derivative of `J` along a solution. This is `two_mul_div_sq_mul_moment_sq_le` at
the constant `m = 1` of the paper, `pi_div_sq_mul_moment_sq_le`. -/
theorem two_div_sq_mul_moment_sq_le (ha : IsAdmissible L f g) (hL : 0 < L)
    (hf : ContDiff ℝ 1 f) (hper : f.Periodic L) (hg : ContDiff ℝ 1 g) :
    2 / L ^ 2 * moment L g ^ 2 ≤ 2 / π * ∫ x in (0 : ℝ)..(L / 2),
      (-(logSinePotential L f x * deriv g x) * f x +
        (g x - g 0) * (deriv g x - logSinePotential L f x * deriv f x)) * cot (π * x / L) := by
  simpa only [mul_one] using ha.two_mul_div_sq_mul_moment_sq_le (m := 1)
    (by simpa only [one_mul] using pi_div_sq_mul_moment_sq_le hL hg) hL hf hper hg

end IsAdmissible

/-! ### The functionals along a solution -/

namespace IsSolution

variable {T : ℝ} {ω θ : ℝ → ℝ → ℝ}

/-- Along a solution from admissible data, `∂ₜ (θ (x, t) - θ (0, t)) = -u θ_x` for
`0 < t < T`. -/
theorem hasDerivAt_temperature_sub (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ θ x s - θ 0 s) (-(logSinePotential L (ω · t) x * deriv (θ · t) x)) t := by
  have hd := (h.hasDerivAt_temperature x ht).fun_sub (h.hasDerivAt_temperature 0 ht)
  rwa [h.velocity_zero hL h₀ (Ioo_subset_Icc_self ht), zero_mul, neg_zero, sub_zero] at hd

/-- One constant bounds, at every time of `[0, T]` and on the half period, the integrands of
`I`, of `J`, of `I'` and of `J'` along a solution from admissible data. -/
theorem exists_abs_integrand_le (h : IsSolution L T ω θ) (hL : 0 < L) (hT : 0 < T)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) :
    ∃ C, ∀ t ∈ Icc 0 T, ∀ x ∈ Ioc 0 (L / 2),
      |(θ x t - θ 0 t) * cot (π * x / L)| ≤ C ∧
      |(θ x t - θ 0 t) * ω x t * cot (π * x / L)| ≤ C ∧
      |-(logSinePotential L (ω · t) x * deriv (θ · t) x * cot (π * x / L))| ≤ C ∧
      |(-(logSinePotential L (ω · t) x * deriv (θ · t) x) * ω x t + (θ x t - θ 0 t) *
        (deriv (θ · t) x - logSinePotential L (ω · t) x * deriv (ω · t) x)) *
          cot (π * x / L)| ≤ C := by
  obtain ⟨M, hM⟩ := h.exists_bound hL hT
  refine ⟨max (M * (L / 2)) (max (M * (L / 2) * M)
    (M * (L / 2) * M * M + M * (L / 2) * (M + M * M))), fun t ht x hx ↦ ?_⟩
  obtain ⟨hω, hω', hθ', -, hu, -⟩ := hM x t ht
  have hx' := Ioc_subset_Icc_self hx
  have hθc : |(θ x t - θ 0 t) * cot (π * x / L)| ≤ M * (L / 2) :=
    abs_mul_cot_le hL hx (abs_le_mul_of_hasDerivAt (w := fun y ↦ θ y t - θ 0 t) (sub_self _)
      (fun y ↦ (((h.contDiff_temperature ht).of_le one_le_two).differentiable_one
        y).hasDerivAt.sub_const _) (fun y _ ↦ (hM y t ht).2.2.1) hx')
  have huc : |logSinePotential L (ω · t) x * cot (π * x / L)| ≤ M * (L / 2) :=
    abs_mul_cot_le hL hx (abs_le_mul_of_hasDerivAt (h.velocity_zero hL h₀ ht)
      (h.hasDerivAt_velocity hL ht) (fun y _ ↦ (hM y t ht).2.2.2.2.2) hx')
  refine ⟨hθc.trans (le_max_left _ _), ?_, ?_, ?_⟩
  · rw [mul_right_comm, ← Real.norm_eq_abs]
    exact le_trans (norm_mul_le_of_le hθc hω) (le_max_of_le_right (le_max_left _ _))
  · rw [abs_neg, mul_right_comm, ← Real.norm_eq_abs]
    exact le_trans (norm_mul_le_of_le huc hθ') (le_max_of_le_right (le_max_left _ _))
  · have e : ∀ u p q d r c : ℝ, (-(u * p) * q + d * (p - u * r)) * c =
        -(u * c * p * q) + d * c * (p - u * r) := fun u p q d r c ↦ by cas
    rw [e, ← Real.norm_eq_abs]
    refine le_trans (norm_add_le_of_le ?_ (norm_mul_le_of_le hθc
      (norm_sub_le_of_le hθ' (norm_mul_le_of_le hu hω'))))
      (le_max_of_le_right (le_max_right _ _))
    rw [norm_neg]
    exact norm_mul_le_of_le (norm_mul_le_of_le huc hθ') hω

/-- The functional `I` is continuous in time on `[0, T]` along a solution from admissible
data. -/
theorem continuousOn_moment (h : IsSolution L T ω θ) (hL : 0 < L) (hT : 0 < T)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) :
    ContinuousOn (fun t ↦ moment L (θ · t)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := h.exists_abs_integrand_le hL hT h₀
  have hθ := fun x ↦ h.contDiffOn_temperature.continuousOn.uncurry_left x (mem_univ x)
  simp only [moment]
  refine continuousOn_integral_of_norm_le (half_pos hL).le (fun t ht ↦ ?_)
    (fun t ht x hx ↦ (hC t ht x hx).1) fun x _ ↦ ?_
  · exact ((h.contDiff_temperature ht).continuous.sub continuous_const).continuousOn.mul
      (continuousOn_cot_half hL)
  · exact ((hθ x).sub (hθ 0)).mul continuousOn_const

/-- The functional `J` is continuous in time on `[0, T]` along a solution from admissible
data. -/
theorem continuousOn_mixedMoment (h : IsSolution L T ω θ) (hL : 0 < L) (hT : 0 < T)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) :
    ContinuousOn (fun t ↦ mixedMoment L (ω · t) (θ · t)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := h.exists_abs_integrand_le hL hT h₀
  have hθ := fun x ↦ h.contDiffOn_temperature.continuousOn.uncurry_left x (mem_univ x)
  have hω := fun x ↦ h.contDiffOn_vorticity.continuousOn.uncurry_left x (mem_univ x)
  simp only [mixedMoment]
  refine ContinuousOn.const_mul ?_ _
  refine continuousOn_integral_of_norm_le (half_pos hL).le (fun t ht ↦ ?_)
    (fun t ht x hx ↦ (hC t ht x hx).2.1) fun x _ ↦ ?_
  · exact (((h.contDiff_temperature ht).continuous.sub continuous_const).mul
      (h.contDiff_vorticity ht).continuous).continuousOn.mul (continuousOn_cot_half hL)
  · exact (((hθ x).sub (hθ 0)).mul (hω x)).mul continuousOn_const

/-- The functional `J` is nonnegative along a solution from admissible data. -/
theorem mixedMoment_nonneg (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ mixedMoment L (ω · t) (θ · t) :=
  (h.isAdmissible hL h₀ ht).mixedMoment_nonneg hL
    ((h.contDiff_temperature ht).of_le one_le_two).differentiable_one

/-- **The time derivative of `I`.** Along a solution from admissible data, for `0 < t < T`,
`I' = -∫₀^{L/2} u θ_x cot (π x / L) dx`, the first formula of the proof of Theorem 2.1. -/
theorem hasDerivAt_moment (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ moment L (θ · s))
      (-∫ x in (0 : ℝ)..(L / 2),
        logSinePotential L (ω · t) x * deriv (θ · t) x * cot (π * x / L)) t := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨C, hC⟩ := h.exists_abs_integrand_le hL (ht.1.trans ht.2) h₀
  simp only [moment]
  rw [← intervalIntegral.integral_neg]
  refine hasDerivAt_integral_of_norm_le (C := C) (half_pos hL).le (Ioo_mem_nhds ht.1 ht.2)
    (fun s hs ↦ ?_) (fun x hx ↦ ?_) ?_
    (fun s hs x hx ↦ (Real.norm_eq_abs _).trans_le (hC s (Ioo_subset_Icc_self hs) x hx).2.2.1)
    fun s hs x _ ↦ ?_
  · exact ((h.contDiff_temperature (Ioo_subset_Icc_self hs)).continuous.sub
      continuous_const).continuousOn.mul (continuousOn_cot_half hL)
  · exact (hC t ht' x hx).1
  · exact (((continuous_logSinePotential hL (h.contDiff_vorticity ht').continuous
      (h.periodic_vorticity t ht')).mul ((h.contDiff_temperature ht').continuous_deriv
      one_le_two)).continuousOn.mul (continuousOn_cot_half hL)).neg
  · exact ((h.hasDerivAt_temperature_sub hL h₀ x hs).mul_const _).congr_deriv (neg_mul _ _)

/-- **The inequality `I' ≥ J`** of the proof of Theorem 2.1, along a solution from admissible
data, for `0 < t < T`. -/
theorem mixedMoment_le_deriv_moment (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    mixedMoment L (ω · t) (θ · t) ≤ deriv (fun s ↦ moment L (θ · s)) t := by
  have ht' := Ioo_subset_Icc_self ht
  rw [(h.hasDerivAt_moment hL h₀ ht).deriv]
  exact (h.isAdmissible hL h₀ ht').mixedMoment_le hL (h.contDiff_vorticity ht')
    (h.periodic_vorticity t ht') ((h.contDiff_temperature ht').of_le one_le_two)

/-- **The time derivative of `J`.** Along a solution from admissible data, for `0 < t < T`,
`J' = (2 / π) ∫₀^{L/2} (-u θ_x ω + (θ - θ (0)) (θ_x - u ω_x)) cot (π x / L) dx`, from the
equations `θ_t = -u θ_x` and `ω_t = θ_x - u ω_x`. -/
theorem hasDerivAt_mixedMoment (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ mixedMoment L (ω · s) (θ · s))
      (2 / π * ∫ x in (0 : ℝ)..(L / 2),
        (-(logSinePotential L (ω · t) x * deriv (θ · t) x) * ω x t +
          (θ x t - θ 0 t) * (deriv (θ · t) x - logSinePotential L (ω · t) x * deriv (ω · t) x)) *
            cot (π * x / L)) t := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨C, hC⟩ := h.exists_abs_integrand_le hL (ht.1.trans ht.2) h₀
  have hcot := continuousOn_cot_half hL
  simp only [mixedMoment]
  refine HasDerivAt.const_mul (2 / π) ?_
  refine hasDerivAt_integral_of_norm_le (C := C) (half_pos hL).le (Ioo_mem_nhds ht.1 ht.2)
    (fun s hs ↦ ?_) (fun x hx ↦ ?_) ?_
    (fun s hs x hx ↦ (Real.norm_eq_abs _).trans_le (hC s (Ioo_subset_Icc_self hs) x hx).2.2.2)
    fun s hs x _ ↦ ?_
  · have hs' := Ioo_subset_Icc_self hs
    exact (((h.contDiff_temperature hs').continuous.sub continuous_const).mul
      (h.contDiff_vorticity hs').continuous).continuousOn.mul hcot
  · exact (hC t ht' x hx).2.1
  · have hω := (h.contDiff_vorticity ht').continuous
    have hθ := (h.contDiff_temperature ht').continuous
    have hθ' := (h.contDiff_temperature ht').continuous_deriv one_le_two
    have hu := continuous_logSinePotential hL hω (h.periodic_vorticity t ht')
    exact (((hu.mul hθ').neg.mul hω).add ((hθ.sub continuous_const).mul
      (hθ'.sub (hu.mul (h.contDiff_vorticity ht').continuous_deriv_one)))).continuousOn.mul hcot
  · exact ((h.hasDerivAt_temperature_sub hL h₀ x hs).fun_mul
      (h.hasDerivAt_vorticity x hs)).mul_const _

/-- The functional `J` is differentiable in time at `0 < t < T` along a solution from admissible
data. -/
theorem differentiableAt_mixedMoment (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    DifferentiableAt ℝ (fun s ↦ mixedMoment L (ω · s) (θ · s)) t :=
  (h.hasDerivAt_mixedMoment hL h₀ ht).differentiableAt

/-- **The inequality `J' ≥ (2 / L²) I²`** of the proof of Theorem 2.1, before (4.9), along a
solution from admissible data, for `0 < t < T`. -/
theorem le_deriv_mixedMoment (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    2 / L ^ 2 * moment L (θ · t) ^ 2 ≤ deriv (fun s ↦ mixedMoment L (ω · s) (θ · s)) t := by
  have ht' := Ioo_subset_Icc_self ht
  rw [(h.hasDerivAt_mixedMoment hL h₀ ht).deriv]
  exact (h.isAdmissible hL h₀ ht').two_div_sq_mul_moment_sq_le hL (h.contDiff_vorticity ht')
    (h.periodic_vorticity t ht') ((h.contDiff_temperature ht').of_le one_le_two)

end IsSolution

end HouLuo
