/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Families.ParameterIntegral
public import NavierStokes.Analysis.Smooth.Cutoffs
import PDE.Analysis.Calculus.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Descent of an even smooth curve through the square map

An even smooth curve `f : ℝ → E` factors as `f x = g (x²)` with `g X = f (√X)`. For `X > 0` the
derivative of `g` is the descent of the regularized radial derivative
`radialDerivative f x = ½ ∫₀¹ f'' (t x) dt`, which equals `f' x / (2x)` away from zero. It is
defined by the integral Hadamard formula, so no power series and no analyticity are needed, and it
is again smooth and even, so it can be iterated (`radialIterate`). A cutoff reduces the local
version, for an even smooth germ on `(-r, r)`, to the global one. The axis profiles and slow
coefficients use this descent to pass from functions of `r` to functions of `X = r²` (Sections 5.1
and 5.5). The parity of derivatives of even and odd curves comes from LeanPDE.

## Main definitions

* `radialDerivative`, `radialIterate`: the regularized radial derivative and its iterates.
* `descent`: the descended function `X ↦ f (√X)`.

## Main results

* `contDiff_radialDerivative`, `even_radialDerivative`: the radial derivative is smooth and even.
* `radialDerivative_identity`: it equals `f' x / (2x)` away from zero.
* `hasDerivAt_descent_pos`: the derivative of the descent for `X > 0`.
* `descent_square_local`: the local descent of an even germ.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.1, Step 3: an even smooth function of `ξ` is a smooth function of `X = ξ²`.
-/

public section

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace NavierStokes.EvenSmoothDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The segment average `x ↦ ∫₀¹ f (t x) dt`. -/
@[expose] noncomputable def average (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, f (t * x)

omit [CompleteSpace E] in
/-- Chain rule for the dilation `y ↦ f (t y)`: its `n`-th derivative is `tⁿ f⁽ⁿ⁾ (t x)`. -/
private theorem iteratedDeriv_scale {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x t : ℝ) :
    iteratedDeriv n (fun y ↦ f (t * y)) x = t ^ n • iteratedDeriv n f (t * x) :=
  congrFun (iteratedDeriv_comp_const_smul (hf.of_le (by simp)) t) x

omit [CompleteSpace E] in
/-- The `n`-th derivative of the dilation is jointly continuous in the point and the scale. -/
private theorem continuous_scaled_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ ↦ iteratedDeriv n (fun x ↦ f (z.2 * x)) z.1) := by
  simp_rw [iteratedDeriv_scale hf]
  exact (continuous_snd.pow n).smul
    ((hf.continuous_iteratedDeriv n (by simp)).comp
      (continuous_snd.mul continuous_fst))

omit [CompleteSpace E] in
/-- The average of a smooth curve is smooth. -/
private theorem contDiff_average {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (average f) := by
  change ContDiff ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, f (t * x))
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ContDiff ℝ ∞ (fun x ↦ f (t * x)) :=
    Filter.Eventually.of_forall fun t ↦ hf.comp (contDiff_const.mul contDiff_id)
  -- The dilations `x ↦ f (t x)`, `t ∈ (0, 1]`, have locally dominated derivatives of every order.
  have hdom : SmoothParameterIntegral.LocallyDominatedDeriv (fun x t ↦ f (t * x))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro n x
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn
      (continuous_scaled_jet hf n).continuousOn
    refine ⟨1, zero_lt_one, fun _ ↦ C, integrable_const C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht.1.le, ht.2⟩
  simpa only [average, intervalIntegral.integral_of_le zero_le_one] using
    SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv hs
      (fun n x ↦ ((continuous_scaled_jet hf n).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable) hdom

/-- Hadamard's formula: `x · average f' x = f x - f 0`. -/
private theorem average_deriv_identity {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    x • average (deriv f) x = f x - f 0 := by
  rw [average, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun _ _ ↦ (contDiff_infty_iff_deriv.mp hf).1 _)
    ((contDiff_infty_iff_deriv.mp hf).2.continuous.intervalIntegrable 0 x)

/-- The regularized radial derivative `½ average f''`, which equals `f' x / (2x)` for `x ≠ 0` when
`f` is even. -/
@[expose] noncomputable def radialDerivative (f : ℝ → E) (x : ℝ) : E :=
  (1 / 2 : ℝ) • average (iteratedDeriv 2 f) x

omit [CompleteSpace E] in
/-- The radial derivative of a smooth curve is smooth. -/
private theorem contDiff_radialDerivative {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialDerivative f) :=
  (contDiff_average
    (by simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv 2)).const_smul _

omit [CompleteSpace E] in
/-- The second derivative of an even function is even. -/
private theorem even_iteratedDeriv_two {f : ℝ → E} (he : Function.Even f) :
    Function.Even (iteratedDeriv 2 f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact PDE.Analysis.even_deriv_of_odd (PDE.Analysis.odd_deriv_of_even he)

omit [CompleteSpace E] in
/-- The average of an even function is even. -/
private theorem even_average {f : ℝ → E} (he : Function.Even f) : Function.Even (average f) := by
  intro x
  unfold average
  apply intervalIntegral.integral_congr
  intro t _
  change f (t * (-x)) = f (t * x)
  rw [mul_neg, he]

omit [CompleteSpace E] in
/-- The radial derivative of an even function is even. -/
theorem even_radialDerivative {f : ℝ → E} (he : Function.Even f) :
    Function.Even (radialDerivative f) := by
  intro x
  exact congrArg ((1 / 2 : ℝ) • ·) (even_average (even_iteratedDeriv_two he) x)

/-- For even smooth `f`, `2x · radialDerivative f x = f' x`. -/
theorem radialDerivative_identity {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) (x : ℝ) :
    (2 * x) • radialDerivative f x = deriv f x := by
  have h := average_deriv_identity (contDiff_infty_iff_deriv.mp hf).2 x
  have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [radialDerivative, smul_smul, show 2 * x * (1 / 2 : ℝ) = x by ring, htwo]
  have := HasUniqueDiv.of_isTorsionFree ℝ E
  simpa only [(PDE.Analysis.odd_deriv_of_even he).map_zero, sub_zero] using h

/-- The descended function `X ↦ f (√X)`. -/
@[expose] noncomputable def descent (f : ℝ → E) (X : ℝ) : E := f (Real.sqrt X)

/-- For `X > 0`, the derivative of `descent f` at `X` is the descent of the radial derivative. -/
theorem hasDerivAt_descent_pos {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (descent f) (descent (radialDerivative f) X) X := by
  have hd := ((contDiff_infty_iff_deriv.mp hf).1 (Real.sqrt X)).hasDerivAt.scomp X
    (Real.hasDerivAt_sqrt hX.ne')
  have hne : 2 * Real.sqrt X ≠ 0 := by positivity
  refine hd.congr_deriv ?_
  rw [descent, ← radialDerivative_identity hf he, smul_smul, one_div, inv_mul_cancel₀ hne, one_smul]

/-- The `n`-fold iterate of the radial derivative. -/
@[expose] noncomputable def radialIterate (f : ℝ → E) (n : ℕ) : ℝ → E :=
  (radialDerivative^[n]) f

omit [CompleteSpace E] in
/-- The zeroth radial iterate is `f`. -/
theorem radialIterate_zero (f : ℝ → E) : radialIterate f 0 = f := by rfl

omit [CompleteSpace E] in
/-- Radial iterates, peeled on the outside. -/
theorem radialIterate_succ (f : ℝ → E) (n : ℕ) :
    radialIterate f (n + 1) = radialDerivative (radialIterate f n) :=
  Function.iterate_succ_apply' radialDerivative n f

omit [CompleteSpace E] in
/-- Radial iterates of a smooth curve are smooth. -/
theorem contDiff_radialIterate {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (radialIterate f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [radialIterate_succ]; exact contDiff_radialDerivative ih

omit [CompleteSpace E] in
/-- Radial iterates of an even function are even. -/
theorem even_radialIterate {f : ℝ → E} (he : Function.Even f) (n : ℕ) :
    Function.Even (radialIterate f n) := by
  induction n with
  | zero => exact he
  | succ n ih => rw [radialIterate_succ]; exact even_radialDerivative ih

/-! The local theorem uses an explicit cutoff extension. This extension is
constructed here; the input is not assumed to have a global even extension. -/

/-- An even smooth cutoff equal to one near zero and vanishing for `|x| ≥ r`. -/
@[expose] noncomputable def evenCutoff (r x : ℝ) : ℝ :=
  SmoothCutoffs.scaledCutoff (2 / r) x * SmoothCutoffs.scaledCutoff (2 / r) (-x)

/-- The cutoff product `evenCutoff r · f`, a global smooth even extension of a germ on `(-r, r)`. -/
@[expose] noncomputable def localized (r : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  evenCutoff r x • f x

/-- The even cutoff is smooth. -/
theorem contDiff_evenCutoff (r : ℝ) : ContDiff ℝ ∞ (evenCutoff r) :=
  (SmoothCutoffs.scaledCutoff_contDiff (2 / r)).mul
    ((SmoothCutoffs.scaledCutoff_contDiff (2 / r)).comp contDiff_id.neg)

/-- The even cutoff is even. -/
theorem even_evenCutoff (r : ℝ) : Function.Even (evenCutoff r) := by
  intro x
  simp only [evenCutoff, neg_neg, mul_comm]

/-- The even cutoff equals one near zero. -/
theorem evenCutoff_eventually_one (r : ℝ) : evenCutoff r =ᶠ[𝓝 0] (fun _ ↦ 1) := by
  have hn : (fun x ↦ SmoothCutoffs.scaledCutoff (2 / r) (-x)) =ᶠ[𝓝 0] (fun _ ↦ 1) :=
    (SmoothCutoffs.scaledCutoff_eventually_one_at_zero (2 / r)).comp_tendsto
      (by simpa using (continuous_neg.tendsto (0 : ℝ)))
  filter_upwards [SmoothCutoffs.scaledCutoff_eventually_one_at_zero (2 / r), hn]
    with x hx hn
  simp only [evenCutoff, hx, hn, mul_one]

/-- For `|x| ≥ r > 0`, the rescaled point `(2 / r) x` has modulus greater than one. -/
private theorem one_lt_scaled_abs {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) :
    1 < |(2 / r) * x| := by
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) hr)]
  calc
    (1 : ℝ) < 2 := by norm_num
    _ = (2 / r) * r := by field_simp
    _ ≤ (2 / r) * |x| := mul_le_mul_of_nonneg_left hx (div_pos (by norm_num) hr).le

omit [CompleteSpace E] in
/-- The localized function vanishes near every `x` with `|x| ≥ r`. -/
theorem localized_eventually_zero {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) (f : ℝ → E) :
    localized r f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [SmoothCutoffs.scaledCutoff_eventually_zero (one_lt_scaled_abs hr hx)]
    with y hy
  simp only [localized, evenCutoff, hy, zero_mul, zero_smul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- For `f` even on `(-r, r)`, `descent f (x²) = f x` on that interval. -/
theorem descent_square_local {r : ℝ} {f : ℝ → E}
    (he : ∀ x ∈ Ioo (-r) r, f (-x) = f x) {x : ℝ} (hx : x ∈ Ioo (-r) r) :
    descent f (x ^ 2) = f x := by
  rw [descent, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, he x hx]

end NavierStokes.EvenSmoothDescent
