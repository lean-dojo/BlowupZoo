/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod
import CAS.ExactTactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import PDE.Analysis.Convolution.ExponentialWeight
import PDE.Analysis.Fourier.HilbertTransform.SpectralBridge
import PDE.Analysis.Integration.HalfLineInequality

/-!
# The quadratic form of Lemma 4.2 in logarithmic coordinates

In the variable `ξ = log tan (π x / L)` the representation (4.2) of the velocity of the Hou–Luo
model is a convolution on the line with the kernel `κ (r) = kernel (exp r)`, where `kernel` is
the kernel (4.3) of `HouLuo.Kernel`. The quadratic form `∫ w ω (u cot)_x dx` of Lemma 4.2 of
Choi, Hou, Kiselev, Luo, Šverák and Yao is then a negative multiple of

`∫ A (ξ) (∫ κ (r) B' (ξ + r) dr) dξ`,

with `A` and `B` built from the vorticity. This file proves that this integral is `≤ 0`.

The paper differentiates the kernel under an integral with a singularity like `1 / (x - y)` and
symmetrizes the double integral. Here the derivative stays on `B`, and the kernel is
differentiated only away from `r = 0`.

## Main results

* `HouLuo.hasDerivAt_integral_kernel_mul`: for `B` of class `C¹` with `|B|, |B'| ≤ C exp (-|ξ|)`,
  the function `ξ ↦ ∫ κ (r) B (ξ + r) dr` has the derivative `∫ κ (r) B' (ξ + r) dr`.
* `HouLuo.integral_mul_integral_kernel_mul_deriv_nonpos`: let `A` be measurable and `B` of class
  `C¹`, with `0 ≤ A, B ≤ C exp (-|ξ|)`, `|B'| ≤ C exp (-|ξ|)` and `A (ξ) B (η) ≤ A (η) B (ξ)` for
  `ξ ≤ η`. Then `∫ A (ξ) (∫ κ (r) B' (ξ + r) dr) dξ ≤ 0`.
* `HouLuo.integral_kernel_exp_mul_deriv_nonpos`: `∫ κ (r) c' (r) dr ≤ 0` for a differentiable
  `c ≥ 0` with `c, |c'| ≤ M exp (-|r| / 2)` and `c (r) ≤ c (-r)` for `r ≥ 0`.
* `HouLuo.integrable_kernel_exp_mul`: `κ g` is integrable when `|g (r)| ≤ C exp (-|r| / 2)`.

## How it works

By Fubini's theorem (`HouLuo.integral_mul_integral_kernel_exp_mul`) the double integral is
`∫ κ (r) c' (r) dr` for the correlation `c (r) = ∫ A (ξ) B (ξ + r) dξ`. The correlation is
nonnegative, decays with its derivative, and `c (r) ≤ c (-r)` for `r ≥ 0` by the hypothesis on
`A` and `B`. For such a `c` put `g (r) = κ (r) c (r) - κ (-r) c (-r)` on `(0, ∞)`. Then `g` tends
to `0` at both ends, because `κ` has only a logarithmic singularity at `0` and is bounded away
from it (`HouLuo.kernel_exp_le`, `HouLuo.kernel_exp_le_four`), and

`g' (r) - (κ (r) c' (r) + κ (-r) c' (-r)) = κ' (r) c (r) + κ' (-r) c (-r) ≥ 0`,

because `κ' (-r) ≥ 0` (`HouLuo.kernel_exp_sub_nonneg`) and
`κ' (r) + κ' (-r) = κ (r) + κ (-r) - 2 ≥ 0` (`HouLuo.kernel_exp_sub_add_nonneg`), which is the
inequality `HouLuo.two_mul_div_le_log` that the paper uses in the proof of Lemma 4.2. The
inequality form of the fundamental theorem of calculus on a half-line, LeanPDE's
`PDE.Analysis.integral_Ioi_le_sub_of_hasDerivAt_of_le`, gives `∫ κ c' ≤ 0`; it does not need the
integrability of `g'`.

## References

* K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák, and Y. Yao, "On the finite-time blowup of a
  one-dimensional model for the three-dimensional axisymmetric Euler equations", *Comm. Pure
  Appl. Math.* 70 (2017), no. 11, 2218-2243; numbering of arXiv:1407.4776v2, Lemma 4.1, Lemma 4.2
  and its proof, (4.2), (4.3) and (4.5). <https://doi.org/10.1002/cpa.21697>
  <https://arxiv.org/abs/1407.4776v2>
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Real Topology
open PDE.Analysis (integral_Ioi_le_sub_of_hasDerivAt_of_le)

namespace HouLuo

/-! ### Weighted translates under the integral -/

private theorem abs_le_abs_add_add_abs (ξ r : ℝ) : |r| ≤ |ξ + r| + |ξ| := by
  have h := abs_sub (ξ + r) ξ
  rwa [add_sub_cancel_left] at h

private theorem exp_neg_abs_mul_exp_neg_abs_add_le (ξ r : ℝ) :
    exp (-|ξ|) * exp (-|ξ + r|) ≤ exp (-|r| / 2) * exp (-|ξ| / 2) := by
  rw [← exp_add, ← exp_add, exp_le_exp]
  cas using [abs_le_abs_add_add_abs ξ r, abs_nonneg (ξ + r)]

/-- `exp (-|r| / 2)` is integrable on the line, by `PDE.Analysis.integrable_hilbertAbelWeight`. -/
private theorem integrable_exp_neg_abs_div_two : Integrable fun r : ℝ ↦ exp (-|r| / 2) :=
  (PDE.Analysis.integrable_hilbertAbelWeight (a := 1 / 2) (by cas)).congr
    (Eventually.of_forall fun r ↦ congrArg exp (by cas))

/-- Differentiation under the integral of a weighted translate. Let `w` be a weight with
`w (t) exp (-|t| / 2)` integrable and `B` of class `C¹` with `|B|, |B'| ≤ C exp (-|x|)`. Then
`x ↦ ∫ w (t) B (x + t) dt` has the derivative `∫ w (t) B' (x + t) dt`. This is the case `a = 1`,
`b = 1 / 2` of LeanPDE's `PDE.Analysis.hasDerivAt_integral_mul_comp_add`. -/
private theorem hasDerivAt_integral_mul_comp_add {w B : ℝ → ℝ} {C : ℝ}
    (hw : Integrable fun t ↦ w t * exp (-|t| / 2)) (hB : ContDiff ℝ 1 B)
    (hBC : ∀ x, |B x| ≤ C * exp (-|x|)) (hB' : ∀ x, |deriv B x| ≤ C * exp (-|x|)) (x : ℝ) :
    HasDerivAt (fun x ↦ ∫ t, w t * B (x + t)) (∫ t, w t * deriv B (x + t)) x :=
  PDE.Analysis.hasDerivAt_integral_mul_comp_add (a := 1) (b := 1 / 2) (by cas) (by cas)
    (hw.congr (Eventually.of_forall fun t ↦ by
      change w t * exp (-|t| / 2) = w t * exp (-(1 / 2) * |t|)
      rw [show -|t| / 2 = -(1 / 2) * |t| by cas]))
    hB (fun x ↦ by simpa using hBC x) (fun x ↦ by simpa using hB' x) x

/-! ### The kernel in logarithmic coordinates -/

/-- The kernel in logarithmic coordinates, `r ↦ kernel (exp r)`, is measurable. -/
theorem measurable_kernel_exp : Measurable fun r : ℝ ↦ kernel (exp r) :=
  measurable_kernel.comp measurable_exp

/-- `κ (r) ≤ κ (|r|)` for the kernel `κ (r) = kernel (exp r)` in logarithmic coordinates. -/
theorem kernel_exp_le_abs (r : ℝ) : kernel (exp r) ≤ kernel (exp |r|) := by
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h]
  · have e : exp r = (exp |r|)⁻¹ := by rw [abs_of_neg h, ← exp_neg, neg_neg]
    rw [e, kernel_inv]
    exact div_le_self (kernel_nonneg (exp_pos _).le) (one_le_pow₀ (one_le_exp (abs_nonneg r)))

/-- Away from `r = 0` the kernel in logarithmic coordinates is bounded: `κ (r) ≤ 4` for
`|r| ≥ 1`. -/
theorem kernel_exp_le_four {r : ℝ} (hr : 1 ≤ |r|) : kernel (exp r) ≤ 4 := by
  have h2 : 2 ≤ exp |r| := by cas using [add_one_le_exp |r|]
  refine (kernel_exp_le_abs r).trans ((kernel_le (by cas)).trans ?_)
  rw [div_le_iff₀ (by cas)]
  cas

/-- The kernel in logarithmic coordinates has at most a logarithmic singularity at `r = 0`:
`κ (r) ≤ 9 + 3 |log |r||`. -/
theorem kernel_exp_le (r : ℝ) : kernel (exp r) ≤ 9 + 3 * |log r| := by
  rcases le_or_gt 1 |r| with h | h
  · cas using [kernel_exp_le_four h, abs_nonneg (log r)]
  rcases eq_or_ne r 0 with rfl | h0
  · rw [exp_zero, kernel_one]
    positivity
  have ht : 0 < |r| := abs_pos.mpr h0
  refine (kernel_exp_le_abs r).trans ?_
  rw [← log_abs r]
  have hs1 : 1 < exp |r| := one_lt_exp_iff.mpr ht
  have hs3 : exp |r| ≤ 3 := (exp_le_exp.mpr h.le).trans exp_one_lt_three.le
  have hts : |r| ≤ exp |r| - 1 := by cas using [add_one_le_exp |r|]
  have hq : 0 < (exp |r| + 1) / (exp |r| - 1) := div_pos (by cas) (by cas)
  have hlog : log ((exp |r| + 1) / (exp |r| - 1)) ≤ 3 - log |r| := by
    have h4 : (exp |r| + 1) / (exp |r| - 1) ≤ 4 / |r| :=
      div_le_div₀ (by cas) (by cas) ht hts
    have h5 := log_le_log hq h4
    rw [log_div (by cas) ht.ne'] at h5
    cas using [log_le_sub_one_of_pos (by cas : (0 : ℝ) < 4)]
  have hl : log |r| ≤ 0 := log_nonpos ht.le h.le
  rw [kernel, abs_of_pos hq, abs_of_nonpos hl]
  calc exp |r| * log ((exp |r| + 1) / (exp |r| - 1)) ≤ exp |r| * (3 - log |r|) :=
        mul_le_mul_of_nonneg_left hlog (exp_pos _).le
    _ ≤ 3 * (3 - log |r|) := mul_le_mul_of_nonneg_right hs3 (by cas)
    _ = 9 + 3 * -log |r| := by cas

/-- The kernel in logarithmic coordinates is integrable against `exp (-|r| / 2)`. -/
theorem integrable_kernel_exp_mul_exp :
    Integrable fun r : ℝ ↦ kernel (exp r) * exp (-|r| / 2) := by
  have hlog : Integrable ((Ioc (-1 : ℝ) 1).indicator fun r ↦ |log r|) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).abs.1
  refine ((integrable_exp_neg_abs_div_two.const_mul 9).add (hlog.const_mul 3)).mono'
    (measurable_kernel_exp.aestronglyMeasurable.mul
      integrable_exp_neg_abs_div_two.aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ?_)
  have hk : 0 ≤ kernel (exp r) := kernel_nonneg (exp_pos r).le
  have he : exp (-|r| / 2) ≤ 1 := exp_le_one_iff.mpr (by cas using [abs_nonneg r])
  rw [Real.norm_of_nonneg (mul_nonneg hk (exp_pos _).le)]
  change kernel (exp r) * exp (-|r| / 2) ≤
    9 * exp (-|r| / 2) + 3 * (Ioc (-1 : ℝ) 1).indicator (fun r ↦ |log r|) r
  rcases le_or_gt 1 |r| with h1 | h1
  · have hi : 0 ≤ (Ioc (-1 : ℝ) 1).indicator (fun r ↦ |log r|) r :=
      indicator_nonneg (fun x _ ↦ abs_nonneg (log x)) r
    cas using [mul_nonneg (sub_nonneg.mpr (kernel_exp_le_four h1)) (exp_pos (-|r| / 2)).le,
      exp_pos (-|r| / 2)]
  · have hmem : r ∈ Ioc (-1 : ℝ) 1 := ⟨(abs_lt.mp h1).1, (abs_lt.mp h1).2.le⟩
    rw [indicator_of_mem hmem]
    cas using [mul_nonneg (sub_nonneg.mpr (kernel_exp_le r)) (exp_pos (-|r| / 2)).le,
      mul_nonneg (abs_nonneg (log r)) (sub_nonneg.mpr he)]

/-- For an almost everywhere strongly measurable `g` with `|g (r)| ≤ C exp (-|r| / 2)`, the
product `κ (r) g (r)` with the kernel in logarithmic coordinates is integrable. -/
theorem integrable_kernel_exp_mul {g : ℝ → ℝ} {C : ℝ} (hg : AEStronglyMeasurable g volume)
    (hgC : ∀ r, |g r| ≤ C * exp (-|r| / 2)) : Integrable fun r ↦ kernel (exp r) * g r := by
  refine (integrable_kernel_exp_mul_exp.const_mul C).mono'
    (measurable_kernel_exp.aestronglyMeasurable.mul hg) (Eventually.of_forall fun r ↦ ?_)
  have hk : 0 ≤ kernel (exp r) := kernel_nonneg (exp_pos r).le
  rw [norm_mul, Real.norm_of_nonneg hk, Real.norm_eq_abs]
  calc kernel (exp r) * |g r| ≤ kernel (exp r) * (C * exp (-|r| / 2)) :=
        mul_le_mul_of_nonneg_left (hgC r) hk
    _ = C * (kernel (exp r) * exp (-|r| / 2)) := by cas

/-- `r κ (r) → 0` as `r → 0⁺`. -/
theorem tendsto_mul_kernel_exp : Tendsto (fun r ↦ r * kernel (exp r)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun r : ℝ ↦ 9 * r + 3 * |r * log r| := by fun_prop
  refine squeeze_zero' ?_ ?_ ((hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (le_of_lt hr) (kernel_nonneg (exp_pos r).le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    calc r * kernel (exp r) ≤ r * (9 + 3 * |log r|) :=
          mul_le_mul_of_nonneg_left (kernel_exp_le r) hr0.le
      _ = 9 * r + 3 * |r * log r| := by
          rw [abs_mul, abs_of_pos hr0]
          cas

/-- For `r ≠ 0` the kernel `κ (r) = kernel (exp r)` in logarithmic coordinates has the
derivative `κ (r) - 2 (exp r)² / ((exp r)² - 1)`. -/
theorem hasDerivAt_kernel_exp {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r ↦ kernel (exp r))
      (kernel (exp r) - 2 * exp r ^ 2 / (exp r ^ 2 - 1)) r := by
  have h1 : exp r ≠ 1 := fun h ↦ hr ((exp_eq_one_iff r).mp h)
  have h2 : exp r ≠ -1 := (lt_trans (by cas) (exp_pos r)).ne'
  refine ((hasDerivAt_kernel h1 h2).comp r (hasDerivAt_exp r)).congr_deriv ?_
  rw [kernel]
  cas

/-- For `r < 0` the derivative of the kernel in logarithmic coordinates, given by
`HouLuo.hasDerivAt_kernel_exp`, is nonnegative. -/
theorem kernel_exp_sub_nonneg {r : ℝ} (hr : r < 0) :
    0 ≤ kernel (exp r) - 2 * exp r ^ 2 / (exp r ^ 2 - 1) := by
  have h2 : exp r ^ 2 - 1 ≤ 0 :=
    sub_nonpos.mpr (pow_le_one₀ (exp_pos r).le (exp_lt_one_iff.mpr hr).le)
  have h3 : 2 * exp r ^ 2 / (exp r ^ 2 - 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) h2
  cas using [kernel_nonneg (exp_pos r).le]

/-- For `r > 0` the derivatives of the kernel in logarithmic coordinates at `r` and at `-r`,
given by `HouLuo.hasDerivAt_kernel_exp`, have a nonnegative sum. -/
theorem kernel_exp_sub_add_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ kernel (exp r) - 2 * exp r ^ 2 / (exp r ^ 2 - 1) +
      (kernel (exp (-r)) - 2 * exp (-r) ^ 2 / (exp (-r) ^ 2 - 1)) := by
  have hx : 1 < exp r := one_lt_exp_iff.mpr hr
  have h := two_le_kernel_add_kernel_inv (exp_pos r) hx.ne'
  have e : ∀ x : ℝ, 1 < x → 2 * x ^ 2 / (x ^ 2 - 1) + 2 * x⁻¹ ^ 2 / (x⁻¹ ^ 2 - 1) = 2 := by
    intro x h1
    have hd : x ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ h1 two_ne_zero)).ne'
    have h3 : x⁻¹ ^ 2 - 1 ≠ 0 := (sub_neg.mpr (pow_lt_one₀
      (inv_nonneg.mpr (zero_le_one.trans h1.le)) (inv_lt_one_of_one_lt₀ h1) two_ne_zero)).ne
    cas using [(zero_lt_one.trans h1).ne', hd, h3]
  rw [exp_neg]
  cas using [e (exp r) hx]

/-! ### Correlations of two decaying functions -/

private theorem abs_mul_comp_add_le {A g : ℝ → ℝ} {C : ℝ} (hA : ∀ ξ, |A ξ| ≤ C * exp (-|ξ|))
    (hg : ∀ ξ, |g ξ| ≤ C * exp (-|ξ|)) (ξ r : ℝ) :
    |A ξ * g (ξ + r)| ≤ C ^ 2 * (exp (-|r| / 2) * exp (-|ξ| / 2)) := by
  rw [abs_mul]
  calc |A ξ| * |g (ξ + r)| ≤ C * exp (-|ξ|) * (C * exp (-|ξ + r|)) :=
        mul_le_mul (hA ξ) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hA ξ))
    _ = C ^ 2 * (exp (-|ξ|) * exp (-|ξ + r|)) := by cas
    _ ≤ C ^ 2 * (exp (-|r| / 2) * exp (-|ξ| / 2)) :=
        mul_le_mul_of_nonneg_left (exp_neg_abs_mul_exp_neg_abs_add_le ξ r) (sq_nonneg C)

/-- For measurable `A` and `g` with `|A|, |g| ≤ C exp (-|ξ|)`, the product `A (ξ) g (ξ + r)` is
integrable in `ξ`. -/
theorem integrable_mul_comp_add {A g : ℝ → ℝ} {C : ℝ} (hAm : Measurable A)
    (hA : ∀ ξ, |A ξ| ≤ C * exp (-|ξ|)) (hgm : Measurable g) (hg : ∀ ξ, |g ξ| ≤ C * exp (-|ξ|))
    (r : ℝ) : Integrable fun ξ ↦ A ξ * g (ξ + r) := by
  refine (integrable_exp_neg_abs_div_two.const_mul (C ^ 2 * exp (-|r| / 2))).mono'
    (hAm.mul (hgm.comp (measurable_add_const r))).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc]
  exact abs_mul_comp_add_le hA hg ξ r

/-- For `A` and `g` with `|A|, |g| ≤ C exp (-|ξ|)`, the correlation `∫ A (ξ) g (ξ + r) dξ` is
at most `C² (∫ exp (-|ξ| / 2) dξ) exp (-|r| / 2)` in absolute value. -/
theorem abs_integral_mul_comp_add_le {A g : ℝ → ℝ} {C : ℝ} (hA : ∀ ξ, |A ξ| ≤ C * exp (-|ξ|))
    (hg : ∀ ξ, |g ξ| ≤ C * exp (-|ξ|)) (r : ℝ) :
    |∫ ξ, A ξ * g (ξ + r)| ≤ C ^ 2 * (∫ ξ, exp (-|ξ| / 2)) * exp (-|r| / 2) := by
  have h : ‖∫ ξ, A ξ * g (ξ + r)‖ ≤ ∫ ξ, C ^ 2 * exp (-|r| / 2) * exp (-|ξ| / 2) := by
    refine norm_integral_le_of_norm_le (integrable_exp_neg_abs_div_two.const_mul _)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, mul_assoc]
    exact abs_mul_comp_add_le hA hg ξ r
  rw [integral_const_mul, Real.norm_eq_abs] at h
  exact h.trans (le_of_eq (by cas))

/-- For measurable `A` and `g` with `|A|, |g| ≤ C exp (-|ξ|)`, the function
`(ξ, r) ↦ A (ξ) κ (r) g (ξ + r)` is integrable on the plane. -/
theorem integrable_prod_mul_kernel_exp_mul {A g : ℝ → ℝ} {C : ℝ} (hAm : Measurable A)
    (hA : ∀ ξ, |A ξ| ≤ C * exp (-|ξ|)) (hgm : Measurable g) (hg : ∀ ξ, |g ξ| ≤ C * exp (-|ξ|)) :
    Integrable (fun p : ℝ × ℝ ↦ A p.1 * (kernel (exp p.2) * g (p.1 + p.2)))
      (volume.prod volume) := by
  refine ((integrable_exp_neg_abs_div_two.const_mul (C ^ 2)).mul_prod
    integrable_kernel_exp_mul_exp).mono'
    ((hAm.comp measurable_fst).mul ((measurable_kernel_exp.comp measurable_snd).mul
      (hgm.comp (measurable_fst.add measurable_snd)))).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have hk : 0 ≤ kernel (exp p.2) := kernel_nonneg (exp_pos _).le
  change ‖A p.1 * (kernel (exp p.2) * g (p.1 + p.2))‖ ≤
    C ^ 2 * exp (-|p.1| / 2) * (kernel (exp p.2) * exp (-|p.2| / 2))
  rw [Real.norm_eq_abs, mul_left_comm, abs_mul, abs_of_nonneg hk]
  calc kernel (exp p.2) * |A p.1 * g (p.1 + p.2)|
      ≤ kernel (exp p.2) * (C ^ 2 * (exp (-|p.2| / 2) * exp (-|p.1| / 2))) :=
        mul_le_mul_of_nonneg_left (abs_mul_comp_add_le hA hg p.1 p.2) hk
    _ = C ^ 2 * exp (-|p.1| / 2) * (kernel (exp p.2) * exp (-|p.2| / 2)) := by cas

/-- Fubini's theorem for the double integral: for measurable `A` and `g` with
`|A|, |g| ≤ C exp (-|ξ|)`,
`∫ A (ξ) (∫ κ (r) g (ξ + r) dr) dξ = ∫ κ (r) (∫ A (ξ) g (ξ + r) dξ) dr`. -/
theorem integral_mul_integral_kernel_exp_mul {A g : ℝ → ℝ} {C : ℝ} (hAm : Measurable A)
    (hA : ∀ ξ, |A ξ| ≤ C * exp (-|ξ|)) (hgm : Measurable g) (hg : ∀ ξ, |g ξ| ≤ C * exp (-|ξ|)) :
    ∫ ξ, A ξ * ∫ r, kernel (exp r) * g (ξ + r) =
      ∫ r, kernel (exp r) * ∫ ξ, A ξ * g (ξ + r) := by
  have hF : Integrable (Function.uncurry fun ξ r ↦ A ξ * (kernel (exp r) * g (ξ + r)))
      (volume.prod volume) := integrable_prod_mul_kernel_exp_mul hAm hA hgm hg
  calc ∫ ξ, A ξ * ∫ r, kernel (exp r) * g (ξ + r)
      = ∫ ξ, ∫ r, A ξ * (kernel (exp r) * g (ξ + r)) :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ (integral_const_mul _ _).symm)
    _ = ∫ r, ∫ ξ, A ξ * (kernel (exp r) * g (ξ + r)) := integral_integral_swap hF
    _ = ∫ r, kernel (exp r) * ∫ ξ, A ξ * g (ξ + r) := by
        refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        change ∫ ξ, A ξ * (kernel (exp r) * g (ξ + r)) =
          kernel (exp r) * ∫ ξ, A ξ * g (ξ + r)
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_left_comm _ _ _)

/-! ### The derivative of the convolution with the kernel -/

/-- For `B` of class `C¹` with `|B|, |B'| ≤ C exp (-|ξ|)`, the convolution
`ξ ↦ ∫ κ (r) B (ξ + r) dr` with the kernel in logarithmic coordinates has the derivative
`∫ κ (r) B' (ξ + r) dr`. -/
theorem hasDerivAt_integral_kernel_mul {B : ℝ → ℝ} {C : ℝ} (hB : ContDiff ℝ 1 B)
    (hBC : ∀ ξ, |B ξ| ≤ C * exp (-|ξ|)) (hB' : ∀ ξ, |deriv B ξ| ≤ C * exp (-|ξ|)) (ξ : ℝ) :
    HasDerivAt (fun ξ ↦ ∫ r, kernel (exp r) * B (ξ + r))
      (∫ r, kernel (exp r) * deriv B (ξ + r)) ξ :=
  hasDerivAt_integral_mul_comp_add integrable_kernel_exp_mul_exp hB hBC hB' ξ

/-! ### The one-dimensional inequality -/

private theorem tendsto_kernel_exp_mul_sub_nhdsGT {c c' : ℝ → ℝ} {M : ℝ}
    (hc : ∀ r, HasDerivAt c (c' r) r) (hc0 : ∀ r, 0 ≤ c r) (hcM : ∀ r, c r ≤ M)
    (hc'M : ∀ r, |c' r| ≤ M) :
    Tendsto (fun r ↦ kernel (exp r) * c r - kernel (exp (-r)) * c (-r)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun r ↦ 4 * M * (r * kernel (exp r))) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_mul_kernel_exp.const_mul (4 * M)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0 : ℝ) < r := hr
  have hk : 0 ≤ kernel (exp r) := kernel_nonneg (exp_pos r).le
  have hx : exp (-(r + r)) = (exp r ^ 2)⁻¹ := by rw [exp_neg, exp_add, sq]
  have h1 : 1 - 2 * r ≤ (exp r ^ 2)⁻¹ := by
    rw [← hx]
    cas using [add_one_le_exp (-(r + r))]
  have h2 : (exp r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_exp hr0.le))
  have hD : |c r - c (-r)| ≤ M * |r - -r| :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hc x).hasDerivWithinAt) (fun x _ ↦ hc'M x) (mem_univ _) (mem_univ _)
  have hD' : |c r - c (-r)| ≤ 2 * M * r := by
    have e : |r - -r| = 2 * r := by
      rw [sub_neg_eq_add, abs_of_pos (by cas)]
      cas
    rw [e] at hD
    cas
  have hE : |(1 - (exp r ^ 2)⁻¹) * c (-r)| ≤ 2 * r * M := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (hc0 _)]
    exact mul_le_mul (by cas) (hcM _) (hc0 _) (by cas)
  have hsum : |c r - (exp r ^ 2)⁻¹ * c (-r)| ≤ 4 * M * r := by
    have e : c r - (exp r ^ 2)⁻¹ * c (-r) = c r - c (-r) + (1 - (exp r ^ 2)⁻¹) * c (-r) := by
      cas
    rw [e]
    exact (abs_add_le _ _).trans (by cas)
  have hg : kernel (exp r) * c r - kernel (exp (-r)) * c (-r) =
      kernel (exp r) * (c r - (exp r ^ 2)⁻¹ * c (-r)) := by
    rw [exp_neg, kernel_inv]
    cas
  rw [hg, norm_mul, Real.norm_of_nonneg hk, Real.norm_eq_abs]
  calc kernel (exp r) * |c r - (exp r ^ 2)⁻¹ * c (-r)| ≤ kernel (exp r) * (4 * M * r) :=
        mul_le_mul_of_nonneg_left hsum hk
    _ = 4 * M * (r * kernel (exp r)) := by cas

private theorem tendsto_kernel_exp_mul_sub_atTop {c : ℝ → ℝ} {M : ℝ} (hc0 : ∀ r, 0 ≤ c r)
    (hcM : ∀ r, c r ≤ M * exp (-|r| / 2)) :
    Tendsto (fun r ↦ kernel (exp r) * c r - kernel (exp (-r)) * c (-r)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ 8 * M * exp (-r / 2)) atTop (𝓝 0) := by
    have h := (tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const (by cas : (0 : ℝ) < 2))).const_mul (8 * M)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hk1 : kernel (exp r) ≤ 4 := kernel_exp_le_four (hr.trans (le_abs_self r))
  have hk2 : kernel (exp (-r)) ≤ 4 :=
    kernel_exp_le_four (by rw [abs_neg]; exact hr.trans (le_abs_self r))
  have hc1 : c r ≤ M * exp (-r / 2) := by
    have h := hcM r
    rwa [abs_of_nonneg hr0] at h
  have hc2 : c (-r) ≤ M * exp (-r / 2) := by
    have h := hcM (-r)
    rwa [abs_neg, abs_of_nonneg hr0] at h
  have hA : 0 ≤ kernel (exp r) * c r := mul_nonneg (kernel_nonneg (exp_pos r).le) (hc0 r)
  have hB : 0 ≤ kernel (exp (-r)) * c (-r) :=
    mul_nonneg (kernel_nonneg (exp_pos _).le) (hc0 _)
  have hA' : kernel (exp r) * c r ≤ 4 * (M * exp (-r / 2)) :=
    mul_le_mul hk1 hc1 (hc0 r) (by cas)
  have hB' : kernel (exp (-r)) * c (-r) ≤ 4 * (M * exp (-r / 2)) :=
    mul_le_mul hk2 hc2 (hc0 _) (by cas)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> cas

/-- **The one-dimensional inequality.** Let `c ≥ 0` be differentiable with derivative `c'`,
`c (r) ≤ M exp (-|r| / 2)`, `|c' (r)| ≤ M exp (-|r| / 2)`, and `c (r) ≤ c (-r)` for `r ≥ 0`. Then
`∫ κ (r) c' (r) dr ≤ 0` for the kernel `κ (r) = kernel (exp r)` in logarithmic coordinates. -/
theorem integral_kernel_exp_mul_deriv_nonpos {c c' : ℝ → ℝ} {M : ℝ}
    (hc : ∀ r, HasDerivAt c (c' r) r) (hc0 : ∀ r, 0 ≤ c r)
    (hcM : ∀ r, c r ≤ M * exp (-|r| / 2)) (hc'M : ∀ r, |c' r| ≤ M * exp (-|r| / 2))
    (hsymm : ∀ r, 0 ≤ r → c r ≤ c (-r)) :
    ∫ r, kernel (exp r) * c' r ≤ 0 := by
  have hM : 0 ≤ M := by simpa using (hc0 0).trans (hcM 0)
  have hle : ∀ r : ℝ, M * exp (-|r| / 2) ≤ M := fun r ↦
    mul_le_of_le_one_right hM (exp_le_one_iff.mpr (by cas using [abs_nonneg r]))
  have hc'm : AEStronglyMeasurable c' volume := by
    rw [show c' = deriv c from funext fun r ↦ (hc r).deriv.symm]
    exact (measurable_deriv c).aestronglyMeasurable
  have hI : Integrable fun r ↦ kernel (exp r) * c' r := integrable_kernel_exp_mul hc'm hc'M
  have hφ : IntegrableOn (fun r ↦ kernel (exp r) * c' r + kernel (exp (-r)) * c' (-r))
      (Ioi 0) := (hI.add hI.comp_neg).integrableOn
  have hsplit : ∫ r, kernel (exp r) * c' r =
      ∫ r in Ioi 0, (kernel (exp r) * c' r + kernel (exp (-r)) * c' (-r)) := by
    have h := integral_comp_neg_Ioi 0 fun r ↦ kernel (exp r) * c' r
    rw [neg_zero] at h
    rw [integral_add hI.integrableOn hI.comp_neg.integrableOn, h, ← compl_Ioi,
      integral_add_compl measurableSet_Ioi hI]
  have hg : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt
      (fun r ↦ kernel (exp r) * c r - kernel (exp (-r)) * c (-r))
      ((kernel (exp r) - 2 * exp r ^ 2 / (exp r ^ 2 - 1)) * c r + kernel (exp r) * c' r +
        ((kernel (exp (-r)) - 2 * exp (-r) ^ 2 / (exp (-r) ^ 2 - 1)) * c (-r) +
          kernel (exp (-r)) * c' (-r))) r := by
    intro r hr
    have hr0 : r ≠ 0 := (show (0 : ℝ) < r from hr).ne'
    exact (((hasDerivAt_kernel_exp hr0).fun_mul (hc r)).fun_sub
      (((hasDerivAt_kernel_exp (neg_ne_zero.mpr hr0)).fun_mul (hc (-r))).comp r
        (hasDerivAt_neg r))).congr_deriv (by cas)
  have hφg : ∀ r ∈ Ioi (0 : ℝ), kernel (exp r) * c' r + kernel (exp (-r)) * c' (-r) ≤
      (kernel (exp r) - 2 * exp r ^ 2 / (exp r ^ 2 - 1)) * c r + kernel (exp r) * c' r +
        ((kernel (exp (-r)) - 2 * exp (-r) ^ 2 / (exp (-r) ^ 2 - 1)) * c (-r) +
          kernel (exp (-r)) * c' (-r)) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have h1 := kernel_exp_sub_nonneg (neg_lt_zero.mpr hr0)
    have h2 := kernel_exp_sub_add_nonneg hr0
    cas using [h1, h2, hc0 r, hsymm r hr0.le]
  have key := integral_Ioi_le_sub_of_hasDerivAt_of_le hg hφ hφg
    (tendsto_kernel_exp_mul_sub_nhdsGT hc hc0 (fun r ↦ (hcM r).trans (hle r))
      fun r ↦ (hc'M r).trans (hle r))
    (tendsto_kernel_exp_mul_sub_atTop hc0 hcM)
  rw [sub_zero] at key
  rw [hsplit]
  exact key

/-! ### The quadratic form -/

/-- **The sign of the quadratic form of Lemma 4.2 in logarithmic coordinates.** Let `A` be
measurable and `B` of class `C¹`, with `0 ≤ A, B ≤ C exp (-|ξ|)` and `|B'| ≤ C exp (-|ξ|)`, and
let `A (ξ) B (η) ≤ A (η) B (ξ)` for `ξ ≤ η`. Then `∫ A (ξ) (∫ κ (r) B' (ξ + r) dr) dξ ≤ 0` for
the kernel `κ (r) = kernel (exp r)` in logarithmic coordinates. -/
theorem integral_mul_integral_kernel_mul_deriv_nonpos {A B : ℝ → ℝ} {C : ℝ}
    (hA : Measurable A) (hA0 : ∀ ξ, 0 ≤ A ξ) (hAC : ∀ ξ, A ξ ≤ C * exp (-|ξ|))
    (hB : ContDiff ℝ 1 B) (hB0 : ∀ ξ, 0 ≤ B ξ) (hBC : ∀ ξ, B ξ ≤ C * exp (-|ξ|))
    (hB' : ∀ ξ, |deriv B ξ| ≤ C * exp (-|ξ|))
    (hAB : ∀ ξ η, ξ ≤ η → A ξ * B η ≤ A η * B ξ) :
    ∫ ξ, A ξ * ∫ r, kernel (exp r) * deriv B (ξ + r) ≤ 0 := by
  have hAa : ∀ ξ, |A ξ| ≤ C * exp (-|ξ|) := fun ξ ↦ by
    rw [abs_of_nonneg (hA0 ξ)]
    exact hAC ξ
  have hBa : ∀ ξ, |B ξ| ≤ C * exp (-|ξ|) := fun ξ ↦ by
    rw [abs_of_nonneg (hB0 ξ)]
    exact hBC ξ
  have hBm : Measurable B := hB.continuous.measurable
  have hC : 0 ≤ C := by simpa using (hA0 0).trans (hAC 0)
  have hAi : Integrable fun t ↦ A t * exp (-|t| / 2) :=
    integrable_exp_neg_abs_div_two.bdd_mul (c := C) hA.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (hAa t).trans
        (mul_le_of_le_one_right hC (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t)))))
  have hcd : ∀ r, HasDerivAt (fun r ↦ ∫ ξ, A ξ * B (ξ + r))
      (∫ ξ, A ξ * deriv B (ξ + r)) r := by
    intro r
    have h := hasDerivAt_integral_mul_comp_add hAi hB hBa hB' r
    have e1 : (fun r ↦ ∫ ξ, A ξ * B (ξ + r)) = fun x ↦ ∫ t, A t * B (x + t) :=
      funext fun x ↦ integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [add_comm])
    have e2 : ∫ ξ, A ξ * deriv B (ξ + r) = ∫ t, A t * deriv B (r + t) :=
      integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [add_comm])
    rw [e1, e2]
    exact h
  have hc0 : ∀ r, 0 ≤ ∫ ξ, A ξ * B (ξ + r) := fun r ↦
    integral_nonneg fun ξ ↦ mul_nonneg (hA0 ξ) (hB0 _)
  have hcM : ∀ r, ∫ ξ, A ξ * B (ξ + r) ≤
      C ^ 2 * (∫ ξ, exp (-|ξ| / 2)) * exp (-|r| / 2) := fun r ↦
    (le_abs_self _).trans (abs_integral_mul_comp_add_le hAa hBa r)
  have hc'M : ∀ r, |∫ ξ, A ξ * deriv B (ξ + r)| ≤
      C ^ 2 * (∫ ξ, exp (-|ξ| / 2)) * exp (-|r| / 2) := fun r ↦
    abs_integral_mul_comp_add_le hAa hB' r
  have hsymm : ∀ r, 0 ≤ r → ∫ ξ, A ξ * B (ξ + r) ≤ ∫ ξ, A ξ * B (ξ + -r) := by
    intro r hr
    have e : ∫ ξ, A ξ * B (ξ + -r) = ∫ ξ, A (ξ + r) * B ξ := by
      have h := integral_add_right_eq_self (μ := volume) (fun ξ ↦ A ξ * B (ξ + -r)) r
      simp only [add_neg_cancel_right] at h
      exact h.symm
    have hi : Integrable fun ξ ↦ A (ξ + r) * B ξ := by
      simpa only [add_neg_cancel_right] using
        (integrable_mul_comp_add hA hAa hBm hBa (-r)).comp_add_right r
    rw [e]
    exact integral_mono (integrable_mul_comp_add hA hAa hBm hBa r) hi
      fun ξ ↦ hAB ξ (ξ + r) (le_add_of_nonneg_right hr)
  rw [integral_mul_integral_kernel_exp_mul hA hAa hB.continuous_deriv_one.measurable hB']
  exact integral_kernel_exp_mul_deriv_nonpos hcd hc0 hcM hc'M hsymm

end HouLuo
