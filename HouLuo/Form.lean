/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Convolution
public import HouLuo.Representation
import HouLuo.HalfPeriod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CAS.ExactTactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Instances.Real.Lemmas
import PDE.Analysis.Calculus.Periodic

/-!
# The quadratic form of Lemma 4.2

For an odd vorticity `ω` of period `L` that is nonnegative on the half period, with velocity
`u`, Lemma 4.2 of Choi, Hou, Kiselev, Luo, Šverák and Yao says that

`∫ₐ^{L/2} ω (x) (u (x) cot (μ x))' dx ≥ 0` for every `a ∈ [0, L / 2]`, `μ = π / L`, (4.5).

The proof of Theorem 2.1 integrates (4.5) against `θ_y (y) dy`, (4.8). `HouLuo.form_nonneg`
proves both at once: for every bounded nonnegative nondecreasing weight `w` on `(0, L / 2)`,

`∫₀^{L/2} w (x) ω (x) (u (x) cot (μ x))' dx ≥ 0`.

`HouLuo.form_nonneg_Icc` is (4.5), the weight being the indicator of `[a, L / 2]`. The lemma of
the paper names no regularity of `ω`, and Section 4 works with smooth data. Here `ω` is `C¹`, so
that `u cot` is differentiable.

## How it works

The paper differentiates the kernel of (4.2) under the integral and symmetrizes a double
integral whose kernel has a singularity like `1 / (x - y)`. Here the derivative of `u cot` falls
on a density `B`, and the kernel is differentiated only away from its singularity, in
`HouLuo.Convolution`. In the variable `ξ` with `tan (μ x) = exp ξ` (`HouLuo.chart`), formula
(4.2) is a convolution on the line, `u cot = -(L / π²) κ ⋆ B` with `κ (r) = kernel (exp r)` and
`B = ω / (1 + exp (2 ξ))`, so the form is
`-(L / π²) ∫ A (ξ) ∫ κ (r) B' (ξ + r) dr dξ` with `A = w ω`. Its sign is
`HouLuo.integral_mul_integral_kernel_mul_deriv_nonpos`, which uses Lemma 4.1 (c) and the
inequality `log |(s + 1) / (s - 1)| ≥ 2 s / (s² + 1)` of the paper's proof.
-/

@[expose] public noncomputable section

open Set Real Function MeasureTheory
open PDE.Analysis (logSinePotential hasDerivAt_logSinePotential
  apply_half_eq_zero_of_odd_of_periodic)

namespace HouLuo

variable {L : ℝ} {f : ℝ → ℝ}

/-! ### The chart `tan (π x / L) = exp ξ` of the half period -/

/-- The point `x` of the half period `(0, L / 2)` with `tan (π x / L) = exp ξ`. -/
def chart (L ξ : ℝ) : ℝ := L / π * arctan (exp ξ)

/-- The chart takes its values in the open half period `(0, L / 2)`. -/
theorem chart_mem (hL : 0 < L) (ξ : ℝ) : chart L ξ ∈ Ioo 0 (L / 2) := by
  have h1 : 0 < arctan (exp ξ) := arctan_pos.mpr (exp_pos ξ)
  have h2 := arctan_lt_pi_div_two (exp ξ)
  unfold chart
  refine ⟨mul_pos (div_pos hL pi_pos) h1, ?_⟩
  calc L / π * arctan (exp ξ) < L / π * (π / 2) := by gcongr
    _ = L / 2 := by cas

/-- At `x = chart L ξ`, `tan (π x / L) = exp ξ`. -/
theorem tan_chart (hL : 0 < L) (ξ : ℝ) : tan (π * chart L ξ / L) = exp ξ := by
  have h : π * chart L ξ / L = arctan (exp ξ) := by
    unfold chart
    cas using [hL.ne']
  rw [h, tan_arctan]

/-- At `x = chart L ξ`, the weight `cot (π x / L)` is `exp (-ξ)`. -/
theorem cot_chart (hL : 0 < L) (ξ : ℝ) : cot (π * chart L ξ / L) = exp (-ξ) := by
  rw [cot_eq_cos_div_sin, ← inv_div, ← tan_eq_sin_div_cos, tan_chart hL, exp_neg]

/-- The derivative of the chart at `ξ` is `(L / π) exp ξ / (1 + exp (2 ξ))`. -/
theorem hasDerivAt_chart (L ξ : ℝ) :
    HasDerivAt (chart L) (L / π * (exp ξ / (1 + exp ξ ^ 2))) ξ :=
  (((Real.hasDerivAt_exp ξ).arctan).const_mul (L / π)).congr_deriv (by cas)

/-- The chart is strictly increasing. -/
theorem strictMono_chart (hL : 0 < L) : StrictMono (chart L) := fun a b hab ↦ by
  have := arctan_strictMono (exp_lt_exp.mpr hab)
  unfold chart
  gcongr

/-- The chart maps the line onto the open half period `(0, L / 2)`. -/
theorem range_chart (hL : 0 < L) : range (chart L) = Ioo 0 (L / 2) := by
  refine Subset.antisymm (range_subset_iff.mpr (chart_mem hL)) fun y hy ↦ ?_
  obtain ⟨h1, h2⟩ := pi_mul_div_mem_Ioo hL hy
  refine ⟨log (tan (π * y / L)), ?_⟩
  unfold chart
  rw [exp_log (tan_pos_of_pos_of_lt_pi_div_two h1 h2), arctan_tan (by cas using [pi_pos]) h2]
  cas using [hL.ne']

/-- `chart L ξ ≤ (L / π) exp ξ`: the decay of the chart as `ξ → -∞`. -/
theorem chart_le (hL : 0 < L) (ξ : ℝ) : chart L ξ ≤ L / π * exp ξ := by
  have := arctan_le_self (exp_pos ξ).le
  unfold chart
  gcongr

/-- `L / 2 - chart L ξ ≤ (L / π) exp (-ξ)`: the chart tends to `L / 2` as `ξ → ∞`. -/
theorem half_sub_chart_le (hL : 0 < L) (ξ : ℝ) : L / 2 - chart L ξ ≤ L / π * exp (-ξ) := by
  have h : L / 2 - chart L ξ = L / π * arctan (exp ξ)⁻¹ := by
    rw [arctan_inv_of_pos (exp_pos ξ)]
    unfold chart
    cas
  have := arctan_le_self (inv_nonneg.mpr (exp_pos ξ).le)
  rw [h, exp_neg]
  gcongr

/-- The integral over the half period in the chart. -/
theorem integral_comp_chart (hL : 0 < L) (F : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..(L / 2), F x =
      ∫ ξ, F (chart L ξ) * (L / π * (exp ξ / (1 + exp ξ ^ 2))) := by
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← range_chart hL, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun ξ _ ↦ (hasDerivAt_chart L ξ).hasDerivWithinAt) (strictMono_chart hL).injective.injOn,
    setIntegral_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h : 0 < L / π * (exp ξ / (1 + exp ξ ^ 2)) := by positivity
  simp only [abs_of_pos h, smul_eq_mul]
  cas

/-- The weight of the chart decays: `exp ξ / (1 + exp (2 ξ)) ≤ exp (-|ξ|)`. -/
theorem exp_div_le (ξ : ℝ) : exp ξ / (1 + exp ξ ^ 2) ≤ exp (-|ξ|) := by
  have he := exp_pos ξ
  rw [div_le_iff₀ (by positivity)]
  rcases le_total 0 ξ with h | h
  · rw [abs_of_nonneg h, exp_neg]
    have : (exp ξ)⁻¹ * (1 + exp ξ ^ 2) = (exp ξ)⁻¹ + exp ξ := by
      cas
    rw [this]
    have := inv_pos.mpr he
    cas
  · rw [abs_of_nonpos h, neg_neg]
    cas using [mul_nonneg he.le (sq_nonneg (exp ξ))]

/-! ### The vorticity in the chart -/

/-- A differentiable function with `|f'| ≤ M` that vanishes at `0` and at `L / 2` is at most
`M (L / π) exp (-|ξ|)` at the point `chart L ξ`. -/
theorem abs_comp_chart_le (hL : 0 < L) (hf : Differentiable ℝ f) {M : ℝ}
    (hM : ∀ x, |deriv f x| ≤ M) (h0 : f 0 = 0) (hhalf : f (L / 2) = 0) (ξ : ℝ) :
    |f (chart L ξ)| ≤ M * (L / π) * exp (-|ξ|) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hlip : ∀ x y : ℝ, |f y - f x| ≤ M * |y - x| := fun x y ↦ by
    simpa using Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hf x)
      (fun x _ ↦ by simpa using hM x) convex_univ (mem_univ x) (mem_univ y)
  have hm := chart_mem hL ξ
  rcases le_total 0 ξ with h | h
  · have h1 := hlip (L / 2) (chart L ξ)
    rw [hhalf, sub_zero, abs_sub_comm, abs_of_pos (sub_pos.mpr hm.2)] at h1
    rw [abs_of_nonneg h]
    calc |f (chart L ξ)| ≤ M * (L / 2 - chart L ξ) := h1
      _ ≤ M * (L / π * exp (-ξ)) := by
        gcongr
        exact half_sub_chart_le hL ξ
      _ = M * (L / π) * exp (-ξ) := by cas
  · have h1 := hlip 0 (chart L ξ)
    rw [h0, sub_zero, sub_zero, abs_of_pos hm.1] at h1
    rw [abs_of_nonpos h, neg_neg]
    calc |f (chart L ξ)| ≤ M * chart L ξ := h1
      _ ≤ M * (L / π * exp ξ) := by
        gcongr
        exact chart_le hL ξ
      _ = M * (L / π) * exp ξ := by cas

/-- The density `B = f ∘ chart / (1 + exp (2 ξ))` of the convolution form of (4.2). -/
def density (L : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℝ := f (chart L ξ) / (1 + exp ξ ^ 2)

/-- The chart is of class `C¹`. -/
theorem contDiff_chart (L : ℝ) : ContDiff ℝ 1 (chart L) :=
  contDiff_const.mul (Real.contDiff_arctan.comp Real.contDiff_exp)

/-- The density of a function of class `C¹` is of class `C¹`. -/
theorem contDiff_density (L : ℝ) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (density L f) :=
  (hf.comp (contDiff_chart L)).div (by fun_prop) fun ξ ↦ by positivity

/-- The derivative of the density of a differentiable function, by the quotient rule. -/
theorem hasDerivAt_density (L : ℝ) (hf : Differentiable ℝ f) (ξ : ℝ) :
    HasDerivAt (density L f)
      (deriv f (chart L ξ) * (L / π * (exp ξ / (1 + exp ξ ^ 2))) / (1 + exp ξ ^ 2) -
        f (chart L ξ) * (2 * exp ξ ^ 2 / (1 + exp ξ ^ 2) ^ 2)) ξ := by
  have h1 : HasDerivAt (fun ξ ↦ f (chart L ξ))
      (deriv f (chart L ξ) * (L / π * (exp ξ / (1 + exp ξ ^ 2)))) ξ :=
    (hf (chart L ξ)).hasDerivAt.comp ξ (hasDerivAt_chart L ξ)
  have h2 : HasDerivAt (fun ξ ↦ 1 + exp ξ ^ 2) (2 * exp ξ ^ 2) ξ := by
    cas
  have hne : 1 + exp ξ ^ 2 ≠ 0 := by positivity
  exact (h1.div h2 hne).congr_deriv (by cas)

/-- The representation (4.2) in the chart: `u cot = -(L / π²) κ ⋆ B`. -/
theorem velocity_mul_cot_chart (hL : 0 < L) (hf : Continuous f) (hper : f.Periodic L)
    (hodd : f.Odd) (ξ : ℝ) :
    logSinePotential L f (chart L ξ) * cot (π * chart L ξ / L) =
      -(L / π ^ 2) * ∫ r, kernel (exp r) * density L f (ξ + r) := by
  rw [velocity_mul_cot hL hf hper hodd (chart_mem hL ξ), integral_comp_chart hL,
    ← integral_add_left_eq_self (fun η ↦
      kernel (tan (π * chart L η / L) / tan (π * chart L ξ / L)) *
        (f (chart L η) * cot (π * chart L η / L)) *
        (L / π * (exp η / (1 + exp η ^ 2)))) ξ]
  have hpt : ∀ r : ℝ,
      kernel (tan (π * chart L (ξ + r) / L) / tan (π * chart L ξ / L)) *
          (f (chart L (ξ + r)) * cot (π * chart L (ξ + r) / L)) *
          (L / π * (exp (ξ + r) / (1 + exp (ξ + r) ^ 2))) =
        L / π * (kernel (exp r) * density L f (ξ + r)) := fun r ↦ by
    have he : exp (ξ + r) / exp ξ = exp r := by rw [← exp_sub, add_sub_cancel_left]
    have hc : exp (-(ξ + r)) * exp (ξ + r) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [tan_chart hL, tan_chart hL, cot_chart hL, he, density]
    calc kernel (exp r) * (f (chart L (ξ + r)) * exp (-(ξ + r))) *
          (L / π * (exp (ξ + r) / (1 + exp (ξ + r) ^ 2)))
        = L / π * (kernel (exp r) * (f (chart L (ξ + r)) *
            (exp (-(ξ + r)) * exp (ξ + r)) / (1 + exp (ξ + r) ^ 2))) := by cas
      _ = L / π * (kernel (exp r) * (f (chart L (ξ + r)) / (1 + exp (ξ + r) ^ 2))) := by
          rw [hc, mul_one]
  simp_rw [hpt]
  rw [integral_const_mul]
  cas

/-- The derivative of `u cot` in the chart: the derivative falls on the density. -/
theorem deriv_velocity_mul_cot_chart (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hper : f.Periodic L)
    (hodd : f.Odd) {C : ℝ} (hBC : ∀ ξ, |density L f ξ| ≤ C * exp (-|ξ|))
    (hB' : ∀ ξ, |deriv (density L f) ξ| ≤ C * exp (-|ξ|)) (ξ : ℝ) :
    deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) (chart L ξ) *
        (L / π * (exp ξ / (1 + exp ξ ^ 2))) =
      -(L / π ^ 2) * ∫ r, kernel (exp r) * deriv (density L f) (ξ + r) := by
  have hm := chart_mem hL ξ
  have hsin := (sin_pi_mul_div_pos hL ⟨hm.1, hm.2.trans (half_lt_self hL)⟩).ne'
  have hg : DifferentiableAt ℝ (fun y ↦ logSinePotential L f y * cot (π * y / L)) (chart L ξ) :=
    (hasDerivAt_logSinePotential hL hf hper _).differentiableAt.mul
      (hasDerivAt_cot hsin).differentiableAt
  have h1 : HasDerivAt (fun ξ ↦ logSinePotential L f (chart L ξ) * cot (π * chart L ξ / L))
      (deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) (chart L ξ) *
        (L / π * (exp ξ / (1 + exp ξ ^ 2)))) ξ :=
    hg.hasDerivAt.comp ξ (hasDerivAt_chart L ξ)
  have h2 : HasDerivAt (fun ξ ↦ logSinePotential L f (chart L ξ) * cot (π * chart L ξ / L))
      (-(L / π ^ 2) * ∫ r, kernel (exp r) * deriv (density L f) (ξ + r)) ξ := by
    have := (hasDerivAt_integral_kernel_mul (contDiff_density L hf) hBC hB' ξ).const_mul
      (-(L / π ^ 2))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ ?_)
    exact velocity_mul_cot_chart hL hf.continuous hper hodd η
  exact h1.unique h2

/-! ### Lemma 4.2 -/

/-- **The quadratic form of Lemma 4.2 with a monotone weight.** Let `f` be `C¹`, odd, of period
`L`, and nonnegative on `[0, L / 2]`, with velocity `u = logSinePotential L f`, and let `w` be
nonnegative, nondecreasing and bounded on `(0, L / 2)`. Then
`∫₀^{L/2} w (x) f (x) (u (x) cot (π x / L))' dx ≥ 0`. -/
theorem form_nonneg (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hper : f.Periodic L) (hodd : f.Odd)
    (hpos : ∀ x ∈ Icc 0 (L / 2), 0 ≤ f x) {w : ℝ → ℝ} (hw : MonotoneOn w (Ioo 0 (L / 2)))
    (hw0 : ∀ x ∈ Ioo 0 (L / 2), 0 ≤ w x) {C : ℝ} (hwC : ∀ x ∈ Ioo 0 (L / 2), w x ≤ C) :
    0 ≤ ∫ x in (0 : ℝ)..(L / 2),
      w x * f x * deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  -- a bound for the derivative of `f`
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (hper.deriv.isBounded_of_continuous hL.ne' (hf.continuous_deriv le_rfl))
  have hM : ∀ x, |deriv f x| ≤ M := fun x ↦ hM _ (mem_range_self x)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hΩ := abs_comp_chart_le hL hfd hM hodd.map_zero
    (apply_half_eq_zero_of_odd_of_periodic hodd hper)
  have hΩ0 : ∀ ξ, 0 ≤ f (chart L ξ) := fun ξ ↦ hpos _ (Ioo_subset_Icc_self (chart_mem hL ξ))
  have hLπ : 0 < L / π := by positivity
  -- the constant of the decay estimates
  set K : ℝ := (|C| + 2) * (M * (L / π)) with hK
  have hK1 : M * (L / π) ≤ K := by
    rw [hK]
    cas using [abs_nonneg C, mul_nonneg hM0 hLπ.le]
  have hK2 : 2 * (M * (L / π)) ≤ K := by
    rw [hK]
    cas using [abs_nonneg C, mul_nonneg hM0 hLπ.le]
  have hKC : |C| * (M * (L / π)) ≤ K := by
    rw [hK]
    cas using [abs_nonneg C, mul_nonneg hM0 hLπ.le]
  have hden : ∀ ξ : ℝ, 1 ≤ 1 + exp ξ ^ 2 := fun ξ ↦ by cas using [sq_nonneg (exp ξ)]
  -- the density and its derivative decay
  have hB0 : ∀ ξ, 0 ≤ density L f ξ := fun ξ ↦ div_nonneg (hΩ0 ξ) (by positivity)
  have hBle : ∀ ξ, density L f ξ ≤ M * (L / π) * exp (-|ξ|) := fun ξ ↦ by
    have h1 : density L f ξ ≤ f (chart L ξ) := div_le_self (hΩ0 ξ) (hden ξ)
    exact h1.trans ((le_abs_self _).trans (hΩ ξ))
  have hBC : ∀ ξ, |density L f ξ| ≤ K * exp (-|ξ|) := fun ξ ↦ by
    rw [abs_of_nonneg (hB0 ξ)]
    exact (hBle ξ).trans (by gcongr)
  have hB' : ∀ ξ, |deriv (density L f) ξ| ≤ K * exp (-|ξ|) := fun ξ ↦ by
    rw [(hasDerivAt_density L hfd ξ).deriv]
    have he := exp_pos ξ
    have h1 : |deriv f (chart L ξ) * (L / π * (exp ξ / (1 + exp ξ ^ 2))) / (1 + exp ξ ^ 2)| ≤
        M * (L / π) * exp (-|ξ|) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < L / π * (exp ξ / (1 + exp ξ ^ 2))),
        abs_of_pos (by positivity : 0 < 1 + exp ξ ^ 2)]
      calc |deriv f (chart L ξ)| * (L / π * (exp ξ / (1 + exp ξ ^ 2))) / (1 + exp ξ ^ 2)
          ≤ |deriv f (chart L ξ)| * (L / π * (exp ξ / (1 + exp ξ ^ 2))) :=
            div_le_self (by positivity) (hden ξ)
        _ ≤ M * (L / π * exp (-|ξ|)) := by
            gcongr
            · exact hM _
            · exact exp_div_le ξ
        _ = M * (L / π) * exp (-|ξ|) := by cas
    have h2 : |f (chart L ξ) * (2 * exp ξ ^ 2 / (1 + exp ξ ^ 2) ^ 2)| ≤
        M * (L / π) * exp (-|ξ|) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * exp ξ ^ 2 / (1 + exp ξ ^ 2) ^ 2)]
      have h3 : 2 * exp ξ ^ 2 / (1 + exp ξ ^ 2) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        cas using [sq_nonneg (exp ξ ^ 2 - 1), sq_nonneg (exp ξ)]
      calc |f (chart L ξ)| * (2 * exp ξ ^ 2 / (1 + exp ξ ^ 2) ^ 2)
          ≤ |f (chart L ξ)| * 1 := by gcongr
        _ ≤ M * (L / π) * exp (-|ξ|) := by
            rw [mul_one]
            exact hΩ ξ
    calc |deriv f (chart L ξ) * (L / π * (exp ξ / (1 + exp ξ ^ 2))) / (1 + exp ξ ^ 2) -
          f (chart L ξ) * (2 * exp ξ ^ 2 / (1 + exp ξ ^ 2) ^ 2)|
        ≤ M * (L / π) * exp (-|ξ|) + M * (L / π) * exp (-|ξ|) := (abs_sub _ _).trans (by gcongr)
      _ = 2 * (M * (L / π)) * exp (-|ξ|) := by cas
      _ ≤ K * exp (-|ξ|) := by gcongr
  -- the weight in the chart
  have hWmono : Monotone fun ξ ↦ w (chart L ξ) := fun a b hab ↦
    hw (chart_mem hL a) (chart_mem hL b) ((strictMono_chart hL).monotone hab)
  have hAmeas : Measurable fun ξ ↦ w (chart L ξ) * f (chart L ξ) :=
    hWmono.measurable.mul (hf.continuous.comp (contDiff_chart L).continuous).measurable
  have hA0 : ∀ ξ, 0 ≤ w (chart L ξ) * f (chart L ξ) := fun ξ ↦
    mul_nonneg (hw0 _ (chart_mem hL ξ)) (hΩ0 ξ)
  have hAC : ∀ ξ, w (chart L ξ) * f (chart L ξ) ≤ K * exp (-|ξ|) := fun ξ ↦ by
    have h1 : w (chart L ξ) ≤ |C| := (hwC _ (chart_mem hL ξ)).trans (le_abs_self C)
    calc w (chart L ξ) * f (chart L ξ) ≤ |C| * (M * (L / π) * exp (-|ξ|)) :=
          mul_le_mul h1 ((le_abs_self _).trans (hΩ ξ)) (hΩ0 ξ) (abs_nonneg C)
      _ = |C| * (M * (L / π)) * exp (-|ξ|) := by cas
      _ ≤ K * exp (-|ξ|) := by gcongr
  have hAB : ∀ ξ η, ξ ≤ η → w (chart L ξ) * f (chart L ξ) * density L f η ≤
      w (chart L η) * f (chart L η) * density L f ξ := fun ξ η hξη ↦ by
    have h1 : w (chart L ξ) ≤ w (chart L η) := hWmono hξη
    have h2 : (1 + exp η ^ 2)⁻¹ ≤ (1 + exp ξ ^ 2)⁻¹ := by
      have := exp_le_exp.mpr hξη
      gcongr
    have h3 : w (chart L ξ) * (1 + exp η ^ 2)⁻¹ ≤ w (chart L η) * (1 + exp ξ ^ 2)⁻¹ :=
      mul_le_mul h1 h2 (by positivity) ((hw0 _ (chart_mem hL ξ)).trans h1)
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (hΩ0 ξ) (hΩ0 η))
    simp only [density, div_eq_mul_inv]
    cas
  have hBK : ∀ ξ, density L f ξ ≤ K * exp (-|ξ|) := fun ξ ↦ (le_abs_self _).trans (hBC ξ)
  have key : ∫ ξ, w (chart L ξ) * f (chart L ξ) *
      ∫ r, kernel (exp r) * deriv (density L f) (ξ + r) ≤ 0 :=
    integral_mul_integral_kernel_mul_deriv_nonpos hAmeas hA0 hAC (contDiff_density L hf) hB0 hBK
      hB' hAB
  -- the form in the chart
  rw [integral_comp_chart hL]
  have hpt : ∀ ξ : ℝ,
      w (chart L ξ) * f (chart L ξ) *
          deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) (chart L ξ) *
          (L / π * (exp ξ / (1 + exp ξ ^ 2))) =
        -(L / π ^ 2) * (w (chart L ξ) * f (chart L ξ) *
          ∫ r, kernel (exp r) * deriv (density L f) (ξ + r)) := fun ξ ↦ by
    rw [mul_assoc, deriv_velocity_mul_cot_chart hL hf hper hodd hBC hB' ξ]
    cas
  simp_rw [hpt]
  rw [integral_const_mul]
  have hc : 0 ≤ L / π ^ 2 := by positivity
  cas using [mul_nonneg hc (neg_nonneg.mpr key)]

/-- **Lemma 4.2**, (4.5). Let `f` be `C¹`, odd, of period `L`, and nonnegative on `[0, L / 2]`,
with velocity `u = logSinePotential L f`. Then `∫ₐ^{L/2} f (x) (u (x) cot (π x / L))' dx ≥ 0`
for every `a ∈ [0, L / 2]`. -/
theorem form_nonneg_Icc (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hper : f.Periodic L) (hodd : f.Odd)
    (hpos : ∀ x ∈ Icc 0 (L / 2), 0 ≤ f x) {a : ℝ} (ha : a ∈ Icc 0 (L / 2)) :
    0 ≤ ∫ x in a..(L / 2), f x * deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x := by
  have h := form_nonneg hL hf hper hodd hpos (w := (Ici a).indicator 1) (C := 1)
    (fun x _ y _ hxy ↦ by
      by_cases hx : a ≤ x
      · simp [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr (hx.trans hxy))]
      · rw [indicator_of_notMem (by simpa using hx)]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    (fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (fun x _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x)
  have e : ∀ x, (Ici a).indicator (1 : ℝ → ℝ) x * f x *
      deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x =
      (Ici a).indicator
        (fun x ↦ f x * deriv (fun y ↦ logSinePotential L f y * cot (π * y / L)) x) x := fun x ↦ by
    by_cases hx : x ∈ Ici a
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  simp_rw [e] at h
  rw [intervalIntegral.integral_of_le (by positivity),
    setIntegral_indicator measurableSet_Ici] at h
  rw [intervalIntegral.integral_of_le ha.2]
  rcases ha.1.eq_or_lt with rfl | ha0
  · rwa [inter_eq_left.mpr fun x hx ↦ mem_Ici.mpr (And.left hx).le] at h
  · have hset : Ioc 0 (L / 2) ∩ Ici a = Icc a (L / 2) := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun hx ↦ ⟨hx.2, hx.1.2⟩, fun hx ↦ ⟨⟨ha0.trans_le hx.1, hx.2⟩, hx.1⟩⟩
    rwa [hset, integral_Icc_eq_integral_Ioc] at h

end HouLuo
