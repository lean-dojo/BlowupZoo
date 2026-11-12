/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Flat.Primitive.Basic
public import NavierStokes.Analysis.Flat.KernelBounds
public import NavierStokes.Analysis.Smooth.Families.ParameterIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The transformed integral for a terminal flat primitive

Lemma A.9 rests on a factorization: for `x > 0` the flat primitive `∫₀ˣ e^{-c/u²} u^{-j} b(u) du`
equals `scale c j x * factor c j b x`, where `factor` is an integral over `t ∈ (0, ∞)` of a kernel
that is smooth in `x` down to `x = 0`.

The change of variables is `u = x / sqrt (1 + x² t)`, which maps `(0, ∞)` bijectively onto `(0, x)`
and turns `e^{-c/u²}` into `e^{-c/x²} e^{-ct}`. Natural powers of the square root encode the real
power `(j - 3) / 2` without truncating subtraction in the natural numbers. The kernel, its
denominator and the coordinate come from `FlatKernelBounds`, whose derivative bounds give the local
domination needed to differentiate under the integral, so `factor` is smooth on all of `ℝ`.

## Main definitions

* `factor`: the transformed integral.

## Main results

* `primitive_eq_scale_mul_factor`: the flat primitive is `scale c j x * factor c j b x`.
* `factor_contDiff`: `factor` is smooth on `ℝ`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma A.9: the substitution `u = δ/(1 + δ²v)^{1/2}` and the factorization (A.47).
-/

public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ContDiff
open NavierStokes.FlatCutoff NavierStokes.FlatPrimitive

namespace NavierStokes.FlatPrimitiveFactor

open NavierStokes.FlatKernelBounds (denominator coordinate kernel)

/-- The parameter integral `∫_{t > 0} kernel c j b x t`, the smooth factor of the flat primitive. -/
@[expose] def factor (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel c j b x t

/-- The substituted variable `x / sqrt (1 + x² t)` is positive for `x > 0` and `t ≥ 0`. -/
private theorem coordinate_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : 0 < coordinate x t :=
  div_pos hx (FlatKernelBounds.denominator_pos (x := x) ht)

/-- The `t`-derivative of the substituted variable is `-x³ / (2 (1 + x² t)^{3/2})`. -/
private theorem coordinate_hasDerivAt (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (coordinate x) (-(x ^ 3 / (2 * denominator x t ^ 3))) t := by
  unfold coordinate denominator
  cas

/-- The substitution `t ↦ x / sqrt (1 + x² t)` is injective on `(0, ∞)`. -/
private theorem coordinate_injOn {x : ℝ} (hx : 0 < x) : InjOn (coordinate x) (Ioi 0) := by
  intro t ht s hs h
  have hcross := (div_eq_div_iff (FlatKernelBounds.denominator_pos (x := x) ht.le).ne'
    (FlatKernelBounds.denominator_pos (x := x) hs.le).ne').mp h
  have hd : denominator x t = denominator x s := (mul_left_cancel₀ hx.ne' hcross).symm
  have hsq := congrArg (fun a : ℝ ↦ a ^ 2) hd
  rw [FlatKernelBounds.denominator_sq (x := x) ht.le,
    FlatKernelBounds.denominator_sq (x := x) hs.le] at hsq
  have hmul : x ^ 2 * t = x ^ 2 * s := by linarith
  exact mul_left_cancel₀ (pow_ne_zero 2 hx.ne') hmul

/-- The substitution maps `(0, ∞)` onto `(0, x)` for `x > 0`. -/
private theorem coordinate_image {x : ℝ} (hx : 0 < x) : coordinate x '' Ioi 0 = Ioo 0 x := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hd : 1 < denominator x t := by
      simpa only [denominator, Real.sqrt_one] using
        Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (mul_pos (pow_pos hx 2) ht))
    exact ⟨coordinate_pos hx ht.le, (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩
  · intro hu
    let t : ℝ := (x ^ 2 - u ^ 2) / (x ^ 2 * u ^ 2)
    have ht : 0 < t := by
      apply div_pos
      · nlinarith [hu.1, hu.2]
      · exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hu.1)
    refine ⟨t, ht, ?_⟩
    have ha : 1 + x ^ 2 * t = (x / u) ^ 2 := by
      dsimp [t]
      field_simp [hx.ne', hu.1.ne'] ; ring
    have hd : denominator x t = x / u := by
      rw [denominator, ha, Real.sqrt_sq (div_nonneg hx.le hu.1.le)]
    rw [coordinate, hd]
    field_simp

/-- Under the substitution the flat edge factors as `e^{-c/x²} e^{-ct}`. -/
private theorem edge_coordinate (c : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    edge c (coordinate x t) = edge c x * Real.exp (-c * t) := by
  rw [edge_of_pos c (coordinate_pos hx ht), edge_of_pos c hx]
  unfold coordinate denominator
  cas

/-- The Jacobian times the integrand at the substituted point equals `scale c j x` times the
kernel. -/
private theorem transformed_integrand (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    |-(x ^ 3 / (2 * denominator x t ^ 3))| *
        integrand c j b (coordinate x t) =
      scale c j x * kernel c j b x t := by
  have hd : 0 < denominator x t := FlatKernelBounds.denominator_pos (x := x) ht
  rw [abs_neg, abs_of_pos (div_pos (pow_pos hx 3) (mul_pos (by norm_num) (pow_pos hd 3)))]
  simp only [integrand, scale, kernel, edge_coordinate c hx ht]
  dsimp [coordinate]
  rw [div_pow]
  field_simp

/-- Exact change of variables for the primitive. The Jacobian theorem
supplies the equality even before separate integrability estimates are used. -/
theorem primitive_eq_scale_mul_factor (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    primitive c j b x = scale c j x * factor c j b x := by
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht ↦ (coordinate_hasDerivAt x ht.le).hasDerivWithinAt)
    (coordinate_injOn hx) (integrand c j b)
  rw [coordinate_image hx] at hchange
  rw [primitive, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    hchange]
  calc
    (∫ t in Ioi (0 : ℝ), |-(x ^ 3 / (2 * denominator x t ^ 3))| •
        integrand c j b (coordinate x t)) =
        ∫ t in Ioi (0 : ℝ), scale c j x * kernel c j b x t := by
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ transformed_integrand c j b hx ht.le
    _ = scale c j x * factor c j b x := integral_const_mul _ _

/-- A constant multiple of `(1 + t)^N e^{-ct}` is integrable on `(0, ∞)`. -/
theorem const_polynomial_exp_integrable {c : ℝ} (hc : 0 < c) (C : ℝ) (N : ℕ) :
    IntegrableOn (fun t : ℝ ↦ C * (1 + t) ^ N * Real.exp (-c * t)) (Ioi 0) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hbase : Tendsto (fun t : ℝ ↦ (1 + t) ^ N * Real.exp (-(c / 2) * (1 + t)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, id] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) (c / 2) hc2).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have hratio : Tendsto
      (fun t : ℝ ↦ ((1 + t) ^ N * Real.exp (-c * t)) / Real.exp (-(c / 2) * t))
      atTop (𝓝 0) := by
    convert! hbase.mul_const (Real.exp (c / 2)) using 1
    · funext t
      rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [zero_mul]
  have ho : (fun t : ℝ ↦ (1 + t) ^ N * Real.exp (-c * t)) =o[atTop]
      (fun t : ℝ ↦ Real.exp (-(c / 2) * t)) :=
    Asymptotics.isLittleO_of_tendsto (fun t ht ↦ (Real.exp_ne_zero _ ht).elim) hratio
  have hint : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ N * Real.exp (-c * t)) (Ioi 0) :=
    integrable_of_isBigO_exp_neg hc2 (by fun_prop) ho.isBigO
  simpa only [IntegrableOn, mul_assoc] using hint.const_mul C

/-- All hypotheses for dominated differentiation come from kernel
derivatives and polynomial-exponential bounds on bounded parameter sets. -/
theorem kernel_locallyDominated {c : ℝ} (hc : 0 < c) (j : ℕ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) :
    NavierStokes.SmoothParameterIntegral.LocallyDominatedDeriv
      (kernel c j b) (volume.restrict (Ioi 0)) := by
  intro n x
  have hR : 0 ≤ |x| + 1 := by positivity
  obtain ⟨C, N, _hC, hbound⟩ :=
    NavierStokes.FlatKernelBounds.kernel_iteratedDeriv_bound hb c j n hR
  refine ⟨1, by norm_num, (fun t ↦ C * (1 + t) ^ N * Real.exp (-c * t)),
    const_polynomial_exp_integrable hc C N, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro y hy
  have hdist : |y - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
  have hyR : |y| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub y x]
  simpa only [Real.norm_eq_abs] using hbound y t hyR ht.le

/-- The concrete transformed integral is smooth on all of `ℝ`, including
across the endpoint of the original primitive. -/
theorem factor_contDiff {c : ℝ} (hc : 0 < c) (j : ℕ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (factor c j b) :=
  NavierStokes.SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      FlatKernelBounds.kernel_contDiff_x hb c j (le_of_lt ht))
    (fun n x ↦ ((FlatKernelBounds.kernel_iteratedDeriv_continuousOn_t hb c j n x).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (kernel_locallyDominated hc j hb)

end NavierStokes.FlatPrimitiveFactor
