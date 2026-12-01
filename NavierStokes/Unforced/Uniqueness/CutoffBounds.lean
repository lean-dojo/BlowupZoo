/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.EnergyDefs
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# The radial cutoff and its fourth power: smoothness and bounds of the derivatives

For `r > 0` the radial cutoff `χ_r(x) = smoothTransition (2 - |x|/r)` is smooth with compact
support, takes values in `[0, 1]`, equals one for `|x| ≤ r` and zero for `|x| ≥ 2r`. Each derivative
gains a factor `1/r`: `Breakdown.norm_fderiv_radialCutoff_le` gives `|∇χ_r| ≤ c/r` for all `r > 0`,
and `Breakdown.norm_gradient_cutoffPow_le` gives `|∇(χ_r⁴)| ≤ (c/r) χ_r³`.
`NavierStokes.Unforced.Uniqueness.CubicTerm` uses the second bound, and 49 modules in all use a
lemma of this file, among them modules of the folders `Frac`, `FracCell` and `CellReduction`.

## Motivation

The local energy argument for uniqueness multiplies by a cutoff at a large radius `r` and
lets `r` tend to infinity. Every error term must gain a factor `1/r` from a derivative of
the cutoff (question `unforced`). This module proves the properties of the cutoff, for the
chain `space`; many other folders use them as well.

## The idea

The cutoff is `χ_r(x) = smoothTransition (2 - |x|/r)`. It is smooth because the transition
function is constant near the argument where the norm is not differentiable. It is a
rescaling of the cutoff at the radius one, so its first derivative is bounded by `c/r` and
the second derivatives of its fourth power by `c/r²`. The gradient of `χ_r⁴` is `4 χ_r³ ∇χ_r`,
which keeps three powers of the cutoff for later use.

## Main results

* **general lemma** `Breakdown.contDiff_radialCutoff`, `Breakdown.hasCompactSupport_radialCutoff`:
  for `r > 0` the cutoff is smooth and has compact support.
* **general lemma** `Breakdown.radialCutoff_nonneg`, `Breakdown.radialCutoff_le_one`: its values lie
  in `[0, 1]`.
* **general lemma** `Breakdown.radialCutoff_eq_one`, `Breakdown.radialCutoff_eq_zero`: it equals one
  for `|x| ≤ r` and zero for `|x| ≥ 2r`.
* **general lemma** `Breakdown.norm_fderiv_radialCutoff_le`: there is `c` with `|∇χ_r| ≤ c/r` for
  all `r > 0`.
* **general lemma** `Breakdown.abs_radialCutoff_sub_le`: `|χ_r(x) - χ_r(y)| ≤ c |x - y| / r`.
* **general lemma** `Breakdown.norm_gradient_cutoffPow_le`: `|∇(χ_r⁴)| ≤ (c/r) χ_r³`.
* **general lemma** `Breakdown.abs_scalarSumSecondPartials_cutoffPow_le`: `|Δ(χ_r⁴)| ≤ c/r²`.

Twelve private lemmas prepare these statements.

* **general lemma** `Breakdown.cutoffTail`, `Breakdown.fderiv_cutoff_far`,
  `Breakdown.cut_fderiv_zero`, `Breakdown.integrable_transport`, `Breakdown.cutoffPow_mono` and 2
  more, in the last section of the file: basic facts that several modules use. Each has its own
  docstring.

## Relations

The cutoff `Breakdown.radialCutoff` is defined in `NavierStokes.Unforced.Uniqueness.Basic` and
its fourth power `Breakdown.cutoffPow` in `NavierStokes.Unforced.Uniqueness.EnergyDefs`.
Twenty-eight modules import this one, among them modules of the folders `Frac`, `FracCell`
and `CellReduction`; the cutoff lemmas are used in more than forty modules.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

theorem radialCutoff_eq_one {r : ℝ} (hr : 0 < r) {x : Space} (hx : ‖x‖ ≤ r) :
    radialCutoff r x = 1 := by
  unfold radialCutoff
  apply Real.smoothTransition.one_of_one_le
  have : ‖x‖ / r ≤ 1 := (div_le_one hr).2 hx
  linarith

theorem contDiff_radialCutoff {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (radialCutoff r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · have h : radialCutoff r =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      subst hx
      filter_upwards [Metric.ball_mem_nhds (0 : Space) hr] with y hy
      exact radialCutoff_eq_one hr (le_of_lt (by simpa using hy))
    exact contDiffAt_const.congr_of_eventuallyEq h
  · unfold radialCutoff
    exact Real.smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.sub ((contDiffAt_norm ℝ hx).div_const r))

theorem radialCutoff_nonneg (r : ℝ) (x : Space) : 0 ≤ radialCutoff r x :=
  Real.smoothTransition.nonneg _

theorem radialCutoff_le_one (r : ℝ) (x : Space) : radialCutoff r x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem radialCutoff_eq_zero {r : ℝ} (hr : 0 < r) {x : Space} (hx : 2 * r ≤ ‖x‖) :
    radialCutoff r x = 0 := by
  unfold radialCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 ≤ ‖x‖ / r := (le_div_iff₀ hr).2 hx
  linarith

theorem hasCompactSupport_radialCutoff {r : ℝ} (hr : 0 < r) : HasCompactSupport (radialCutoff r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * r)) fun x hx => by
    have : 2 * r ≤ ‖x‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    exact radialCutoff_eq_zero hr this

theorem radialCutoff_scale {r : ℝ} (hr : 0 < r) :
    radialCutoff r = radialCutoff 1 ∘ (r⁻¹ • ContinuousLinearMap.id ℝ Space) := by
  funext x
  simp only [radialCutoff, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, div_one]
  rw [div_eq_inv_mul]

private theorem norm_scaleMap_le {r : ℝ} (hr : 0 < r) :
    ‖r⁻¹ • ContinuousLinearMap.id ℝ Space‖ ≤ r⁻¹ := by
  calc _ ≤ ‖r⁻¹‖ * ‖ContinuousLinearMap.id ℝ Space‖ := norm_smul_le _ _
    _ ≤ r⁻¹ * 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ = r⁻¹ := mul_one _

private theorem differentiable_radialCutoff {r : ℝ} (hr : 0 < r) :
    Differentiable ℝ (radialCutoff r) :=
  (contDiff_radialCutoff hr).differentiable (by simp)

private theorem fderiv_bound_one : ∃ C : ℝ, ∀ y, ‖fderiv ℝ (radialCutoff 1) y‖ ≤ C :=
  ((contDiff_radialCutoff one_pos).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) (hasCompactSupport_radialCutoff one_pos))

/-- There is `c` with `|∇χ_r(x)| ≤ c/r` for all `r > 0` and all `x`, where `χ_r = radialCutoff r` is
the radial cutoff. -/
theorem norm_fderiv_radialCutoff_le : ∃ c : ℝ, ∀ r, 0 < r → ∀ x,
    ‖fderiv ℝ (radialCutoff r) x‖ ≤ c / r := by
  obtain ⟨C, hC⟩ := fderiv_bound_one
  refine ⟨C, fun r hr x => ?_⟩
  have hd : DifferentiableAt ℝ (radialCutoff 1) ((r⁻¹ • ContinuousLinearMap.id ℝ Space) x) :=
    (differentiable_radialCutoff one_pos).differentiableAt
  rw [radialCutoff_scale hr, fderiv_comp x hd (ContinuousLinearMap.differentiableAt _),
    ContinuousLinearMap.fderiv]
  calc _ ≤ ‖fderiv ℝ (radialCutoff 1) ((r⁻¹ • ContinuousLinearMap.id ℝ Space) x)‖ *
        ‖r⁻¹ • ContinuousLinearMap.id ℝ Space‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * r⁻¹ :=
        mul_le_mul (hC _) (norm_scaleMap_le hr) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    _ = C / r := by rw [div_eq_mul_inv]

/-- There is `c` with `|χ_r(x) - χ_r(y)| ≤ c |x - y| / r` for all `r > 0` and all `x`, `y`, where
`χ_r = radialCutoff r` is the radial cutoff. -/
theorem abs_radialCutoff_sub_le : ∃ c : ℝ, ∀ r, 0 < r → ∀ x y,
    |radialCutoff r x - radialCutoff r y| ≤ c * ‖x - y‖ / r := by
  obtain ⟨c, hc⟩ := norm_fderiv_radialCutoff_le
  refine ⟨c, fun r hr x y => ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (differentiable_radialCutoff hr).differentiableAt)
    (fun z _ => hc r hr z) (mem_univ y) (mem_univ x)
  rw [← Real.norm_eq_abs]
  calc _ ≤ c / r * ‖x - y‖ := h
    _ = c * ‖x - y‖ / r := by ring

theorem fderiv_cutoffPow {r : ℝ} (hr : 0 < r) (x : Space) :
    fderiv ℝ (cutoffPow r) x = (4 * radialCutoff r x ^ 3) • fderiv ℝ (radialCutoff r) x := by
  have h := ((differentiable_radialCutoff hr x).hasFDerivAt.pow 4).fderiv
  unfold cutoffPow
  rw [h]
  congr 1
  simp [nsmul_eq_mul]

/-- There is `c` with `|∇(χ_r⁴)(x)| ≤ (c/r) χ_r(x)³` for all `r > 0` and all `x`, where
`χ_r = radialCutoff r` and `χ_r⁴ = cutoffPow r`. -/
theorem norm_gradient_cutoffPow_le : ∃ c : ℝ, ∀ r, 0 < r → ∀ x,
    ‖gradientAt (cutoffPow r) x‖ ≤ c / r * radialCutoff r x ^ 3 := by
  obtain ⟨c, hc⟩ := norm_fderiv_radialCutoff_le
  refine ⟨12 * c, fun r hr x => ?_⟩
  have h3 : 0 ≤ radialCutoff r x ^ 3 := pow_nonneg (radialCutoff_nonneg r x) 3
  have h4 : 0 ≤ 3 * (4 * radialCutoff r x ^ 3) := by positivity
  calc _ ≤ 3 * ‖fderiv ℝ (cutoffPow r) x‖ := norm_gradientAt_le _ _
    _ = 3 * (4 * radialCutoff r x ^ 3) * ‖fderiv ℝ (radialCutoff r) x‖ := by
        rw [fderiv_cutoffPow hr, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by norm_num) h3)]
        ring
    _ ≤ 3 * (4 * radialCutoff r x ^ 3) * (c / r) := mul_le_mul_of_nonneg_left (hc r hr x) h4
    _ = 12 * c / r * radialCutoff r x ^ 3 := by ring

private theorem abs_scalarSumSecondPartials_le (θ : Space → ℝ) (x : Space) :
    |FundSol.scalarSumSecondPartials θ x| ≤ 3 * ‖iteratedFDeriv ℝ 2 θ x‖ := by
  unfold FundSol.scalarSumSecondPartials FundSol.secondPartial
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ 2 θ x ![unitVector i, unitVector i]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ 2 θ x‖ := by
        gcongr with i
        calc _ ≤ ‖iteratedFDeriv ℝ 2 θ x‖ *
              ∏ j, ‖(![unitVector i, unitVector i] : Fin 2 → Space) j‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = _ := by simp [Fin.prod_univ_two, norm_unitVector]
    _ = 3 * ‖iteratedFDeriv ℝ 2 θ x‖ := by simp

private theorem cutoffPow_scale {r : ℝ} (hr : 0 < r) :
    cutoffPow r = cutoffPow 1 ∘ (r⁻¹ • ContinuousLinearMap.id ℝ Space) := by
  funext x
  simp only [cutoffPow, Function.comp_apply]
  rw [radialCutoff_scale hr, Function.comp_apply]

theorem contDiff_cutoffPow {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (cutoffPow r) :=
  (contDiff_radialCutoff hr).pow 4

theorem hasCompactSupport_cutoffPow {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (cutoffPow r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * r)) fun x hx => by
    have : 2 * r ≤ ‖x‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    simp [cutoffPow, radialCutoff_eq_zero hr this]

/-- There is `c` with `|Δ(χ_r⁴)(x)| ≤ c/r²` for all `r > 0` and all `x`, where `χ_r⁴ = cutoffPow r`
is the fourth power of the radial cutoff `radialCutoff r`. -/
theorem abs_scalarSumSecondPartials_cutoffPow_le : ∃ c : ℝ, ∀ r, 0 < r → ∀ x,
    |FundSol.scalarSumSecondPartials (cutoffPow r) x| ≤ c / r ^ 2 := by
  obtain ⟨C, hC⟩ := ((contDiff_cutoffPow one_pos).continuous_iteratedFDeriv (m := 2)
    (by norm_cast)).bounded_above_of_compact_support
    ((hasCompactSupport_cutoffPow one_pos).iteratedFDeriv 2)
  refine ⟨3 * C, fun r hr x => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have key : ‖iteratedFDeriv ℝ 2 (cutoffPow r) x‖ ≤ C * r⁻¹ ^ 2 := by
    rw [cutoffPow_scale hr, ContinuousLinearMap.iteratedFDeriv_comp_right _
      (contDiff_cutoffPow one_pos) x (by norm_cast)]
    calc _ ≤ ‖iteratedFDeriv ℝ 2 (cutoffPow 1) ((r⁻¹ • ContinuousLinearMap.id ℝ Space) x)‖ *
          ∏ _i : Fin 2, ‖r⁻¹ • ContinuousLinearMap.id ℝ Space‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ C * r⁻¹ ^ 2 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) (norm_scaleMap_le hr) 2)
            (by positivity) hC0
  calc _ ≤ 3 * ‖iteratedFDeriv ℝ 2 (cutoffPow r) x‖ := abs_scalarSumSecondPartials_le _ _
    _ ≤ 3 * (C * r⁻¹ ^ 2) := by linarith
    _ = 3 * C / r ^ 2 := by rw [inv_pow, div_eq_mul_inv]; ring

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Convolution

/-- For `0 < r` and `y` in `ℝ³` with `2 * r < ‖y‖`, the derivative of `radialCutoff r` at `y` is
zero. The cutoff is zero on a neighbourhood of `y`. -/
theorem fderiv_cutoff_far {r : ℝ} (hr : 0 < r) {y : Space} (hy : 2 * r < ‖y‖) :
    fderiv ℝ (Breakdown.radialCutoff r) y = 0 := by
  have h : Breakdown.radialCutoff r =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact radialCutoff_eq_zero hr (le_of_lt hz)
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

/-- For `0 < r` and `y` in `ℝ³` with `‖y‖ < r`, the derivative of `radialCutoff r` at `y` is
zero. The cutoff is one on a neighbourhood of `y`. -/
theorem cut_fderiv_zero {r : ℝ} (hr : 0 < r) {y : Space} (hy : ‖y‖ < r) :
    fderiv ℝ (Breakdown.radialCutoff r) y = 0 := by
  have h : Breakdown.radialCutoff r =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact radialCutoff_eq_one hr (le_of_lt hz)
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

end

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal NNReal Convolution in
/-- For `0 < R`, if the derivative of `radialCutoff R` at a point `y` of `ℝ³` is not zero, then
`R ≤ ‖y‖` and `‖y‖ ≤ 2 * R`. The cutoff equals one near every point with `‖y‖ < R` and zero
near every point with `2 * R < ‖y‖`. -/
theorem fderiv_radialCutoff_ne {R : ℝ} (hR : 0 < R) {y : Breakdown.Space} (h : fderiv ℝ (Breakdown.radialCutoff R) y ≠ 0) :
    R ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R := by
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    apply h
    have he : Breakdown.radialCutoff R =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show y ∈ Metric.ball (0 : Breakdown.Space) R by simpa using hlt)]
        with z hz
      exact radialCutoff_eq_one hR (le_of_lt (by simpa using hz))
    rw [he.fderiv_eq]
    simp
  · by_contra hlt
    rw [not_le] at hlt
    apply h
    have hopen : IsOpen {z : Breakdown.Space | 2 * R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have he : Breakdown.radialCutoff R =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt] with z hz
      exact radialCutoff_eq_zero hR (le_of_lt hz)
    rw [he.fderiv_eq]
    simp

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- For `0 < r` and continuous fields `v` and `w` on `ℝ³`, the function
`x ↦ ‖w x‖ ^ 2 * inner ℝ (v x) (gradientAt (cutoffPow r) x)` is integrable. It is
continuous, and the gradient of `cutoffPow r` has compact support. -/
theorem integrable_transport {r : ℝ} (hr : 0 < r) {v w : Space → Space}
    (hv : Continuous v) (hw : Continuous w) :
    Integrable (fun x => ‖w x‖ ^ 2 * inner ℝ (v x) (Breakdown.gradientAt (Breakdown.cutoffPow r) x)) := by
  have hcd : ContDiff ℝ ∞ (Breakdown.cutoffPow r) := (contDiff_radialCutoff hr).pow 4
  have hcs : HasCompactSupport (Breakdown.cutoffPow r) :=
    (hasCompactSupport_radialCutoff hr).mono fun x hx h0 => hx (by simp [Breakdown.cutoffPow, h0])
  have hf := hcd.continuous_fderiv (by simp)
  have hG : Continuous (Breakdown.gradientAt (Breakdown.cutoffPow r)) := by
    show Continuous (fun x => ∑ i : Fin 3, fderiv ℝ (Breakdown.cutoffPow r) x (unitVector i) • unitVector i)
    exact continuous_finsetSum _ fun i _ => (hf.clm_apply continuous_const).smul continuous_const
  have hGs : HasCompactSupport (Breakdown.gradientAt (Breakdown.cutoffPow r)) :=
    (hcs.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp [Breakdown.gradientAt, h0])
  exact Continuous.integrable_of_hasCompactSupport ((hw.norm.pow 2).mul (hv.inner hG))
    (hGs.mono fun x hx h0 => hx (by simp [h0]))

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- If `0 < R` and `R ≤ r`, then `cutoffPow R x ≤ cutoffPow r x` for every `x` in `ℝ³`. The
smooth transition function is monotone, and `‖x‖ / r ≤ ‖x‖ / R`. -/
theorem cutoffPow_mono {R r : ℝ} (hR : 0 < R) (hRr : R ≤ r) (x : Space) :
    cutoffPow R x ≤ cutoffPow r x := by
  have h1 : ‖x‖ / r ≤ ‖x‖ / R := div_le_div_of_nonneg_left (norm_nonneg x) hR hRr
  have h2 : Breakdown.radialCutoff R x ≤ Breakdown.radialCutoff r x :=
    Real.smoothTransition.monotone (by linarith)
  exact pow_le_pow_left₀ (radialCutoff_nonneg R x) h2 4

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal NNReal Convolution in
/-- For a continuous field `w` on `ℝ³` in `L⁶`, the integral
`∫ y, ‖fderiv ℝ (radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2` tends to zero as `R` tends to infinity.
The derivative is at most `c / R` and vanishes unless `R ≤ ‖y‖ ≤ 2 * R`, and the bound
`a ^ 2 ≤ a ^ 6 / M ^ 2 + M` with `M = κ / R` leaves a tail of `∫ ‖w‖ ^ 6` and a term in `κ`. -/
theorem cutoffTail (w : Breakdown.Space → Breakdown.Space) (hw : Continuous w) (h6 : MemLp w 6 volume) :
    Tendsto (fun R : ℝ => ∫ y, ‖fderiv ℝ (Breakdown.radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := norm_fderiv_radialCutoff_le
  have h6' : MemLp w ((6 : ℕ) : ℝ≥0∞) volume := by exact_mod_cast h6
  have hI : Integrable (fun y => ‖w y‖ ^ 6) := h6'.integrable_norm_pow (by norm_num)
  set tail : ℝ → ℝ := fun R => ∫ y, {z : Breakdown.Space | R ≤ ‖z‖}.indicator (fun z => ‖w z‖ ^ 6) y with htail
  have hmeasS : ∀ R : ℝ, MeasurableSet {z : Breakdown.Space | R ≤ ‖z‖} := fun R =>
    measurableSet_le measurable_const measurable_norm
  have htl : Tendsto tail atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun R : ℝ => {z : Breakdown.Space | R ≤ ‖z‖}.indicator (fun z => ‖w z‖ ^ 6)) (f := fun _ => (0 : ℝ))
      (fun y => ‖w y‖ ^ 6)
      (Eventually.of_forall fun R => hI.aestronglyMeasurable.indicator (hmeasS R))
      (Eventually.of_forall fun R => ae_of_all _ fun y => by
        refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
      hI
      (ae_of_all _ fun y => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ‖y‖] with R hR
        have : y ∉ {z : Breakdown.Space | R ≤ ‖z‖} := by simpa using hR
        rw [Set.indicator_of_notMem this])
    simpa using this
  set V : ℝ := (volume : Measure Breakdown.Space).real (Metric.ball 0 1) with hV
  have hvol : ∀ R : ℝ, 0 < R → (volume : Measure Breakdown.Space).real (Metric.closedBall 0 (2 * R)) = (2 * R) ^ 3 * V := by
    intro R hR
    rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hV, measureReal_def]
  have hVpos : 0 ≤ V := measureReal_nonneg
  have hc0 : 0 ≤ c := by
    have := (norm_nonneg _).trans (hc 1 one_pos 0)
    simpa using this
  have hbound : ∀ κ : ℝ, 0 < κ → ∀ R : ℝ, 0 < R →
      ∫ y, ‖fderiv ℝ (Breakdown.radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2 ≤ c ^ 2 * tail R / κ ^ 2 + 8 * c ^ 2 * V * κ := by
    intro κ hκ R hR
    set M : ℝ := κ / R with hM
    have hM0 : 0 < M := by positivity
    have hcc : ContDiff ℝ ∞ (Breakdown.radialCutoff R) := contDiff_radialCutoff hR
    have hT : Integrable (fun y => ‖fderiv ℝ (Breakdown.radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2) := by
      refine Continuous.integrable_of_hasCompactSupport
        (((hcc.continuous_fderiv (by simp)).norm.pow 2).mul (hw.norm.pow 2)) ?_
      exact ((hasCompactSupport_radialCutoff hR).fderiv (𝕜 := ℝ)).mono fun y hy h0 => hy (by simp [h0])
    have hI1 : Integrable ({z : Breakdown.Space | R ≤ ‖z‖}.indicator (fun z => ‖w z‖ ^ 6)) :=
      hI.indicator (hmeasS R)
    have hI2 : Integrable ((Metric.closedBall (0 : Breakdown.Space) (2 * R)).indicator (fun _ => M)) :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (measure_closedBall_lt_top).ne)
    have hpt : ∀ y, ‖fderiv ℝ (Breakdown.radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2 ≤
        (c / R) ^ 2 * ({z : Breakdown.Space | R ≤ ‖z‖}.indicator (fun z => ‖w z‖ ^ 6) y / M ^ 2 +
          (Metric.closedBall (0 : Breakdown.Space) (2 * R)).indicator (fun _ => M) y) := by
      intro y
      by_cases h0 : fderiv ℝ (Breakdown.radialCutoff R) y = 0
      · rw [h0, norm_zero]
        have h1 : 0 ≤ {z : Breakdown.Space | R ≤ ‖z‖}.indicator (fun z => ‖w z‖ ^ 6) y :=
          Set.indicator_nonneg (fun _ _ => by positivity) _
        have h2 : 0 ≤ (Metric.closedBall (0 : Breakdown.Space) (2 * R)).indicator (fun _ => M) y :=
          Set.indicator_nonneg (fun _ _ => hM0.le) _
        have : 0 ≤ (c / R) ^ 2 * ({z : Breakdown.Space | R ≤ ‖z‖}.indicator (fun z => ‖w z‖ ^ 6) y / M ^ 2 +
          (Metric.closedBall (0 : Breakdown.Space) (2 * R)).indicator (fun _ => M) y) := by positivity
        simpa using this
      · obtain ⟨hy1, hy2⟩ := fderiv_radialCutoff_ne hR h0
        have hm1 : y ∈ {z : Breakdown.Space | R ≤ ‖z‖} := hy1
        have hm2 : y ∈ Metric.closedBall (0 : Breakdown.Space) (2 * R) := by simpa using hy2
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
        have hd : ‖fderiv ℝ (Breakdown.radialCutoff R) y‖ ^ 2 ≤ (c / R) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hc R hR y) 2
        have hs : ‖w y‖ ^ 2 ≤ ‖w y‖ ^ 6 / M ^ 2 + M := sq_le_pow_six_div_sq_add hM0
        exact mul_le_mul hd hs (by positivity) (by positivity)
    have hmono : ∫ y, ‖fderiv ℝ (Breakdown.radialCutoff R) y‖ ^ 2 * ‖w y‖ ^ 2 ≤
        ∫ y, (c / R) ^ 2 * ({z : Breakdown.Space | R ≤ ‖z‖}.indicator (fun z => ‖w z‖ ^ 6) y / M ^ 2 +
          (Metric.closedBall (0 : Breakdown.Space) (2 * R)).indicator (fun _ => M) y) :=
      integral_mono hT ((hI1.div_const (M ^ 2)).add hI2 |>.const_mul ((c / R) ^ 2)) hpt
    rw [integral_const_mul, integral_add (hI1.div_const (M ^ 2)) hI2, integral_div,
      integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, hvol R hR, smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    simp only [htail, hM]
    field_simp
    ring
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun R => lt_of_lt_of_le ha ?_, fun ε hε => ?_⟩
  · exact integral_nonneg fun y => by positivity
  · set κ : ℝ := ε / (16 * (c ^ 2 * V + 1)) with hκ
    have hκ0 : 0 < κ := by positivity
    have hκs : 8 * c ^ 2 * V * κ < ε / 2 := by
      rw [hκ]
      have hpos : 0 < 16 * (c ^ 2 * V + 1) := by positivity
      rw [show 8 * c ^ 2 * V * (ε / (16 * (c ^ 2 * V + 1))) = ε * (8 * (c ^ 2 * V)) / (16 * (c ^ 2 * V + 1)) by ring,
        div_lt_iff₀ hpos]
      nlinarith [mul_nonneg hc0 hc0, mul_nonneg (mul_nonneg hc0 hc0) hVpos]
    have hev : ∀ᶠ R in atTop, c ^ 2 * tail R / κ ^ 2 < ε / 2 := by
      have : Tendsto (fun R => c ^ 2 * tail R / κ ^ 2) atTop (𝓝 (c ^ 2 * 0 / κ ^ 2)) :=
        (htl.const_mul (c ^ 2)).div_const (κ ^ 2)
      rw [mul_zero, zero_div] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev, eventually_gt_atTop 0] with R hR hR0
    have := hbound κ hκ0 R hR0
    linarith

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- Let `v` be continuous on `[0, T] × ℝ³` with `∫ ‖v t‖² ≤ A` for `t ∈ [0, T]`, and let `θ` be smooth
with `‖D²θ(x)‖ ≤ C (1 + ‖x‖)⁻³`. Then `t ↦ stressPairing (v t) (v t) θ` is continuous on `[0, T]`.
-/
theorem continuousOn_stressPairing_self {T : ℝ} {v : ℝ → Breakdown.Space → Breakdown.Space}
    (hv : ContinuousOn (fun z : ℝ × Breakdown.Space => v z.1 z.2) (Icc 0 T ×ˢ univ))
    {A : ℝ} (hA : ∀ t ∈ Icc 0 T, ∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2) ≤ ENNReal.ofReal A)
    {θ : Breakdown.Space → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ 2 θ x‖ ≤ C * (1 + ‖x‖)⁻¹ ^ (2 + 1)) :
    ContinuousOn (fun t => stressPairing (v t) (v t) θ) (Icc 0 T) := by
  have hsec := FundSol.continuous_secondPartial_of_smooth hθ
  have hsecb := FundSol.abs_secondPartial_le_decay hC
  have hM : ∀ i j x, |FundSol.secondPartial θ i j x| ≤ |C| := fun i j x => by
    have h01 : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
    exact (hsecb i j x).trans (by
      calc |C| * (1 + ‖x‖)⁻¹ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h01 (abs_nonneg C)
        _ = |C| := mul_one _)
  have hvi : ∀ i, ContinuousOn (fun z : ℝ × Breakdown.Space => v z.1 z.2 i) (Icc 0 T ×ˢ univ) := fun i =>
    (EuclideanSpace.proj i : Breakdown.Space →L[ℝ] ℝ).continuous.comp_continuousOn hv
  have hH : ContinuousOn (fun z : ℝ × Breakdown.Space => FundSol.quadraticStress v θ z.1 z.2) (Icc 0 T ×ˢ univ) := by
    unfold FundSol.quadraticStress
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hvi i).mul (hvi j)).mul ((hsec i j).comp continuous_snd).continuousOn
  have hslice : ∀ t ∈ Icc 0 T, Continuous (v t) := fun t ht =>
    hv.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
  have hHt : ∀ t ∈ Icc 0 T, Continuous (FundSol.quadraticStress v θ t) := fun t ht =>
    hH.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
  have hsq : ∀ t ∈ Icc 0 T, Integrable (fun x => ‖v t x‖ ^ 2) := fun t ht =>
    ⟨((hslice t ht).norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)).2
        ((hA t ht).trans_lt ENNReal.ofReal_lt_top)⟩
  have hsqle : ∀ t ∈ Icc 0 T, ∫ x, ‖v t x‖ ^ 2 ≤ max A 0 := fun t ht => by
    calc ∫ x, ‖v t x‖ ^ 2 = (∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2)).toReal :=
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
            ((hslice t ht).norm.pow 2).aestronglyMeasurable
      _ ≤ (ENNReal.ofReal A).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA t ht)
      _ = max A 0 := ENNReal.toReal_ofReal'
  have hHint : ∀ t ∈ Icc 0 T, Integrable (FundSol.quadraticStress v θ t) := fun t ht =>
    ((hsq t ht).const_mul (9 * |C|)).mono' (hHt t ht).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact abs_quadratic_form_le (v t x) (fun i j => FundSol.secondPartial θ i j x)
          (fun i j => hM i j x))
  have hcut : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Integrable (fun x => Breakdown.radialCutoff ((n : ℝ) + 1) x * FundSol.quadraticStress v θ t x) :=
    fun n t ht => ((contDiff_radialCutoff (by positivity)).continuous.mul
      (hHt t ht)).integrable_of_hasCompactSupport
        ((hasCompactSupport_radialCutoff (by positivity)).mul_right)
  have htail : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x,
      |FundSol.quadraticStress v θ t x - Breakdown.radialCutoff ((n : ℝ) + 1) x * FundSol.quadraticStress v θ t x| ≤
        9 * (|C| * ((n : ℝ) + 2)⁻¹) * ‖v t x‖ ^ 2 := by
    intro n t _ x
    have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_cases hx : ‖x‖ ≤ (n : ℝ) + 1
    · rw [radialCutoff_eq_one hr hx, one_mul, sub_self, abs_zero]
      positivity
    · replace hx := not_le.1 hx
      have hb : |FundSol.quadraticStress v θ t x| ≤ 9 * (|C| * ((n : ℝ) + 2)⁻¹) * ‖v t x‖ ^ 2 := by
        refine abs_quadratic_form_le (v t x) (fun i j => FundSol.secondPartial θ i j x)
          (fun i j => (hsecb i j x).trans ?_)
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith))
          (abs_nonneg C)
      have h0 := radialCutoff_nonneg ((n : ℝ) + 1) x
      have h1 := radialCutoff_le_one ((n : ℝ) + 1) x
      have hχ : |1 - Breakdown.radialCutoff ((n : ℝ) + 1) x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [← one_sub_mul, abs_mul]
      calc |1 - Breakdown.radialCutoff ((n : ℝ) + 1) x| * |FundSol.quadraticStress v θ t x|
          ≤ 1 * (9 * (|C| * ((n : ℝ) + 2)⁻¹) * ‖v t x‖ ^ 2) :=
            mul_le_mul hχ hb (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hGn : ∀ n : ℕ, ContinuousOn
      (fun t => ∫ x, Breakdown.radialCutoff ((n : ℝ) + 1) x * FundSol.quadraticStress v θ t x) (Icc 0 T) := by
    intro n
    have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine continuousOn_integral_of_compact_support
      (f := fun t x => Breakdown.radialCutoff ((n : ℝ) + 1) x * FundSol.quadraticStress v θ t x)
      (hasCompactSupport_radialCutoff hr).isCompact
      (((contDiff_radialCutoff hr).continuous.comp continuous_snd).continuousOn.mul hH) ?_
    intro t x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hU : TendstoUniformlyOn
      (fun (n : ℕ) t => ∫ x, Breakdown.radialCutoff ((n : ℝ) + 1) x * FundSol.quadraticStress v θ t x)
      (fun t => ∫ x, FundSol.quadraticStress v θ t x) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (9 * |C| * max A 0 / ε)
    refine eventually_atTop.2 ⟨N, fun n hn t ht => ?_⟩
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hε] at hN
    have hK : 0 ≤ 9 * |C| * max A 0 := by positivity
    rw [Real.dist_eq, ← integral_sub (hHint t ht) (hcut n t ht)]
    calc |∫ x, (FundSol.quadraticStress v θ t x - Breakdown.radialCutoff ((n : ℝ) + 1) x * FundSol.quadraticStress v θ t x)|
        ≤ ∫ x, 9 * (|C| * ((n : ℝ) + 2)⁻¹) * ‖v t x‖ ^ 2 := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le ((hsq t ht).const_mul _)
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact htail n t ht x)
      _ = 9 * (|C| * ((n : ℝ) + 2)⁻¹) * ∫ x, ‖v t x‖ ^ 2 := integral_const_mul _ _
      _ ≤ 9 * (|C| * ((n : ℝ) + 2)⁻¹) * max A 0 :=
          mul_le_mul_of_nonneg_left (hsqle t ht) (by positivity)
      _ = (9 * |C| * max A 0) / ((n : ℝ) + 2) := by ring
      _ < ε := by
          rw [div_lt_iff₀ h2]
          nlinarith [mul_le_mul_of_nonneg_left hn' hε.le]
  show ContinuousOn (fun t => ∫ x, FundSol.quadraticStress v θ t x) (Icc 0 T)
  exact hU.continuousOn (Frequently.of_forall hGn)

end Breakdown
