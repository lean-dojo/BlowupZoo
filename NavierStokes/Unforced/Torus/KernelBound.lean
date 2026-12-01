/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.Basic
public import NavierStokes.Unforced.Torus.StatementsAnalysis
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The bilinear kernel on the torus is bounded by C τ^(-3/4)

The Duhamel integral on the torus converges in `V` because `‖kernel τ‖ ≤ C τ^(-3/4)` for
`0 < τ ≤ 1`, and here this bound is derived from a trilinear estimate. The main result is
`Breakdown.Periodic.kernelSharpBound`: if `TrilinearBound` holds, then there is `C > 0` with
`‖kernel τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1`; the proof gives four times the constant of the trilinear
bound. `NavierStokes.Unforced.Torus.Reduction` closes it as
`Breakdown.Periodic.kernelSharpBound_holds`, and `NavierStokes.Unforced.Frac.TorusKernelBound`
reuses `Breakdown.Periodic.Internal.KernelEstimate.inner_term`.

## Motivation

The mild theory on the torus rests on the bound `‖kernel τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1`,
which makes the Duhamel integral converge in the space `V`. This module derives it from a
trilinear estimate, the proposition `Breakdown.Periodic.KernelSharpBound`. Every step of the
torus chain (question `unforced`) that uses the step frames depends on it.

## The idea

The trilinear bound says
`|∑ₖ ⟨φ(k), a(u, v)(k)⟩| ≤ C ‖u‖ ‖v‖ (∑ₖ |φ(k)|²)^(1/4) (∑ₖ w(k) |φ(k)|²)^(1/4)` for the
advection coefficients `a(u, v)` and the weight `w(k) = 1 + 4π²|k|²`. Take
`φ(k) = -½ w(k) e^(-4π²|k|²τ) c(k)`, where `c(k)` are the coefficients of
`N = kernel τ u u`. Then the sum on the left is `½ ‖N‖²`. For `0 < τ ≤ 1`,
`w e^(-8π²|k|²τ) ≤ 1/τ` and `w² e^(-8π²|k|²τ) ≤ 1/τ²`, so `∑ |φ|² ≤ τ⁻¹ ‖N‖²` and
`∑ w |φ|² ≤ τ⁻² ‖N‖²`. Hence `½ ‖N‖² ≤ C ‖u‖² τ^(-3/4) ‖N‖`, that is
`‖kernel τ u u‖ ≤ 2 C τ^(-3/4) ‖u‖²`. The kernel is symmetric, so polarization gives the
bound of the bilinear operator, with the constant `4C`.

## Main results

* **all** `Breakdown.Periodic.kernelSharpBound`: the proposition `TrilinearBound` gives a
  constant `C > 0` with `‖kernel τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1`.
* **all** `Breakdown.Periodic.Internal.KernelEstimate.norm_kernel_diag_le`: from the
  trilinear bound with the constant `C`, `‖kernel τ u u‖ ≤ 2 C τ^(-3/4) ‖u‖²` for
  `0 < τ ≤ 1`.
* **definition** `Breakdown.Periodic.Internal.KernelEstimate.testSeq`: the test sequence
  `φ(k) = -½ w(k) e^(-4π²|k|²τ) c(k)`.
* **general lemma** `Breakdown.Periodic.Internal.KernelEstimate.heat_ineq`: for `0 < τ ≤ 1`,
  `τ w(k) h(k)² ≤ h(k)` and `τ² w(k)² h(k)² ≤ 1`, with `h(k) = heatFactor τ k`.
* **general lemma** `Breakdown.Periodic.Internal.KernelEstimate.testSeq_sq_le`,
  `Breakdown.Periodic.Internal.KernelEstimate.weight_testSeq_sq_le`: the two bounds on the
  test sequence.
* **general lemma** `Breakdown.Periodic.Internal.KernelEstimate.inner_term`: the identity that makes
  the tested sum equal to `½ ‖N‖²`, for one coefficient.
* and further lemmas on the weight, the heat factor, the test sequence and inner products of
  coefficients.

## Relations

The two propositions are defined in `NavierStokes.Unforced.Torus.StatementsAnalysis`.
That the heat factors are summable over the lattice for `τ > 0` is
`Breakdown.Periodic.Internal.summable_heat` of `NavierStokes.Unforced.Torus.Lattice`.
`Breakdown.Periodic.trilinearBound` proves the hypothesis, and
`NavierStokes.Unforced.Torus.Reduction` closes the result as
`Breakdown.Periodic.kernelSharpBound_holds`. The bound is an argument of
`Breakdown.Periodic.stepFrame` and a hypothesis of `Breakdown.Periodic.mildUniqueness`,
`Breakdown.Periodic.smoothPeriodicIsMild` and `Breakdown.Periodic.forcedPeriodicIsMild`. The
fractional analogue `NavierStokes.Unforced.Frac.TorusKernelBound` reuses the internal lemmas.

The module uses the shared lemmas `PDE.Analysis.opNorm_le_of_symm_of_diag_le` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing inside the module: the implication is proved as stated. The trilinear bound is proved
in `NavierStokes.Unforced.Torus.Trilinear`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace Internal.KernelEstimate

theorem heatFactor_le_one (τ : ℝ) (k : Lattice) : heatFactor τ k ≤ 1 :=
  (le_abs_self _).trans (abs_heatFactor_le τ k)

/-- For `0 < τ ≤ 1`, `τ w(k) h(k)² ≤ h(k)` and `τ² w(k)² h(k)² ≤ 1`, with `w(k) = weight k` and
`h(k) = heatFactor τ k`. -/
theorem heat_ineq {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (k : Lattice) :
    τ * (weight k * heatFactor τ k ^ 2) ≤ heatFactor τ k ∧
      τ ^ 2 * (weight k ^ 2 * heatFactor τ k ^ 2) ≤ 1 := by
  rw [heatFactor, max_eq_left hτ.le, Real.exp_neg, weight]
  set r := 4 * π ^ 2 * ‖freq k‖ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  set E := Real.exp (r * τ) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : r * τ + 1 ≤ E := Real.add_one_le_exp _
  have h2 : τ * (1 + r) ≤ E := by nlinarith
  have h3 : τ * (1 + r) * E⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hE0]
    exact h2
  have h4 : 0 ≤ E⁻¹ := inv_nonneg.mpr hE0.le
  have h5 : 0 ≤ τ * (1 + r) * E⁻¹ := by positivity
  constructor
  · calc τ * ((1 + r) * E⁻¹ ^ 2) = (τ * (1 + r) * E⁻¹) * E⁻¹ := by ring
      _ ≤ 1 * E⁻¹ := mul_le_mul_of_nonneg_right h3 h4
      _ = E⁻¹ := one_mul _
  · calc τ ^ 2 * ((1 + r) ^ 2 * E⁻¹ ^ 2) = (τ * (1 + r) * E⁻¹) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ h5 h3

theorem weight_heat_le_div {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (k : Lattice) :
    weight k * heatFactor τ k ^ 2 ≤ heatFactor τ k / τ := by
  rw [le_div_iff₀ hτ, mul_comm]
  exact (heat_ineq hτ hτ1 k).1

theorem weight_heat_le_inv {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (k : Lattice) :
    weight k * heatFactor τ k ^ 2 ≤ τ⁻¹ := by
  have := weight_heat_le_div hτ hτ1 k
  rw [inv_eq_one_div]
  exact this.trans (div_le_div_of_nonneg_right (heatFactor_le_one τ k) hτ.le)

theorem weight_sq_heat_le_inv {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (k : Lattice) :
    weight k ^ 2 * heatFactor τ k ^ 2 ≤ (τ ^ 2)⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (by positivity), mul_comm]
  exact (heat_ineq hτ hτ1 k).2

theorem inner_latVec_self (k : Lattice) :
    inner ℂ (latVec k) (latVec k) = ((‖freq k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← divPairing_eq_inner, divPairing, norm_freq_sq]
  push_cast
  simp [latVec, sq]

theorem inner_divFree_self (k : Lattice) (x : Coef) :
    inner ℂ (divFree k x) x = ((‖divFree k x‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · rw [divFree, ite_eq_left hk, inner_self_eq_norm_sq_to_K]
    simp
  · have hn : ((‖freq k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Breakdown.Periodic.Internal.freq_ne_zero hk)
    have hP : divFree k x = x - (divPairing k x / ((‖freq k‖ ^ 2 : ℝ) : ℂ)) • latVec k := by
      rw [divFree, ite_eq_right hk]
    have hl : inner ℂ (latVec k) (divFree k x) = 0 := by
      rw [hP, inner_sub_right, inner_smul_right, inner_latVec_self, ← divPairing_eq_inner,
        div_mul_cancel₀ _ hn, sub_self]
    have hl' : inner ℂ (divFree k x) (latVec k) = 0 := by
      rw [← inner_conj_symm, hl, map_zero]
    have hx : x = divFree k x + (divPairing k x / ((‖freq k‖ ^ 2 : ℝ) : ℂ)) • latVec k := by
      rw [hP, sub_add_cancel]
    calc inner ℂ (divFree k x) x
        = inner ℂ (divFree k x) (divFree k x + (divPairing k x / ((‖freq k‖ ^ 2 : ℝ) : ℂ)) • latVec k) :=
          congrArg _ hx
      _ = inner ℂ (divFree k x) (divFree k x) := by
          rw [inner_add_right, inner_smul_right, hl', mul_zero, add_zero]
      _ = _ := by
          rw [inner_self_eq_norm_sq_to_K]
          simp

/-- For real `wt`, `s`, a lattice point `k` and a coefficient `a`, `⟨(wt s) • (s • divFree k (a +
a)), a⟩ = ½ wt ‖s • divFree k (a + a)‖²`. For one coefficient, this is the identity that makes the
tested sum of the kernel bound equal to `½ ‖N‖²`, with `N = kernel τ u u`. -/
theorem inner_term (wt s : ℝ) (k : Lattice) (a : Coef) :
    inner ℂ ((wt * s) • (s • divFree k (a + a))) a =
      (((1 / 2) * (wt * ‖s • divFree k (a + a)‖ ^ 2) : ℝ) : ℂ) := by
  have h2 : inner ℂ ((wt * s) • (s • divFree k (a + a))) (a + a) =
      ((wt * ‖s • divFree k (a + a)‖ ^ 2 : ℝ) : ℂ) := by
    rw [real_smul_eq_ofReal_smul_coef (wt * s), real_smul_eq_ofReal_smul_coef s,
      inner_smul_left, inner_smul_left, inner_divFree_self, Complex.conj_ofReal, Complex.conj_ofReal,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  rw [inner_add_right] at h2
  have e : inner ℂ ((wt * s) • (s • divFree k (a + a))) a =
      (1 / 2 : ℂ) * (inner ℂ ((wt * s) • (s • divFree k (a + a))) a +
        inner ℂ ((wt * s) • (s • divFree k (a + a))) a) := by ring
  rw [e, h2]
  push_cast
  ring

/-- The test sequence `φ(k) = -½ weight k · heatFactor τ k · c k` of the kernel bound, for a
sequence of coefficients `c`. -/
def testSeq (τ : ℝ) (c : Lattice → Coef) (k : Lattice) : Coef :=
  (weight k * (-(1 / 2) * heatFactor τ k)) • c k

theorem norm_testSeq (τ : ℝ) (c : Lattice → Coef) (k : Lattice) :
    ‖testSeq τ c k‖ = (1 / 2) * weight k * heatFactor τ k * ‖c k‖ := by
  have h0 : 0 ≤ (1 / 2) * weight k * heatFactor τ k :=
    mul_nonneg (mul_nonneg (by norm_num) (weight_pos k).le) (Breakdown.Periodic.Internal.heatFactor_nonneg τ k)
  rw [testSeq, norm_smul, Real.norm_eq_abs,
    show weight k * (-(1 / 2) * heatFactor τ k) = -((1 / 2) * weight k * heatFactor τ k) by ring,
    abs_neg, abs_of_nonneg h0]

theorem norm_testSeq_sq (τ : ℝ) (c : Lattice → Coef) (k : Lattice) :
    ‖testSeq τ c k‖ ^ 2 = (1 / 4) * (weight k * heatFactor τ k ^ 2) * (weight k * ‖c k‖ ^ 2) := by
  rw [norm_testSeq]
  ring

theorem summable_norm_testSeq {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (c : Lattice → Coef)
    (hc : Summable (fun k => weight k * ‖c k‖ ^ 2)) :
    Summable (fun k => ‖testSeq τ c k‖) := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((((Breakdown.Periodic.Internal.summable_heat hτ).div_const τ).mul_left (1 / 4)).add (hc.mul_left (1 / 4)))
  have h1 := weight_heat_le_div hτ hτ1 k
  have hw := (weight_pos k).le
  have h2 := mul_nonneg hw (sq_nonneg (heatFactor τ k - ‖c k‖))
  rw [norm_testSeq]
  nlinarith

theorem testSeq_sq_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (c : Lattice → Coef) (k : Lattice) :
    ‖testSeq τ c k‖ ^ 2 ≤ τ⁻¹ * (weight k * ‖c k‖ ^ 2) := by
  have h1 := weight_heat_le_inv hτ hτ1 k
  have hX : 0 ≤ weight k * ‖c k‖ ^ 2 := mul_nonneg (weight_pos k).le (sq_nonneg _)
  have hi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  rw [norm_testSeq_sq]
  nlinarith [mul_le_mul_of_nonneg_right h1 hX]

theorem weight_testSeq_sq_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (c : Lattice → Coef)
    (k : Lattice) :
    weight k * ‖testSeq τ c k‖ ^ 2 ≤ (τ ^ 2)⁻¹ * (weight k * ‖c k‖ ^ 2) := by
  have h1 := weight_sq_heat_le_inv hτ hτ1 k
  have hX : 0 ≤ weight k * ‖c k‖ ^ 2 := mul_nonneg (weight_pos k).le (sq_nonneg _)
  have hi : 0 ≤ (τ ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
  have e : weight k * ‖testSeq τ c k‖ ^ 2 =
      (1 / 4) * (weight k ^ 2 * heatFactor τ k ^ 2) * (weight k * ‖c k‖ ^ 2) := by
    rw [norm_testSeq_sq]
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h1 hX]

/-- On the diagonal, `‖kernel τ u u‖ ≤ 2 C τ^(-3/4) ‖u‖²` for `0 < τ ≤ 1`. Here `C > 0` is a
constant with which the trilinear bound holds for all `u`, `v` in `V` and all test sequences `φ`
with the two summability conditions. The proof tests the bound with `testSeq τ c`, where `c` are the
coefficients of `N = kernel τ u u`: the tested sum is `½ ‖N‖²` and the two sums on the right are at
most `τ⁻¹ ‖N‖²` and `τ⁻² ‖N‖²`, so `½ ‖N‖² ≤ C ‖u‖² τ^(-3/4) ‖N‖`. -/
theorem norm_kernel_diag_le (C : ℝ) (hC : 0 < C)
    (hT : ∀ (u v : V) (φ : Lattice → Coef),
      Summable (fun k => ‖φ k‖) → Summable (fun k => weight k * ‖φ k‖ ^ 2) →
      ‖∑' k, inner ℂ (φ k) (advCoef u v k)‖ ≤
        C * ‖u‖ * ‖v‖ * (∑' k, ‖φ k‖ ^ 2) ^ (1 / 4 : ℝ) *
          (∑' k, weight k * ‖φ k‖ ^ 2) ^ (1 / 4 : ℝ))
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (u : V) :
    ‖kernel τ u u‖ ≤ 2 * (C * τ ^ (-(3 / 4 : ℝ))) * ‖u‖ ^ 2 := by
  have hXs := summable_weight_coeff (kernel τ u u)
  have hN := norm_sq_eq_tsum (kernel τ u u)
  have hterm : ∀ k, inner ℂ (testSeq τ (coeff (kernel τ u u)) k) (advCoef u u k) =
      (((1 / 2) * (weight k * ‖coeff (kernel τ u u) k‖ ^ 2) : ℝ) : ℂ) := by
    intro k
    rw [testSeq, coeff_kernel τ hτ u u k]
    exact inner_term _ _ _ _
  have hsum : ∑' k, inner ℂ (testSeq τ (coeff (kernel τ u u)) k) (advCoef u u k) =
      (((1 / 2) * ‖kernel τ u u‖ ^ 2 : ℝ) : ℂ) := by
    rw [tsum_congr hterm, ← Complex.ofReal_tsum, tsum_mul_left, hN]
  have hb := hT u u (testSeq τ (coeff (kernel τ u u)))
    (summable_norm_testSeq hτ hτ1 _ hXs)
    ((hXs.mul_left (τ ^ 2)⁻¹).of_nonneg_of_le
      (fun k => mul_nonneg (weight_pos k).le (sq_nonneg _))
      (fun k => weight_testSeq_sq_le hτ hτ1 _ k))
  rw [hsum, Complex.norm_of_nonneg (by positivity)] at hb
  have hN0 : 0 ≤ ‖kernel τ u u‖ := norm_nonneg _
  have hS1 : ∑' k, ‖testSeq τ (coeff (kernel τ u u)) k‖ ^ 2 ≤ τ⁻¹ * ‖kernel τ u u‖ ^ 2 := by
    rw [hN, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k => testSeq_sq_le hτ hτ1 _ k)
      ((hXs.mul_left τ⁻¹).of_nonneg_of_le (fun k => sq_nonneg _)
        (fun k => testSeq_sq_le hτ hτ1 _ k)) (hXs.mul_left τ⁻¹)
  have hS2 : ∑' k, weight k * ‖testSeq τ (coeff (kernel τ u u)) k‖ ^ 2 ≤ (τ ^ 2)⁻¹ * ‖kernel τ u u‖ ^ 2 := by
    rw [hN, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k => weight_testSeq_sq_le hτ hτ1 _ k)
      ((hXs.mul_left (τ ^ 2)⁻¹).of_nonneg_of_le
        (fun k => mul_nonneg (weight_pos k).le (sq_nonneg _))
        (fun k => weight_testSeq_sq_le hτ hτ1 _ k)) (hXs.mul_left (τ ^ 2)⁻¹)
  have hS1' := Real.rpow_le_rpow (tsum_nonneg (fun k => sq_nonneg _)) hS1
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hS2' := Real.rpow_le_rpow
    (tsum_nonneg (fun k => mul_nonneg (weight_pos k).le (sq_nonneg _))) hS2
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hprod := mul_le_mul hS1' hS2' (Real.rpow_nonneg
    (tsum_nonneg (fun k => mul_nonneg (weight_pos k).le (sq_nonneg _))) _)
    (Real.rpow_nonneg (by positivity) _)
  rw [inv_mul_sq_rpow_quarter_mul hτ hN0] at hprod
  have hK0 : 0 ≤ C * ‖u‖ * ‖u‖ := by positivity
  have hmain : (1 / 2) * ‖kernel τ u u‖ ^ 2 ≤
      (C * ‖u‖ * ‖u‖ * τ ^ (-(3 / 4 : ℝ))) * ‖kernel τ u u‖ := by
    calc (1 / 2) * ‖kernel τ u u‖ ^ 2 ≤ _ := hb
      _ = C * ‖u‖ * ‖u‖ * ((∑' k, ‖testSeq τ (coeff (kernel τ u u)) k‖ ^ 2) ^ (1 / 4 : ℝ) *
            (∑' k, weight k * ‖testSeq τ (coeff (kernel τ u u)) k‖ ^ 2) ^ (1 / 4 : ℝ)) := by
          ring
      _ ≤ C * ‖u‖ * ‖u‖ * (τ ^ (-(3 / 4 : ℝ)) * ‖kernel τ u u‖) :=
          mul_le_mul_of_nonneg_left hprod hK0
      _ = (C * ‖u‖ * ‖u‖ * τ ^ (-(3 / 4 : ℝ))) * ‖kernel τ u u‖ := by ring
  have hτp : 0 < τ ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hτ _
  have h2 := le_two_mul_of_half_sq_le (by positivity) hmain
  calc ‖kernel τ u u‖ ≤ 2 * (C * ‖u‖ * ‖u‖ * τ ^ (-(3 / 4 : ℝ))) := h2
    _ = 2 * (C * τ ^ (-(3 / 4 : ℝ))) * ‖u‖ ^ 2 := by ring

end Internal.KernelEstimate

open Internal.KernelEstimate in
/-- If `TrilinearBound` holds, there is `C > 0` with `‖kernel τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1`. The
proof takes the constant `C₀` of the trilinear bound, gets `‖kernel τ u u‖ ≤ 2 C₀ τ^(-3/4) ‖u‖²`
from `Breakdown.Periodic.Internal.KernelEstimate.norm_kernel_diag_le`, and polarizes with
`PDE.Analysis.opNorm_le_of_symm_of_diag_le`, since the kernel is symmetric, which gives `C = 4 C₀`.
-/
theorem kernelSharpBound (hT : TrilinearBound) : KernelSharpBound := by
  obtain ⟨C, hC, hT⟩ := hT
  refine ⟨4 * C, by positivity, fun τ hτ hτ1 => ?_⟩
  have hD : 0 ≤ 2 * (C * τ ^ (-(3 / 4 : ℝ))) := by
    have := Real.rpow_pos_of_pos hτ (-(3 / 4 : ℝ))
    positivity
  have := opNorm_le_of_symm_of_diag_le (kernel_symm τ) hD (fun u => norm_kernel_diag_le C hC hT hτ hτ1 u)
  linarith

end Breakdown.Periodic
