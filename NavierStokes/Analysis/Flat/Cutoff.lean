/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# A concrete smooth exponential-flat edge

The proof of the leading profile theorem (Section 4.6, part (iv)) and the flat primitives of Lemma
A.9 use cutoffs that vanish like `exp (-c / x²)` at an edge. For `c > 0` that function is defined on
`x > 0` and extended by zero on `x ≤ 0`. The proof works with the products `p (x⁻¹) * edge c x` for
real polynomials `p`, a family closed under differentiation whose members all tend to zero at the
edge. The cutoff is smooth, every derivative vanishes at zero, the quotients by natural powers of
`x` are smooth, and dividing by a slower edge gives again an edge, `edge c / edge d = edge (c - d)`.

## Main definitions

* `edge`: the function `exp (-c / x²)` on `x > 0`, extended by zero.
* `polynomialEdge`: the products `p (x⁻¹) * edge c x`.

## Main results

* `edge_contDiff`: the edge is smooth.
* `weighted_iteratedDeriv_tendsto_zero`: every derivative divided by a power of `x` tends to zero.
* `edge_div_pow_contDiff`: the quotients by natural powers of `x` are smooth.
* `edge_div_edge`: the quotient identity for a slower edge.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 4.6: the flat factors `exp(-c/y²)` of the weight `ζ` in the proof of Theorem 4.6(iv); the
  integrand of equation (A.47).
-/

public section

noncomputable section

open Filter Topology Polynomial

namespace NavierStokes.FlatCutoff

/-- The one-sided Gaussian-flat edge used as a scalar model in Section 4.6. -/
@[expose] def edge (c x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.exp (-c / x ^ 2)

/-- The edge vanishes on `x ≤ 0`. -/
theorem edge_of_nonpos (c : ℝ) {x : ℝ} (hx : x ≤ 0) : edge c x = 0 := by cas

/-- The edge vanishes at zero. -/
@[simp] theorem edge_zero (c : ℝ) : edge c 0 = 0 := edge_of_nonpos c le_rfl

/-- On `x > 0` the edge is `exp (-c / x²)`. -/
theorem edge_of_pos (c : ℝ) {x : ℝ} (hx : 0 < x) :
    edge c x = Real.exp (-c / x ^ 2) := by cas

/-- The edge is nonnegative. -/
theorem edge_nonneg (c x : ℝ) : 0 ≤ edge c x := by cas

/-- The edge is positive on `x > 0`. -/
theorem edge_pos (c : ℝ) {x : ℝ} (hx : 0 < x) : 0 < edge c x :=
  edge_of_pos c hx ▸ Real.exp_pos _

/-- For `c ≥ 0` the edge is at most one. -/
theorem edge_le_one {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : edge c x ≤ 1 := by
  by_cases hx : x ≤ 0
  · simp [edge_of_nonpos c hx]
  · rw [edge_of_pos c (lt_of_not_ge hx)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg x))

/-- For `c ≥ 0` the edge is monotone. -/
theorem edge_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (edge c) := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [edge_of_nonpos c hx]
    exact edge_nonneg c y
  · have hx0 : 0 < x := lt_of_not_ge hx
    rw [edge_of_pos c hx0, edge_of_pos c (hx0.trans_le hxy)]
    apply Real.exp_le_exp.mpr
    have hd := div_le_div_of_nonneg_left hc (sq_pos_of_pos hx0) (by nlinarith : x ^ 2 ≤ y ^ 2)
    simpa only [neg_div] using neg_le_neg hd

/-- Near zero, the square-inverse exponential is bounded by Mathlib's
already-constructed smooth inverse exponential. -/
private theorem edge_le_glue {c x : ℝ} (hxc : x ≤ c) :
    edge c x ≤ expNegInvGlue x := by
  by_cases hx : x ≤ 0
  · rw [edge_of_nonpos c hx, expNegInvGlue.zero_of_nonpos hx]
  · have hx' : 0 < x := lt_of_not_ge hx
    rw [edge_of_pos c hx']
    simp only [expNegInvGlue, ite_eq_right hx]
    apply Real.exp_le_exp.mpr
    have hi : x⁻¹ ≤ c / x ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hx')).2
      calc
        x⁻¹ * x ^ 2 = x := by field_simp
        _ ≤ c := hxc
    simpa only [neg_div] using neg_le_neg hi

/-- A family containing the edge and every inverse-power weighted edge. -/
@[expose] def polynomialEdge (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x⁻¹ * edge c x

/-- Every member of the polynomial family vanishes at zero. -/
@[simp] theorem polynomialEdge_zero (c : ℝ) (p : ℝ[X]) :
    polynomialEdge c p 0 = 0 := by simp [polynomialEdge]

/-- Every polynomial in the inverse coordinate is defeated by this
edge exponential. The limit is two-sided and includes the zero extension. -/
private theorem polynomialEdge_tendsto_zero {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    Tendsto (polynomialEdge c p) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm'
    (a := fun x : ℝ ↦ ‖p.eval x⁻¹ * expNegInvGlue x‖)
  · filter_upwards [gt_mem_nhds hc] with x hxc
    simp only [polynomialEdge, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (edge_nonneg c x), abs_of_nonneg (expNegInvGlue.nonneg x)]
    exact mul_le_mul_of_nonneg_left (edge_le_glue hxc.le) (abs_nonneg _)
  · simpa only [norm_zero] using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm

/-- The polynomial transformation induced by differentiating an inverse
polynomial times the edge: `2 c X³ p - X² p'`. -/
@[expose] def derivativePolynomial (c : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (2 * c) * X ^ 3 * p - X ^ 2 * p.derivative

/-- Differentiating `p (x⁻¹) * edge c x` gives the member for the derivative polynomial. -/
theorem polynomialEdge_hasDerivAt {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (polynomialEdge c p)
      (polynomialEdge c (derivativePolynomial c p) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [polynomialEdge, edge_of_nonpos c hx.le, mul_zero]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [polynomialEdge, edge_of_nonpos c hy.le]
  · rw [polynomialEdge_zero, hasDerivAt_iff_tendsto_slope]
    refine ((polynomialEdge_tendsto_zero hc (p * X)).mono_left inf_le_left).congr ?_
    intro x
    simp [slope_def_field, polynomialEdge, div_eq_mul_inv, mul_right_comm]
  · have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x :=
      hasDerivAt_inv hx.ne'
    have hpoly := (p.hasDerivAt x⁻¹).comp x hinv
    have hexp := (((hinv.pow 2).const_mul (-c)).exp)
    have hprod := hpoly.mul hexp
    convert! hprod.congr_of_eventuallyEq ?_ using 1
    · simp [polynomialEdge, derivativePolynomial, edge_of_pos c hx, inv_pow,
        div_eq_mul_inv]
      ring
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [polynomialEdge, edge_of_pos c hy, div_eq_mul_inv, inv_pow]

/-- Every member of the polynomial family is differentiable. -/
private theorem polynomialEdge_differentiable {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    Differentiable ℝ (polynomialEdge c p) :=
  fun x ↦ (polynomialEdge_hasDerivAt hc p x).differentiableAt

/-- The full inverse-polynomial family is smooth, including at the edge. -/
private theorem polynomialEdge_contDiff {c : ℝ} (hc : 0 < c) (p : ℝ[X]) {n : ℕ∞} :
    ContDiff ℝ n (polynomialEdge c p) := by
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  induction m generalizing p with
  | zero => exact contDiff_zero.2 (polynomialEdge_differentiable hc p).continuous
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨polynomialEdge_differentiable hc p, by simp, ?_⟩
    convert! ih (derivativePolynomial c p) using 2
    funext x
    exact (polynomialEdge_hasDerivAt hc p x).deriv

/-- The member for the constant polynomial `1` is the edge itself. -/
@[simp] theorem polynomialEdge_one (c : ℝ) : polynomialEdge c 1 = edge c := by
  funext x
  simp [polynomialEdge]

/-- The concrete one-sided exponential edge is `C^∞`. -/
theorem edge_contDiff {c : ℝ} (hc : 0 < c) {n : ℕ∞} : ContDiff ℝ n (edge c) :=
  polynomialEdge_one c ▸ polynomialEdge_contDiff hc 1

/-- The explicit derivative polynomial after `m` differentiations. -/
def jetPolynomial (c : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | m + 1 => derivativePolynomial c (jetPolynomial c p m)

/-- The `m`-th derivative of a member is the member for the `m`-th jet polynomial. -/
theorem iteratedDeriv_polynomialEdge {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (polynomialEdge c p) = polynomialEdge c (jetPolynomial c p m) := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (polynomialEdge_hasDerivAt hc (jetPolynomial c p m) x).deriv

/-- Division by an arbitrary natural power stays inside the smooth family. -/
theorem polynomialEdge_div_pow (c : ℝ) (p : ℝ[X]) (loss : ℕ) :
    (fun x ↦ polynomialEdge c p x / x ^ loss) = polynomialEdge c (p * X ^ loss) := by
  funext x
  simp [polynomialEdge, div_eq_mul_inv, inv_pow, mul_assoc, mul_comm]

/-- The total quotient, with value zero at the origin, is smooth. -/
theorem edge_div_pow_contDiff {c : ℝ} (hc : 0 < c) (loss : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (fun x ↦ edge c x / x ^ loss) := by
  rw [← polynomialEdge_one c, polynomialEdge_div_pow]
  exact polynomialEdge_contDiff hc _

/-- Every derivative of the edge, divided by any natural power of `x`, tends to zero at the edge. -/
theorem weighted_iteratedDeriv_tendsto_zero {c : ℝ} (hc : 0 < c) (m loss : ℕ) :
    Tendsto (fun x ↦ iteratedDeriv m (edge c) x / x ^ loss) (𝓝 0) (𝓝 0) := by
  rw [← polynomialEdge_one c, iteratedDeriv_polynomialEdge hc 1 m,
    polynomialEdge_div_pow]
  exact polynomialEdge_tendsto_zero hc _

/-- Exponential flat factors can also be divided when a positive exponential
margin remains. This identity includes the common zero region. -/
theorem edge_div_edge (c d : ℝ) :
    (fun x ↦ edge c x / edge d x) = edge (c - d) := by
  funext x
  by_cases hx : x ≤ 0
  · simp [edge, hx]
  · simp only [edge, ite_eq_right hx, ← Real.exp_sub]
    congr 1
    ring

end NavierStokes.FlatCutoff
