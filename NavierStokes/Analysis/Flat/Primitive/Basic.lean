/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Flat.Cutoff

/-!
# Primitives of exponential-flat edges

The flat terminal primitives of Lemma A.9 are integrals `∫₀ˣ e^{-c/u²} u^{-j} b(u) du`. They are
defined with the smooth zero extension `edge` from `FlatCutoff`, so the integrand and the primitive
are smooth on the whole line and vanish for `x ≤ 0`. The expected scale `e^{-c/x²} x^{3-j}` is
defined without truncated natural subtraction. Smoothness of the primitive is a different statement
from smoothness of its quotient by this exponentially small scale; the quotient is the factor
treated in `FlatPrimitiveFactor`.

## Main definitions

* `integrand`, `primitive`: the flat integrand and its primitive from `0`.
* `scale`: the expected scale `e^{-c/x²} x^{3-j}`.

## Main results

* `primitive_hasDerivAt`: the primitive differentiates to the integrand.
* `primitive_of_nonpos`: the primitive vanishes for `x ≤ 0`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.9: the flat primitive and the scale `e^{-c/δ²} δ^{3-j}` of equation (A.47).
-/

public section

noncomputable section

open Filter Topology Set MeasureTheory Polynomial
open scoped ContDiff
open NavierStokes.FlatCutoff

namespace NavierStokes.FlatPrimitive

/-- The flat integrand `edge c u / u^j * b u`. -/
@[expose] def integrand (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  (edge c x / x ^ j) * b x

/-- The flat primitive `∫₀ˣ edge c u / u^j * b u du`. -/
@[expose] def primitive (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, integrand c j b u

/-- The expected factor `exp(-c/x²) x^(3-j)`, written without truncated
natural subtraction and defined smoothly at zero. -/
@[expose] def scale (c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (edge c x / x ^ j) * x ^ 3

/-- The flat integrand is continuous when `b` is. -/
theorem integrand_continuous {c : ℝ} (hc : 0 < c) (j : ℕ)
    {b : ℝ → ℝ} (hb : Continuous b) : Continuous (integrand c j b) :=
  ((edge_div_pow_contDiff hc j : ContDiff ℝ ∞ _).continuous).mul hb

/-- The fundamental theorem of calculus for the flat primitive. -/
theorem primitive_hasDerivAt {c : ℝ} (hc : 0 < c) (j : ℕ)
    {b : ℝ → ℝ} (hb : Continuous b) (x : ℝ) :
    HasDerivAt (primitive c j b) (integrand c j b x) x :=
  have hf := integrand_continuous hc j hb
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The flat primitive vanishes for `x ≤ 0`. -/
theorem primitive_of_nonpos (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x : ℝ} (hx : x ≤ 0) : primitive c j b x = 0 := by
  rw [primitive, intervalIntegral.integral_congr (g := 0) fun u hu ↦ by
    simp [integrand, edge_of_nonpos c (uIcc_of_ge hx ▸ hu).2]]
  exact intervalIntegral.integral_zero

/-- The derivative of the flat edge is `2c edge c x / x³`. -/
theorem edge_hasDerivAt {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (edge c) (2 * c * edge c x / x ^ 3) x := by
  have h := polynomialEdge_hasDerivAt hc (1 : ℝ[X]) x
  rw [polynomialEdge_one] at h
  convert! h using 1
  simp [polynomialEdge, derivativePolynomial, div_eq_mul_inv, inv_pow]
  ring

end NavierStokes.FlatPrimitive
