/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StOperator
import PDE.Analysis.Complex.Definitions

/-!
# The Fourier symbol of `(-Δ)^α` is `(2π|ξ|)^{2α}`, from three statements

## Motivation

The library defines `(-Δ)^α` by a singular integral in physical space, and the realization in
the space `Freq.X` works with the multiplier `(2π|ξ|)^{2α}`. This module joins the two for
Schwartz fields. It serves the realization of the fractional equations, in the analogue with
fractional dissipation (question `unforced`). The cell layer of the unforced equations also
reaches it.

## The idea

After the exchange of the transform with the integral over `z`, the transform of
`(-Δ)^α φ` at `ξ` is `c_α⁻¹ (∫ symbolIntegrand α ξ z dz) φ̂(ξ)`. The integrand is the kernel
times `e^{it} - 1 - it + t²/2` with `t = 2π z·ξ`. Its real part is the kernel times
`cos t - 1 + t²/2` and its imaginary part is the kernel times `sin t - t`. By the scalar
statement at the frequency `2πξ` the first integrates to `(2π|ξ|)^{2α} c_α` and the second to
zero. Since `c_α` is not zero, the constant cancels.

## Main results

* **all** `Breakdown.symbol_of`: `SymbolExchangeStatement`, `SymbolScalarStatement` and
  `NormalizerStatement` imply `SymbolStatement`: for `1 < α < 3/2`, a Schwartz field `φ` and
  every `ξ`, the Fourier transform of `(-Δ)^α φ` at `ξ` is `(2π|ξ|)^{2α}` times that of `φ`.
* **general lemma** `Breakdown.FracInternal.symbolIntegrand_split`: `symbolIntegrand α ξ z` written
  as a real part plus `i` times an imaginary part, with the cosine and the sine of `⟨z, 2πξ⟩`.
* **general lemma** `Breakdown.FracInternal.symbolIntegral_eq`: under `SymbolScalarStatement`, for
  `1 < α < 3/2`, `∫ symbolIntegrand α ξ z dz = ‖2πξ‖^{2α} c_α`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StOperator`. The theorem is closed
in `NavierStokes.Unforced.Frac.OpExports` as `Breakdown.symbol`, with the hypotheses supplied
by `Breakdown.symbolExchange`, `Breakdown.symbolScalar` and `Breakdown.normalizer`.

## What stays open

The three statements are hypotheses of this module; the export module proves them. The symbol
formula is for Schwartz fields and `1 < α < 3/2`.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace FracInternal

theorem symbolIntegrand_split (α : ℝ) (ξ z : Space) :
    symbolIntegrand α ξ z =
      ((‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (inner ℝ z ((2 * π) • ξ)) - 1
          + (inner ℝ z ((2 * π) • ξ)) ^ 2 / 2) : ℝ) : ℂ)
        + ((‖z‖ ^ (-(3 + 2 * α)) * (Real.sin (inner ℝ z ((2 * π) • ξ))
          - inner ℝ z ((2 * π) • ξ)) : ℝ) : ℂ) * Complex.I := by
  have hi : inner ℝ z ((2 * π) • ξ) = 2 * π * inner ℝ z ξ := real_inner_smul_right _ _ _
  simp only [symbolIntegrand]
  rw [hi]
  push_cast
  rw [Complex.exp_mul_I]
  ring

theorem symbolIntegral_eq (h2 : SymbolScalarStatement) (α : ℝ) (hα1 : 1 < α) (hα2 : α < 3 / 2)
    (ξ : Space) :
    ∫ z : Space, symbolIntegrand α ξ z =
      ((‖(2 * π) • ξ‖ ^ (2 * α) * fractionalNormalizer α : ℝ) : ℂ) := by
  obtain ⟨hfi, hfe, hgi, hge⟩ := h2 α hα1 hα2 ((2 * π) • ξ)
  rw [integral_congr_ae (Filter.Eventually.of_forall (symbolIntegrand_split α ξ))]
  rw [integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hfe, hge]
  · simp
  · exact hfi.ofReal
  · exact hgi.ofReal.mul_const Complex.I

end FracInternal

theorem symbol_of (h1 : SymbolExchangeStatement) (h2 : SymbolScalarStatement)
    (h3 : NormalizerStatement) : SymbolStatement := by
  intro α hα1 hα2 φ ξ
  have hM : fractionalNormalizer α ≠ 0 := (h3 α hα1 (by linarith)).2.ne'
  have hn : ‖(2 * π) • ξ‖ = 2 * π * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have key : (((fractionalNormalizer α)⁻¹ : ℝ) : ℂ) * ∫ z : Space, symbolIntegrand α ξ z =
      (((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) : ℂ) := by
    rw [FracInternal.symbolIntegral_eq h2 α hα1 hα2 ξ, ← Complex.ofReal_mul, hn]
    congr 1
    rw [mul_comm ((2 * π * ‖ξ‖) ^ (2 * α)) _, inv_mul_cancel_left₀ hM]
  rw [h1 α hα1 hα2 φ ξ, smul_smul, key]

end Breakdown
