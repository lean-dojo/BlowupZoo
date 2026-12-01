/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.PairingConvergence

/-!
# The integral of the squared norm of `f + c g`, from the two `L²` norms

## Motivation

A bound of `∫ |f|²` is known, and `f` is corrected by a small multiple of a second `L²`
function `g`. How large can `∫ |f + c g|²` be?

## The idea

The triangle inequality in `L²(μ)`: `‖f + c g‖ ≤ ‖f‖ + |c| ‖g‖`, and the integral of the
squared norm is the square of the `L²` norm. With `∫ |f|² ≤ a` and `‖g‖ ≤ b` the integral is
at most `(√a + |c| b)²`. Expanding the square and using the Cauchy-Schwarz inequality gives the
same bound; the triangle inequality in the space `L²(μ)` is shorter.

## Main results

* `toReal_eLpNorm_add_const_smul_le` (scope: all measures, all `L²` functions with values in a
  real normed space, all real `c`): `‖f + c g‖ ≤ ‖f‖ + |c| ‖g‖` for the real `L²` norms.
* `integral_norm_sq_add_const_smul_le` (same scope, all `a`, `b`): if `∫ |f|² ≤ a` and
  `‖g‖ ≤ b`, then `∫ |f + c g|² ≤ (√a + |c| b)²`.

## Relations

`MeasureTheory.Lp.norm_toLp`, `MeasureTheory.MemLp.toLp_add`, `toLp_const_smul` (Mathlib);
`integral_norm_sq_eq_eLpNorm_toReal_sq` (`PDE/Analysis/MeasureTheory/Lp/PairingConvergence.lean`).
Mathlib's `MeasureTheory.eLpNorm_add_le` is the inequality in `ℝ≥0∞` for every exponent
`p ≥ 1`; the first statement is its real form at `p = 2` with a scalar. The relative with a
free parameter in the place of the square root is Young's inequality,
`integral_sum_norm_sq_le_young_of_norm_le_sub_smul` (`YoungCorrection.lean` of this folder).
BlowupZoo uses the second statement on the complement of a ball, for the residual columns of
the odd family with the normalized eigenfunction in the place of the stored one
(`NavierStokes/Nonuniqueness/ExactCert/OddMatrix/BallEnclosures.lean`).

## What stays open

Exponents other than `2` are not stated in real form.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f g : α → E}

/-- **The triangle inequality in `L²` with a scalar, for the real norms**: for `f`, `g` in
`L²(μ)` and a real `c`, `‖f + c g‖ ≤ ‖f‖ + |c| ‖g‖`, where `‖·‖` is the real `L²(μ)` norm
`(eLpNorm · 2 μ).toReal`. It is the triangle inequality of the normed space `L²(μ)`. -/
theorem toReal_eLpNorm_add_const_smul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    (eLpNorm (f + c • g) 2 μ).toReal ≤
      (eLpNorm f 2 μ).toReal + |c| * (eLpNorm g 2 μ).toReal := by
  rw [← Lp.norm_toLp (f + c • g) (hf.add (hg.const_smul c)), ← Lp.norm_toLp f hf,
    ← Lp.norm_toLp g hg, MemLp.toLp_add hf (hg.const_smul c), MemLp.toLp_const_smul c hg]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (by rw [norm_smul, Real.norm_eq_abs]))

/-- **The integral of the squared norm of `f + c g`.** For `f`, `g` in `L²(μ)` and a real `c`:
if `∫ |f|² dμ ≤ a` and the `L²(μ)` norm of `g` is at most `b`, then
`∫ |f + c g|² dμ ≤ (√a + |c| b)²`. The triangle inequality in `L²(μ)`
(`toReal_eLpNorm_add_const_smul_le`), squared. -/
theorem integral_norm_sq_add_const_smul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ)
    {a b : ℝ} (ha : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ a) (hb : (eLpNorm g 2 μ).toReal ≤ b) :
    ∫ x, ‖f x + c • g x‖ ^ 2 ∂μ ≤ (Real.sqrt a + |c| * b) ^ 2 := by
  have h1 : (eLpNorm f 2 μ).toReal ≤ Real.sqrt a :=
    Real.le_sqrt_of_sq_le ((integral_norm_sq_eq_eLpNorm_toReal_sq hf).symm.trans_le ha)
  have h2 : (eLpNorm (f + c • g) 2 μ).toReal ≤ Real.sqrt a + |c| * b :=
    (toReal_eLpNorm_add_const_smul_le hf hg c).trans
      (add_le_add h1 (mul_le_mul_of_nonneg_left hb (abs_nonneg c)))
  have h3 : ∫ x, ‖f x + c • g x‖ ^ 2 ∂μ = (eLpNorm (f + c • g) 2 μ).toReal ^ 2 :=
    integral_norm_sq_eq_eLpNorm_toReal_sq (hf.add (hg.const_smul c))
  rw [h3]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2

end PDE.Analysis
