/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.PairingConvergence

/-!
# Removing the component of an `L²` function along a unit function

## Motivation

An approximate eigenpair `(λ, v)` with `‖v‖_{L²} = 1` has a residual `E`. Replacing `λ` by
`λ + ⟨E, v⟩` replaces `E` by `E - ⟨E, v⟩ v`. Is the new residual orthogonal to `v`, is it smaller,
and how far does `λ` move?

## The idea

This is the orthogonal projection off a unit vector, in a Hilbert space and then in `L²(μ)` for
functions: with `c = ⟨f, g⟩` and `‖g‖ = 1`, `⟨f - c g, g⟩ = c - c = 0` and
`‖f - c g‖² = ‖f‖² - c²`. So the new function is orthogonal to `g`, its norm is not larger, and
`|c| ≤ ‖f‖` by the Cauchy-Schwarz inequality. For functions we pass through the classes in
`Lp E 2 μ`, where the inner product is the integral of the pointwise inner product.

## Main results

All of them hold for every real inner product space, every measure and all functions (scope:
all).

* `PDE.Analysis.inner_sub_inner_smul_self`, `norm_sub_inner_smul_le`: the two facts in a real
  inner product space.
* `PDE.Analysis.integral_inner_sub_integral_smul`: for `f, g ∈ L²(μ)` with `‖g‖ = 1`,
  `∫ ⟨f - (∫ ⟨f, g⟩) g, g⟩ = 0`.
* `PDE.Analysis.eLpNorm_sub_integral_smul_le`: `‖f - (∫ ⟨f, g⟩) g‖_{L²} ≤ ‖f‖_{L²}`.
* `PDE.Analysis.abs_integral_inner_le_eLpNorm`: `|∫ ⟨f, g⟩| ≤ ‖f‖_{L²}`.

## Relations

The last is `PDE.Analysis.abs_integral_inner_le_eLpNorm_mul` with `‖g‖ = 1`. The eigenvalue
correction of the approximate eigenpair of Hou, Wang and Yang uses the three function forms
(`NavierStokes.Nonuniqueness.Exact.November.eq_4_66_4_67_of_raw`).

## What stays open

The complex case and a function `g` that is not normalized are not stated.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory
open scoped RealInnerProductSpace

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, `f - ⟨f, g⟩ g` is orthogonal to a unit vector `g`. -/
theorem inner_sub_inner_smul_self (f : H) {g : H} (hg : ‖g‖ = 1) :
    ⟪f - ⟪f, g⟫ • g, g⟫ = 0 := by
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hg]
  simp

/-- In a real inner product space, removing the component of `f` along a unit vector `g` does
not increase the norm: `‖f - ⟨f, g⟩ g‖² = ‖f‖² - ⟨f, g⟩²`. -/
theorem norm_sub_inner_smul_le (f : H) {g : H} (hg : ‖g‖ = 1) : ‖f - ⟪f, g⟫ • g‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, hg, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪f, g⟫]

end Hilbert

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {f g : α → E}

/-- The integral of the pointwise inner product of two `L²` functions is the inner product of
their classes. -/
theorem inner_toLp_toLp (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, ⟪f x, g x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- For `f ∈ L²(μ)` and a unit `g ∈ L²(μ)`, `|∫ ⟨f, g⟩| ≤ ‖f‖_{L²}`. -/
theorem abs_integral_inner_le_eLpNorm (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hg1 : eLpNorm g 2 μ = 1) : |∫ x, ⟪f x, g x⟫ ∂μ| ≤ (eLpNorm f 2 μ).toReal := by
  have h := abs_integral_inner_le_eLpNorm_mul hf hg
  rwa [hg1, ENNReal.toReal_one, mul_one] at h

/-- The class of `f - (∫ ⟨f, g⟩) g` is the class of `f` minus its component along `g`. -/
theorem toLp_sub_integral_smul (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (hf.sub (hg.const_smul (∫ y, ⟪f y, g y⟫ ∂μ))).toLp
        (f - (∫ y, ⟪f y, g y⟫ ∂μ) • g) =
      hf.toLp f - ⟪hf.toLp f, hg.toLp g⟫ • hg.toLp g := by
  rw [inner_toLp_toLp hf hg]
  rfl

/-- **The corrected function is orthogonal**: for `f ∈ L²(μ)` and a unit `g ∈ L²(μ)`,
`∫ ⟨f - (∫ ⟨f, g⟩) g, g⟩ = 0`. -/
theorem integral_inner_sub_integral_smul (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hg1 : eLpNorm g 2 μ = 1) :
    ∫ x, ⟪f x - (∫ y, ⟪f y, g y⟫ ∂μ) • g x, g x⟫ ∂μ = 0 := by
  have hG : ‖hg.toLp g‖ = 1 := by rw [Lp.norm_toLp, hg1, ENNReal.toReal_one]
  have h := inner_toLp_toLp (hf.sub (hg.const_smul (∫ y, ⟪f y, g y⟫ ∂μ))) hg
  rw [toLp_sub_integral_smul hf hg, inner_sub_inner_smul_self _ hG] at h
  exact h.symm

/-- **The corrected function is not larger**: for `f ∈ L²(μ)` and a unit `g ∈ L²(μ)`,
`‖f - (∫ ⟨f, g⟩) g‖_{L²} ≤ ‖f‖_{L²}`. -/
theorem eLpNorm_sub_integral_smul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hg1 : eLpNorm g 2 μ = 1) :
    eLpNorm (fun x ↦ f x - (∫ y, ⟪f y, g y⟫ ∂μ) • g x) 2 μ ≤ eLpNorm f 2 μ := by
  have hG : ‖hg.toLp g‖ = 1 := by rw [Lp.norm_toLp, hg1, ENNReal.toReal_one]
  have hh := hf.sub (hg.const_smul (∫ y, ⟪f y, g y⟫ ∂μ))
  have h := norm_sub_inner_smul_le (hf.toLp f) hG
  rw [← toLp_sub_integral_smul hf hg, Lp.norm_toLp, Lp.norm_toLp] at h
  exact (ENNReal.toReal_le_toReal hh.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne).1 h

end PDE.Analysis
