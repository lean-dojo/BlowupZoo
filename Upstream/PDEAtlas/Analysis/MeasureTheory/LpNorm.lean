/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import PDE.Analysis.MeasureTheory.Lp.WeightedL2

/-!
# Hölder's inequality for three factors, and products with a bounded function

## Motivation

The real number `lpNorm f p μ` is the `Lᵖ` norm of a function. Which of the usual inequalities
hold for it as inequalities between real numbers? Estimates such as
`|∫ f g v| ≤ ‖f‖₄ ‖g‖₄ ‖v‖₂` for a translate `f` of a fixed function occur in
difference-quotient arguments (Hou, Wang and Yang, arXiv:2509.25116v3, pp. 11-12).

## The idea

The inequality for three factors is Hölder's inequality for two factors
(`MeasureTheory.lpNorm_mul_le`, in PDEAtlas) followed by the Cauchy–Schwarz inequality. The
products with a bounded function are `MemLp.of_le_mul` with the bound written out.

## Main results

* `MeasureTheory.MemLp.bounded_mul`, `MeasureTheory.MemLp.mul_bounded` (all measure spaces, all
  exponents, all real functions): a bounded measurable function times a function of `Lᵖ` is in
  `Lᵖ`.
* `MeasureTheory.abs_integral_mul_mul_le_lpNorm` (all measure spaces, all Hölder triples
  `(q, r, 2)`, all real functions in the three spaces): `f g v` is integrable and
  `|∫ f g v| ≤ ‖f‖_q ‖g‖_r ‖v‖₂`.
* `PDE.Analysis.holderTriple_six_two_three_halves` (scope: example, one triple of exponents):
  `6⁻¹ + 2⁻¹ = (3/2)⁻¹` in `ℝ≥0∞`.

## Relations

This module is staged for `PDE.Analysis.MeasureTheory.LpNorm` of PDEAtlas, which it imports and
which has `MeasureTheory.lpNorm_mul_le` and `MeasureTheory.lpNorm_comp_add_right`. PDEAtlas has
`MemLp.bounded_mul` and `MemLp.mul_bounded` for special cases
(`SobolevSpace.GraphSpace.memLp_mul_of_bounded` on the line, and private lemmas).
`abs_integral_mul_mul_le_lpNorm` uses
`MeasureTheory.abs_integral_mul_le_lpNorm_two_mul_lpNorm_two`, the case of two factors, and
goes next to it. The Hölder triple goes to `PDE.Analysis.ENNReal.Basic`, next to
`PDE.Analysis.holderTriple_six_three_two`; `PDE.Analysis.holderTriple_ofReal_of_inv_add_inv_eq`
is the general statement for exponents written with `ENNReal.ofReal`.

## What stays open

Nothing here.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- A bounded measurable function times a function of `Lᵖ` is in `Lᵖ`. -/
theorem MemLp.bounded_mul {X : Type*} [MeasurableSpace X] {ν : Measure X} {p : ℝ≥0∞}
    {φ f : X → ℝ} (hf : MemLp f p ν) (hφ : AEStronglyMeasurable φ ν) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) : MemLp (fun x ↦ φ x * f x) p ν :=
  hf.of_le_mul (c := C) (hφ.mul hf.aestronglyMeasurable) (.of_forall fun x ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).le.trans (hC x)) (norm_nonneg _))

/-- A function of `Lᵖ` times a bounded measurable function is in `Lᵖ`. -/
theorem MemLp.mul_bounded {X : Type*} [MeasurableSpace X] {ν : Measure X} {p : ℝ≥0∞}
    {f φ : X → ℝ} (hf : MemLp f p ν) (hφ : AEStronglyMeasurable φ ν) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) : MemLp (fun x ↦ f x * φ x) p ν :=
  (hf.bounded_mul hφ hC).ae_eq (.of_forall fun _ ↦ mul_comm _ _)

/-- **Hölder's inequality for an integral of three factors**, with exponents `(q, r, 2)`,
`1/q + 1/r = 1/2`: the product `f g v` is integrable and `|∫ f g v| ≤ ‖f‖_q ‖g‖_r ‖v‖₂`. -/
theorem abs_integral_mul_mul_le_lpNorm {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {q r : ℝ≥0∞} [ENNReal.HolderTriple q r 2] {f g v : X → ℝ} (hf : MemLp f q ν)
    (hg : MemLp g r ν) (hv : MemLp v 2 ν) :
    Integrable (fun x ↦ f x * g x * v x) ν ∧
      |∫ x, f x * g x * v x ∂ν| ≤ lpNorm f q ν * lpNorm g r ν * lpNorm v 2 ν := by
  have m : MemLp (fun x ↦ f x * g x) 2 ν := hf.fun_mul (r := 2) hg
  refine ⟨m.integrable_mul hv, (abs_integral_mul_le_lpNorm_two_mul_lpNorm_two m hv).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (lpNorm_mul_le hf hg) lpNorm_nonneg

end MeasureTheory

namespace PDE.Analysis

/-- The exponents `6`, `2`, `3/2` form a Hölder triple in `ℝ≥0∞`: `6⁻¹ + 2⁻¹ = (3/2)⁻¹`. It is
the triple of `‖u·∇u‖_{L^{3/2}} ≤ ‖u‖_{L⁶} ‖∇u‖_{L²}` in dimension three. -/
theorem holderTriple_six_two_three_halves : ENNReal.HolderTriple 6 2 (3 / 2) := by
  constructor
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

end PDE.Analysis
