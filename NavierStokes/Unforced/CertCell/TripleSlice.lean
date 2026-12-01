/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.SixthPowerStatements
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The inequality of Loomis and Whitney in three dimensions

The proof of the Sobolev inequality on `ℝ³` by the argument of Gagliardo and Nirenberg rests on an
inequality for three functions of two variables each. `Breakdown.tripleSliceBound` proves it in full
generality: for all measurable `f₁, f₂, f₃ : ℝ × ℝ → [0, ∞]`, `∫∫∫ (f₁(y, z) f₂(x, z) f₃(x,
y))^{1/2} dx dy dz ≤ (∫ f₁ · ∫ f₂ · ∫ f₃)^{1/2}`. The proof applies the inequality of Cauchy and
Schwarz twice, first in `x` and then in `(y, z)`. `NavierStokes.Unforced.CertCell.SixthPower` passes
it to `Breakdown.threeHalvesGradientBound_of`.

## Motivation

The Sobolev inequality on `ℝ³`, which the cell layer uses for the velocity of a perturbation,
is proved in the library by the argument of Gagliardo and Nirenberg. Its combinatorial core is
an inequality for three functions of two variables each. This module proves that inequality.
It serves the cell layer, which derives the coercive clause of an extended certificate from a
cell system (question `unforced`).

## The idea

For measurable `f₁, f₂, f₃ ≥ 0` on `ℝ²` the claim is
`∫∫∫ (f₁(y, z) f₂(x, z) f₃(x, y))^{1/2} dx dy dz ≤ (∫ f₁ · ∫ f₂ · ∫ f₃)^{1/2}`. Integrate in `x`
first: `f₁(y, z)` does not depend on `x`, and the inequality of Cauchy and Schwarz bounds
`∫ f₂(x, z)^{1/2} f₃(x, y)^{1/2} dx` by `(∫ f₂(x, z) dx)^{1/2} (∫ f₃(x, y) dx)^{1/2}`. Apply the
inequality of Cauchy and Schwarz again in `(y, z)` to `f₁^{1/2}` and the product of the two
factors. The integral of that product over `(y, z)` splits into `∫ f₃ · ∫ f₂`.

## Main results

* **general lemma** `Breakdown.tripleSliceBound`: the proposition `TripleSliceBound`. For all
  measurable `f₁, f₂, f₃ : ℝ × ℝ → [0, ∞]`,
  `∫∫∫ (f₁(y, z) f₂(x, z) f₃(x, y))^{1/2} ≤ (∫ f₁ · ∫ f₂ · ∫ f₃)^{1/2}`.

The module has 1 private lemma, the inequality of Cauchy and Schwarz for square roots.

## Relations

The proposition is defined in `NavierStokes.Unforced.CertCell.SixthPowerStatements`. The
theorem is used in `NavierStokes.Unforced.CertCell.SixthPower`, as the first hypothesis of
`Breakdown.threeHalvesGradientBound_of` (`NavierStokes.Unforced.CertCell.ThreeHalves`).

## What stays open

Nothing: the inequality is proved for all measurable functions with values in `[0, ∞]`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

/-- The proposition `TripleSliceBound`. For all measurable `f₁, f₂, f₃ : ℝ × ℝ → [0, ∞]`, `∫∫∫
(f₁(y, z) f₂(x, z) f₃(x, y))^{1/2} ≤ (∫ f₁ · ∫ f₂ · ∫ f₃)^{1/2}`. -/
theorem tripleSliceBound : TripleSliceBound := by
  intro f₁ f₂ f₃ h₁ h₂ h₃
  have hsplit : ∀ x y z : ℝ, (f₁ (y, z) * f₂ (x, z) * f₃ (x, y)) ^ ((1 : ℝ) / 2) =
      f₁ (y, z) ^ ((1 : ℝ) / 2) * (f₂ (x, z) ^ ((1 : ℝ) / 2) * f₃ (x, y) ^ ((1 : ℝ) / 2)) := by
    intro x y z
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      mul_assoc]
  simp_rw [hsplit]
  have hH : Measurable fun q : (ℝ × ℝ) × ℝ =>
      f₁ (q.1.2, q.2) ^ ((1 : ℝ) / 2) * (f₂ (q.1.1, q.2) ^ ((1 : ℝ) / 2) *
        f₃ (q.1.1, q.1.2) ^ ((1 : ℝ) / 2)) := by fun_prop
  have hF₂ : Measurable fun z : ℝ => ∫⁻ x, f₂ (x, z) := h₂.lintegral_prod_left'
  have hF₃ : Measurable fun y : ℝ => ∫⁻ x, f₃ (x, y) := h₃.lintegral_prod_left'
  have hG : Measurable fun p : ℝ × ℝ => f₁ p ^ ((1 : ℝ) / 2) *
      ((∫⁻ x, f₃ (x, p.1)) * ∫⁻ x, f₂ (x, p.2)) ^ ((1 : ℝ) / 2) := by fun_prop
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, f₁ (y, z) ^ ((1 : ℝ) / 2) *
          (f₂ (x, z) ^ ((1 : ℝ) / 2) * f₃ (x, y) ^ ((1 : ℝ) / 2))
      = ∫⁻ y, ∫⁻ x, ∫⁻ z, f₁ (y, z) ^ ((1 : ℝ) / 2) *
          (f₂ (x, z) ^ ((1 : ℝ) / 2) * f₃ (x, y) ^ ((1 : ℝ) / 2)) :=
        lintegral_lintegral_swap (hH.lintegral_prod_right').aemeasurable
    _ = ∫⁻ y, ∫⁻ z, ∫⁻ x, f₁ (y, z) ^ ((1 : ℝ) / 2) *
          (f₂ (x, z) ^ ((1 : ℝ) / 2) * f₃ (x, y) ^ ((1 : ℝ) / 2)) := by
        refine lintegral_congr fun y => lintegral_lintegral_swap ?_
        exact (hH.comp (by fun_prop : Measurable fun p : ℝ × ℝ => ((p.1, y), p.2))).aemeasurable
    _ ≤ ∫⁻ y, ∫⁻ z, f₁ (y, z) ^ ((1 : ℝ) / 2) *
          ((∫⁻ x, f₃ (x, y)) * ∫⁻ x, f₂ (x, z)) ^ ((1 : ℝ) / 2) := by
        refine lintegral_mono fun y => lintegral_mono fun z => ?_
        rw [lintegral_const_mul _ (by fun_prop), mul_comm (∫⁻ x, f₃ (x, y)),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        gcongr
        exact lintegral_sqrt_mul_sqrt_le volume (by fun_prop) (by fun_prop)
    _ = ∫⁻ p : ℝ × ℝ, f₁ p ^ ((1 : ℝ) / 2) *
          ((∫⁻ x, f₃ (x, p.1)) * ∫⁻ x, f₂ (x, p.2)) ^ ((1 : ℝ) / 2) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]
    _ ≤ (∫⁻ p, f₁ p) ^ ((1 : ℝ) / 2) *
          (∫⁻ p : ℝ × ℝ, (∫⁻ x, f₃ (x, p.1)) * ∫⁻ x, f₂ (x, p.2)) ^ ((1 : ℝ) / 2) :=
        lintegral_sqrt_mul_sqrt_le volume h₁.aemeasurable (by fun_prop)
    _ = (∫⁻ p, f₁ p) ^ ((1 : ℝ) / 2) * ((∫⁻ p, f₃ p) * ∫⁻ p, f₂ p) ^ ((1 : ℝ) / 2) := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul hF₃.aemeasurable hF₂.aemeasurable,
          lintegral_prod_symm' _ h₃, lintegral_prod_symm' _ h₂]
    _ = ((∫⁻ p, f₁ p) * (∫⁻ p, f₂ p) * (∫⁻ p, f₃ p)) ^ ((1 : ℝ) / 2) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc, mul_comm (∫⁻ p, f₃ p)]

end Breakdown
