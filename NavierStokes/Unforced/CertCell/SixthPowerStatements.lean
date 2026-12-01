/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Statement

/-!
# Statements of the steps of the Sobolev inequality for the sixth power

The Sobolev inequality `‖w‖_{L⁶}² ≤ C ‖∇w‖_{L²}²` on `ℝ³` is proved in five steps, and here are
their statements, so that each proof can assume the earlier steps. The last one is
`Breakdown.SixthPowerGradientBound`: for the constant `C`, every `w` with a weak gradient `G` and
finite `∫ ‖w‖⁶`, `∫ matSq G` satisfies `(∫ ‖w‖⁶)^(1/3) ≤ C ∫ matSq G`. The others are for `C¹`
functions with compact support, except the slice inequality `Breakdown.TripleSliceBound` for
measurable functions with values in `[0, ∞]`. `NavierStokes.Unforced.CertCell.SixthPower` composes
the proofs.

## Motivation

The Sobolev inequality `‖w‖_{L⁶}² ≤ C ‖∇w‖_{L²}²` on `ℝ³` is proved in the library in five
steps, each in a module of its own. This module states the five steps as propositions, so
that each proof can take the earlier steps as hypotheses. It serves the cell layer
(question `unforced`), which uses the inequality with an explicit constant.

## The idea

The final statement is for a field with a weak gradient; the finiteness of its two integrals
is a hypothesis, written with integrals of nonnegative extended functions. The intermediate
statements are for continuously differentiable functions with compact support. The slice
inequality is stated for measurable functions with values in `[0, ∞]`, so it needs no
integrability. `matSq G` is the sum of the squared norms of the three columns of the matrix
`G`.

## Main results

* **definition** `Breakdown.SixthPowerGradientBound`: for the constant `C`, every `w` with a
  weak gradient `G` and finite `∫ ‖w‖⁶`, `∫ matSq G` satisfies
  `(∫ ‖w‖⁶)^(1/3) ≤ C ∫ matSq G`.
* **definition** `Breakdown.SmoothSixthPowerBound`: the same inequality for continuously
  differentiable fields `w` with compact support and `G = Dw`.
* **definition** `Breakdown.ThreeHalvesGradientBound`: for the constant `C`, every
  continuously differentiable real function `u` with compact support satisfies
  `(∫ |u|^(3/2))^(2/3) ≤ C ∫ ‖Du‖`.
* **definition** `Breakdown.TripleSliceBound`: for measurable `f₁`, `f₂`, `f₃` from `ℝ²` to
  `[0, ∞]`, the integral over `(x, y, z)` of `(f₁(y, z) f₂(x, z) f₃(x, y))^(1/2)` is at most
  `(∫ f₁ · ∫ f₂ · ∫ f₃)^(1/2)`.
* **definition** `Breakdown.LineGradientBound`: for a continuously differentiable real `u`
  with compact support, every coordinate `i` and every point `y`,
  `|u(y)| ≤ (1/2) ∫ |∂ᵢ u(y + t eᵢ)| dt`.

## Relations

The module uses `Breakdown.matSq` of `NavierStokes.Unforced.Cert.Statement` and
`Breakdown.IsWeakGradient`. The propositions are proved in
`NavierStokes.Unforced.CertCell.TripleSlice`, `NavierStokes.Unforced.CertCell.LineGradient`,
`NavierStokes.Unforced.CertCell.ThreeHalves`,
`NavierStokes.Unforced.CertCell.SmoothSixthPower` and
`NavierStokes.Unforced.CertCell.SixthPowerWeak`, and
`NavierStokes.Unforced.CertCell.SixthPower` composes them.

## What stays open

The module contains only definitions. The library proves the five propositions, the first
three with the constants `4/3`, `4/3` and `1 / (2 √3)`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

/-- The proposition that `C` is a constant in the Sobolev inequality for the sixth power of a field
with a weak gradient. That is, `(∫ y, ‖w y‖ ^ 6) ^ (1 / 3) ≤ C * ∫ y, matSq (G y)` for every `w`
with `IsWeakGradient w G` whose integrals of `‖w y‖ ^ 6` and of `matSq (G y)` are finite. -/
def SixthPowerGradientBound (C : ℝ) : Prop :=
  ∀ (w : Space → Space) (G : Space → (Space →L[ℝ] Space)), IsWeakGradient w G →
    ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6) < ⊤ → ∫⁻ y, ENNReal.ofReal (matSq (G y)) < ⊤ →
      (∫ y, ‖w y‖ ^ 6) ^ ((1 : ℝ) / 3) ≤ C * ∫ y, matSq (G y)

/-- The proposition that `C` is a constant in the Sobolev inequality for the sixth power of smooth
fields. That is, `(∫ y, ‖w y‖ ^ 6) ^ (1 / 3) ≤ C * ∫ y, matSq (fderiv ℝ w y)` for every continuously
differentiable `w : Space → Space` with compact support. -/
def SmoothSixthPowerBound (C : ℝ) : Prop :=
  ∀ w : Space → Space, ContDiff ℝ 1 w → HasCompactSupport w →
    (∫ y, ‖w y‖ ^ 6) ^ ((1 : ℝ) / 3) ≤ C * ∫ y, matSq (fderiv ℝ w y)

/-- The proposition that `C` is a constant in the inequality between the integral of `|u| ^ (3 / 2)`
and the integral of the gradient of `u`. That is,
`(∫ y, |u y| ^ (3 / 2)) ^ (2 / 3) ≤ C * ∫ y, ‖fderiv ℝ u y‖` for every continuously differentiable
`u : Space → ℝ` with compact support. -/
def ThreeHalvesGradientBound (C : ℝ) : Prop :=
  ∀ u : Space → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
    (∫ y, |u y| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ C * ∫ y, ‖fderiv ℝ u y‖

/-- The slice inequality for three measurable functions `f₁`, `f₂`, `f₃` from `ℝ × ℝ` to `[0, ∞]`,
as a proposition. It says that `∫⁻ x, ∫⁻ y, ∫⁻ z, (f₁ (y, z) * f₂ (x, z) * f₃ (x, y)) ^ (1 / 2) ≤
((∫⁻ p, f₁ p) * (∫⁻ p, f₂ p) * (∫⁻ p, f₃ p)) ^ (1 / 2)`. -/
def TripleSliceBound : Prop :=
  ∀ f₁ f₂ f₃ : ℝ × ℝ → ENNReal, Measurable f₁ → Measurable f₂ → Measurable f₃ →
    ∫⁻ x, ∫⁻ y, ∫⁻ z, (f₁ (y, z) * f₂ (x, z) * f₃ (x, y)) ^ ((1 : ℝ) / 2) ≤
      ((∫⁻ p, f₁ p) * (∫⁻ p, f₂ p) * (∫⁻ p, f₃ p)) ^ ((1 : ℝ) / 2)

/-- The proposition that a function with compact support is bounded by half the integral of its
derivative along each coordinate line. That is, `|u y| ≤ (1 / 2) * ∫ t : ℝ, |fderiv ℝ u (y + t •
unitVector i) (unitVector i)|` for every continuously differentiable `u : Space → ℝ` with compact
support, every `i` and every `y`. -/
def LineGradientBound : Prop :=
  ∀ u : Space → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → ∀ (i : Fin 3) (y : Space),
    |u y| ≤ (1 / 2 : ℝ) * ∫ t : ℝ, |fderiv ℝ u (y + t • unitVector i) (unitVector i)|

end Breakdown
