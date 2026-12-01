/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SpectralDefs

/-!
# Statements for the spectral bounds: the smoothed polynomial of an interval, the axis, the blocks

## Motivation

The spectral value of a block of rows is built from one dimensional quantities: for a
polynomial `p` on `[-1, 1]` and `μ > 0`, the minimum of `∫ (p - w)² + μ⁻¹ ∫ (w')²` over
functions `w` that vanish at the ends, and an analogous quantity on a radius for blocks on the
axis. This module states the properties of these quantities and the two bounds for the
blocks. It serves the analogue with fractional dissipation, in the spectral clauses of the
cell certificate (question `unforced`); the cell layer of the unforced equations reaches it
too.

## The idea

For a polynomial `p`, `intervalResolvent μ p` is `p` minus the smoothed polynomial
`intervalSmoothed μ p`, which is given in closed form by the derivatives of `p` of even order
and by `cosh(√μ x)`, `sinh(√μ x)`. The resolvent `w` is of class `C²`, vanishes at `±1`, and
the value of the functional at `w` is `∫ intervalSmoothed μ p · p` (identity). No other
Lipschitz function that vanishes at `±1` gives a smaller value (minimality). The minimum
decreases in `μ` (monotonicity) and is at most `intervalClosed q μ · ∫ p²` for `p` of degree
at most `q`, where `intervalClosed q μ = (4/√3)(q + 1)² μ^(-1/2) + ½ (q + 1)⁴ μ⁻¹`. On the
axis, for `μ ≥ 24`, a cutoff function gives the analogous bound with `axisClosed`.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.Spectral.intervalResolvent`: `p - intervalSmoothed μ p`.
* **definition** `Breakdown.CellCert.Spectral.IntervalIdentityStatement`,
  `Breakdown.CellCert.Spectral.IntervalMinimalStatement`: the identity and the minimality
  above, for every `μ > 0` and every real polynomial.
* **definition** `Breakdown.CellCert.Spectral.IntervalMonotoneStatement`,
  `Breakdown.CellCert.Spectral.IntervalClosedStatement`: for `0 < ν ≤ μ`,
  `∫ intervalSmoothed μ p · p ≤ ∫ intervalSmoothed ν p · p`; and the bound with
  `intervalClosed q μ` for polynomials of degree at most `q`.
* **definition** `Breakdown.CellCert.Spectral.AxisClosedStatement`: for a gradient bound
  `AxisGradientBound q M`, `μ ≥ 24`, `i ≤ 1` and a polynomial `p` of degree at most `q`
  (divisible by the variable if `i = 1`) there is a Lipschitz function `χ` with `χ(1) = 0` and
  `axisFunctional i χ μ p ≤ axisClosed q M μ · ∫ p² r dr` over `(0, 1)`.
* **definition** `Breakdown.CellCert.Spectral.BlockBoundStatement`: for `IsSpectralData c sd`,
  every `λ > 0` and all coefficients `x`,
  `smoothingForm λ (∑ x_b e_b) ≤ ∑ sd.blockSpectral β(b) λ · x_b²`.
* **definition** `Breakdown.CellCert.Spectral.TailStatement`: for `IsSpectralData c sd`, every
  row `a` and every `λ ≥ c.cutoff`,
  `sd.blockSpectral β(a) λ ≤ sd.tailFormula c.cutoff β(a) · λ^(-1/2)`.

## Relations

The smoothed polynomial, the closed forms and the spectral data are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`, `IsSpectralData` in
`NavierStokes.Unforced.FracCell.SpectralDefs`. The statements are proved in
`NavierStokes.Unforced.FracCell.IntervalIdentity`,
`NavierStokes.Unforced.FracCell.IntervalMinimal`,
`NavierStokes.Unforced.FracCell.IntervalMonotone`,
`NavierStokes.Unforced.FracCell.IntervalClosed`, `NavierStokes.Unforced.FracCell.AxisClosed`,
`NavierStokes.Unforced.FracCell.SpectralTail` and the modules with the prefix
`SpectralBlocks`; `NavierStokes.Unforced.FracCell.SpectralAssembly` composes them.

## What stays open

The module states the propositions and proves none.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped Interval

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def intervalResolvent (μ : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ := p.eval x - intervalSmoothed μ p x

def IntervalIdentityStatement : Prop :=
  ∀ (μ : ℝ) (p : ℝ[X]), 0 < μ →
    ContDiff ℝ 2 (intervalResolvent μ p) ∧ intervalResolvent μ p (-1) = 0 ∧ intervalResolvent μ p 1 = 0 ∧
      (∫ x in (-1 : ℝ)..1, (p.eval x - intervalResolvent μ p x) ^ 2)
          + μ⁻¹ * (∫ x in (-1 : ℝ)..1, deriv (intervalResolvent μ p) x ^ 2)
        = ∫ x in (-1 : ℝ)..1, intervalSmoothed μ p x * p.eval x

def IntervalMinimalStatement : Prop :=
  ∀ (μ : ℝ) (p : ℝ[X]), 0 < μ → ∀ w : ℝ → ℝ, (∃ K, LipschitzWith K w) → w (-1) = 0 → w 1 = 0 →
    (∫ x in (-1 : ℝ)..1, intervalSmoothed μ p x * p.eval x)
      ≤ (∫ x in (-1 : ℝ)..1, (p.eval x - w x) ^ 2) + μ⁻¹ * (∫ x in (-1 : ℝ)..1, deriv w x ^ 2)

def IntervalMonotoneStatement : Prop :=
  ∀ (ν μ : ℝ) (p : ℝ[X]), 0 < ν → ν ≤ μ →
    (∫ x in (-1 : ℝ)..1, intervalSmoothed μ p x * p.eval x)
      ≤ ∫ x in (-1 : ℝ)..1, intervalSmoothed ν p x * p.eval x

def IntervalClosedStatement : Prop :=
  ∀ (q : ℕ) (μ : ℝ) (p : ℝ[X]), 0 < μ → p.natDegree ≤ q →
    (∫ x in (-1 : ℝ)..1, intervalSmoothed μ p x * p.eval x)
      ≤ intervalClosed q μ * ∫ x in (-1 : ℝ)..1, p.eval x ^ 2

def AxisClosedStatement : Prop :=
  ∀ (q : ℕ) (M μ : ℝ), AxisGradientBound q M → 24 ≤ μ →
    ∀ i : ℕ, i ≤ 1 → ∀ p : ℝ[X], p.natDegree ≤ q → (i = 1 → X ∣ p) →
      ∃ χ : ℝ → ℝ, χ 1 = 0 ∧ (∃ K, LipschitzWith K χ) ∧
        axisFunctional i χ μ p ≤ axisClosed q M μ * ∫ r in (0 : ℝ)..1, p.eval r ^ 2 * r

def BlockBoundStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (sd : SpectralData), IsSpectralData c sd →
    ∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
      smoothingForm lam (fun y => ∑ b, x b • c.row b y) ≤ ∑ b, sd.blockSpectral (c.blockIndex b) lam * x b ^ 2

def TailStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (sd : SpectralData), IsSpectralData c sd →
    ∀ a, ∀ lam : ℝ, c.cutoff ≤ lam →
      sd.blockSpectral (c.blockIndex a) lam ≤ sd.tailFormula c.cutoff (c.blockIndex a) * lam ^ (-(1 / 2 : ℝ))

end Spectral

end CellCert

end Breakdown
