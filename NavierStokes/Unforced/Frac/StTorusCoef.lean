/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsCoeff
public import NavierStokes.Unforced.Frac.StOperator
public import PDE.Analysis.Complex.Definitions

/-!
# Three statements on the fractional power of a periodic field

## Motivation

A smooth periodic solution has to be turned into a mild solution in the space of Fourier
coefficients. The operator `(-Δ)^α` is defined by an integral over `ℝ³`. What are the Fourier
coefficients of `(-Δ)^α f` for a periodic `f`? This module states the answer and the two
facts behind it. It serves the analogue with fractional dissipation of the step "a smooth
periodic solution is mild" of the torus chain (question `unforced`).

## The idea

A plane wave `cos(ξ·y + φ₀) c` with a constant vector `c` is an eigenfunction of the
operator, with the eigenvalue `|ξ|^(2α)`. For smooth periodic fields the operator is
symmetric for the pairing over the periodicity cell. Pair `(-Δ)^α f` with the plane wave of
the lattice frequency `k`, move the operator to the wave and use the eigenvalue: the Fourier
coefficient of `(-Δ)^α f` at `k` is `(2π|k|)^(2α)` times that of `f`.

## Main results

The module has only definitions: three propositions with a parameter `α`.

* **definition** `Breakdown.Periodic.PlaneWaveEigen`: for all `ξ`, `c`, `φ₀` and `x`,
  `(-Δ)^α (cos(ξ·y + φ₀) c)(x) = |ξ|^(2α) cos(ξ·x + φ₀) c`.
* **definition** `Breakdown.Periodic.PeriodicSymmetry`: for smooth periodic `f`, `g`, the
  field `(-Δ)^α f` is integrable on the cell and `∫ ⟨(-Δ)^α f, g⟩ = ∫ ⟨f, (-Δ)^α g⟩` over the
  cell.
* **definition** `Breakdown.Periodic.CoefFractional`: for smooth periodic `f` and every
  lattice point `k`, the Fourier coefficient of `(-Δ)^α f` at `k` is `(2π|k|)^(2α)` times
  the Fourier coefficient of `f` at `k`.

## Relations

The module imports `NavierStokes.Unforced.Torus.StatementsCoeff` and
`NavierStokes.Unforced.Frac.StOperator`. The propositions are proved in
`NavierStokes.Unforced.Frac.TorusPlaneWave`, `NavierStokes.Unforced.Frac.TorusSymmetry` and
`NavierStokes.Unforced.Frac.TorusCoef` (`Breakdown.Periodic.coefFractional_of`, from the
other two). `NavierStokes.Unforced.Frac.TorusForced`, `NavierStokes.Unforced.Frac.TorusForcedModes`
and `NavierStokes.Unforced.Frac.TorusMildForm` use the coefficient formula, and
`NavierStokes.Unforced.Frac.RegPowerPhysPower` uses the plane waves.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def PlaneWaveEigen (α : ℝ) : Prop :=
  ∀ (ξ c : Space) (φ₀ : ℝ) (x : Space),
    fractionalPowerAt α (fun y => Real.cos (inner ℝ ξ y + φ₀) • c) x =
      (‖ξ‖ ^ (2 * α) * Real.cos (inner ℝ ξ x + φ₀)) • c

def PeriodicSymmetry (α : ℝ) : Prop :=
  ∀ f g : Space → Space, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → IsPeriodic f → IsPeriodic g →
    IntegrableOn (fractionalPowerAt α f) cell ∧
      ∫ x in cell, inner ℝ (fractionalPowerAt α f x) (g x) =
        ∫ x in cell, inner ℝ (f x) (fractionalPowerAt α g x)

def CoefFractional (α : ℝ) : Prop :=
  ∀ f : Space → Space, ContDiff ℝ ∞ f → IsPeriodic f → ∀ k : Lattice,
    freqTrCoef (fractionalPowerAt α f) k = ((2 * π * ‖freq k‖) ^ (2 * α) : ℝ) • freqTrCoef f k

end Breakdown.Periodic
