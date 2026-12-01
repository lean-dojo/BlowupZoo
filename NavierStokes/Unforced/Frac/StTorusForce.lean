/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusReduce
public import PDE.Analysis.Complex.Definitions

/-!
# Forced mild solutions of the fractional equation on the torus: definitions and statements

## Motivation

The approximate solution on the torus solves the equation only up to a residual. To measure
the defect in the mild formulation, the residual is treated as a force. What is the heat flow
of a force in the space `V`, and when is a smooth periodic solution with a force a mild
solution with that force? This module defines the notions and states the lemmas. It serves
the analogue with fractional dissipation of the residual estimate of the torus chain
(question `unforced`).

## The idea

For a periodic field `F` and `τ > 0` the element `fracTorusForce α τ F` of `V` has the
coefficients `exp(-(2π|k|)^(2α) τ) P_k F̂(k)`: the fractional heat flow at time `τ` applied
to the divergence-free part of `F`. It is defined as some element with these coefficients if
one exists, and as zero otherwise. A forced mild solution satisfies the Duhamel formula with
the extra term `∫ fracTorusForce α (t-s) (F(s)) ds`. The propositions say: the element exists
and is carried by the heat flow; it gains `τ^(-1/(2α))` over the `L²` norm of `F` on the
cell; and a smooth periodic solution of the equation with a continuous periodic force is a
forced mild solution.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.fracTorusForce`: the element of `V` described above,
  defined by choice from `Breakdown.Periodic.FracTorusForceSpec` (coefficients
  `Breakdown.Periodic.fracTorusForceCoef`), with the default zero.
* **definition** `Breakdown.Periodic.FracTorusForceAlgebra`: the coefficient formula; for
  `0 < σ ≤ τ` the element at `τ` is the heat flow at `τ - σ` of the element at `σ`; and
  `τ ↦ fracTorusForce α τ F` is continuous on `(0, ∞)`.
* **definition** `Breakdown.Periodic.FracForceSmoothing`: there is `C > 0` such that for
  `0 < τ ≤ 1` and continuous periodic `F`,
  `‖fracTorusForce α τ F‖ ≤ C τ^(-1/(2α)) (∫ |F|² over the cell)^(1/2)`.
* **definition** `Breakdown.Periodic.IsFracTorusForcedMildOnIcc`: a continuous curve in `V`
  on `[a, b]` with the Duhamel formula with heat term, bilinear term and force term.
* **definition** `Breakdown.Periodic.IsFracForcedPeriodicSolution`: `u`, `p` smooth and `F`
  continuous on `[a, b] × ℝ³`, all periodic, `div u = 0`, and
  `∂ₜu + (u·∇)u + (-Δ)^α u + ∇p = F` on `(a, b)`.
* **definition** `Breakdown.Periodic.FracForcedPeriodicIsMild`: for `a < b`, a forced
  periodic solution gives the forced mild solution `t ↦ toV (u t)`.
* and one further definition.

## Relations

The module imports `NavierStokes.Unforced.Frac.StTorusReduce`, and with it the operators
`Breakdown.Periodic.fracTorusHeat` and `Breakdown.Periodic.fracTorusKernel`. The propositions
are proved in `NavierStokes.Unforced.Frac.TorusForce`,
`NavierStokes.Unforced.Frac.TorusForceSmoothing` and `NavierStokes.Unforced.Frac.TorusForced`
(with `NavierStokes.Unforced.Frac.TorusForcedModes`).
`NavierStokes.Unforced.Frac.TorusApproxResidual` uses them for the residual estimate, and
`NavierStokes.Unforced.Frac.StTorusShell` builds the source operator from
`Breakdown.Periodic.fracTorusForce`.

## What stays open

Nothing is proved here. `Breakdown.Periodic.fracTorusForce` is defined by choice, so it has
the stated coefficients only where the existence of such an element is proved.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def fracTorusForceCoef (α τ : ℝ) (F : Space → Space) (k : Lattice) : Coef :=
  if 0 < τ then fracLatticeFactor α τ k • divFree k (freqTrCoef F k) else 0

def FracTorusForceSpec (α τ : ℝ) (F : Space → Space) (w : V) : Prop :=
  ∀ k, coeff w k = fracTorusForceCoef α τ F k

open Classical in
def fracTorusForce (α τ : ℝ) (F : Space → Space) : V :=
  if h : ∃ w, FracTorusForceSpec α τ F w then h.choose else 0

def FracTorusForceAlgebra (α : ℝ) : Prop :=
  (∀ τ F k, coeff (fracTorusForce α τ F) k = fracTorusForceCoef α τ F k) ∧
  (∀ σ τ : ℝ, 0 < σ → σ ≤ τ → ∀ F,
    fracTorusForce α τ F = fracTorusHeat α (τ - σ) (fracTorusForce α σ F)) ∧
  ∀ F, ContinuousOn (fun τ => fracTorusForce α τ F) (Ioi 0)

def FracForceSmoothing (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ F : Space → Space, Continuous F → IsPeriodic F →
    ‖fracTorusForce α τ F‖ ≤ C * τ ^ (-(1 / (2 * α))) * Real.sqrt (∫ x in cell, ‖F x‖ ^ 2)

def IsFracTorusForcedMildOnIcc (α : ℝ) (u : ℝ → V) (F : ℝ → Space → Space) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => fracTorusKernel α (t - s) (u s) (u s)) volume a t ∧
      IntervalIntegrable (fun s => fracTorusForce α (t - s) (F s)) volume a t ∧
      u t = fracTorusHeat α (t - a) (u a) + (∫ s in a..t, fracTorusKernel α (t - s) (u s) (u s)) +
        ∫ s in a..t, fracTorusForce α (t - s) (F s)

def IsFracForcedPeriodicSolution (α : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ)
    (F : ℝ → Space → Space) (a b : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Icc a b ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Space => F z.1 z.2) (Icc a b ×ˢ univ) ∧
    (∀ t ∈ Icc a b, IsPeriodic (u t) ∧ IsPeriodic (p t) ∧ IsPeriodic (F t)) ∧
    (∀ t ∈ Icc a b, ∀ x, divergenceAt (u t) x = 0) ∧
    ∀ t ∈ Ioo a b, ∀ x, deriv (fun τ => u τ x) t + advectionAt (u t) x
      + fractionalPowerAt α (u t) x + gradientAt (p t) x = F t x

def FracForcedPeriodicIsMild (α : ℝ) : Prop :=
  ∀ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) (F : ℝ → Space → Space) (a b : ℝ), a < b →
    IsFracForcedPeriodicSolution α u p F a b → IsFracTorusForcedMildOnIcc α (fun t => toV (u t)) F a b

end Breakdown.Periodic
