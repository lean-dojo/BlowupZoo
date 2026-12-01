/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionLossDefs

/-!
# The strain loss, from a bound of the operator norm

## Motivation

On the cells the certificate replaces the strain of the centre field by a model. Its clause
`strainLoss_bound` bounds the quadratic form of the difference of the two (`strainError`) at
every point. This module derives the clause from a bound of the operator norm of the
difference. It serves the analogue with fractional dissipation, in the loss constants of the
cell certificate (question `unforced`).

## The idea

For a linear map `E` of `ℝ³` the Cauchy-Schwarz inequality gives
`⟨u, E u⟩ ≤ |u| |E u| ≤ ‖E‖ |u|²`. If `‖E(y)‖ ≤ L` at every point and `L ≤ strainLoss`, the
clause follows.

## Main results

The module has one theorem.

* **all** `Breakdown.CellCert.Reduction.strainLoss_of_opNorm`: for cell data `c` and a number
  `L` with `‖c.strainError y‖ ≤ L` at every `y` and `L ≤ c.strainLoss`:
  `⟨u, c.strainError y u⟩ ≤ c.strainLoss · |u|²` for every `y` and every vector `u`.

## Relations

Uses the cell data `Breakdown.CellCert.FracCellData`. `NavierStokes.Unforced.FracCell.FinalChain`
applies the theorem and obtains the clause `strainLoss_bound` of `Breakdown.CellCert.IsFracCell`.

## What stays open

The bound `L` of the operator norm of the strain error at every point is a hypothesis.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

theorem strainLoss_of_opNorm {k N : ℕ} (c : FracCellData k N) (L : ℝ) (hL : ∀ y, ‖c.strainError y‖ ≤ L)
    (hle : L ≤ c.strainLoss) :
    ∀ y (u : Space), inner ℝ u (c.strainError y u) ≤ c.strainLoss * ‖u‖ ^ 2 := by
  intro y u
  have h1 : inner ℝ u (c.strainError y u) ≤ ‖u‖ * ‖c.strainError y u‖ := real_inner_le_norm _ _
  have h2 : ‖c.strainError y u‖ ≤ ‖c.strainError y‖ * ‖u‖ := (c.strainError y).le_opNorm u
  have h3 : ‖c.strainError y‖ * ‖u‖ ≤ c.strainLoss * ‖u‖ :=
    mul_le_mul_of_nonneg_right ((hL y).trans hle) (norm_nonneg u)
  calc inner ℝ u (c.strainError y u) ≤ ‖u‖ * ‖c.strainError y u‖ := h1
    _ ≤ ‖u‖ * (c.strainLoss * ‖u‖) := mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg u)
    _ = c.strainLoss * ‖u‖ ^ 2 := by ring

end Reduction

end CellCert

end Breakdown
