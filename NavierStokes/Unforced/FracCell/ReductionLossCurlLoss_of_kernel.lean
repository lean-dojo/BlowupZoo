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
# The loss of the curl error, from a bound of a Newtonian potential

## Motivation

On the cells the certificate replaces the curl of the centre field by a model. Its clause
`curlLoss_bound` bounds the error term `∫ w_c |E|² |v|²`, where `E` is the difference of the two
on the cell region (`curlError`) and `w_c` is the cell weight, by the gradient of the field `v`.
This module derives the clause from a potential bound of `w_c |E|²`. It serves the analogue with
fractional dissipation, in the loss constants of the cell certificate (question `unforced`).

## The idea

If the Newtonian potential of `w_c |E|²` is at most `Λ` at every point, then
`∫ w_c |E|² |v|² ≤ Λ ∫ |∇v|²` by the statement `KernelPotentialStatement`. Taking square roots
and using `√Λ ≤ curlLoss` gives the clause.

## Main results

The module has one theorem.

* **all** `Breakdown.CellCert.Reduction.curlLoss_of_kernel`: assume `KernelPotentialStatement`,
  cell data `c`, `KernelBound (fun y => c.cellWeight y · |c.curlError y|²) Λ` and
  `√Λ ≤ c.curlLoss`. Then for every field `(v, G, H)` of second order,
  `√(∫ c.cellWeight · |c.curlError|² |v|²) ≤ c.curlLoss · √(∫ entrySq G)`.

## Relations

Uses `Breakdown.CellCert.Reduction.KernelPotentialStatement` and
`Breakdown.CellCert.Reduction.KernelBound` of `NavierStokes.Unforced.FracCell.ReductionLossDefs`.
`NavierStokes.Unforced.FracCell.FinalChain` applies the theorem to
`Breakdown.CellCert.Reduction.kernelPotential`, with the potential bound from
`Breakdown.CellCert.Reduction.kernelBound_of_cellSums`, and obtains the clause `curlLoss_bound`
of `Breakdown.CellCert.IsFracCell`.

## What stays open

The potential bound of `w_c |E|²` and the inequality `√Λ ≤ c.curlLoss` are hypotheses. The
statement `KernelPotentialStatement` is a hypothesis here; it is proved in
`NavierStokes.Unforced.FracCell.ReductionLossKernelPotential`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

theorem curlLoss_of_kernel (hK : KernelPotentialStatement) {k N : ℕ} (c : FracCellData k N) (Λ : ℝ)
    (hV : KernelBound (fun y => c.cellWeight y * ‖c.curlError y‖ ^ 2) Λ) (hbound : Real.sqrt Λ ≤ c.curlLoss) :
    ∀ v G H, IsSecondOrderField c.order v G H →
      Real.sqrt (∫ y, c.cellWeight y * ‖c.curlError y‖ ^ 2 * ‖v y‖ ^ 2) ≤ c.curlLoss * Real.sqrt (∫ y, entrySq (G y)) := by
  intro v G H hs
  have hp : IsGradientPair v G :=
    ⟨hs.measurable_velocity, hs.velocity_six, hs.measurable_gradient, hs.gradient_two, hs.weak_gradient⟩
  have hle := (hK _ Λ hV v G hp).2
  have hE : 0 ≤ ∫ y, entrySq (G y) :=
    integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  calc Real.sqrt (∫ y, c.cellWeight y * ‖c.curlError y‖ ^ 2 * ‖v y‖ ^ 2)
      ≤ Real.sqrt (Λ * ∫ y, entrySq (G y)) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt Λ * Real.sqrt (∫ y, entrySq (G y)) := Real.sqrt_mul' _ hE
    _ ≤ c.curlLoss * Real.sqrt (∫ y, entrySq (G y)) :=
      mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _)

end Reduction

end CellCert

end Breakdown
