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
# The loss of the curl gradient error, from a bound of a Newtonian potential

## Motivation

On the cells the certificate replaces the gradient of the curl of the centre field by a model.
Its clause `curlGradLoss_bound` bounds the error term `∫ |E|² |v|²`, where `E` is the difference
of the two (`curlGradError`), by the gradient of the field `v`. This module derives the clause
from a potential bound of `|E|²`. It serves the analogue with fractional dissipation, in the
loss constants of the cell certificate (question `unforced`).

## The idea

If the Newtonian potential of `|E|²` is at most `Λ` at every point, then
`∫ |E|² |v|² ≤ Λ ∫ |∇v|²` by the statement `KernelPotentialStatement`. Taking square roots and
using `√Λ ≤ curlGradLoss` gives the clause.

## Main results

The module has one theorem.

* **all** `Breakdown.CellCert.Reduction.curlGradLoss_of_kernel`: assume
  `KernelPotentialStatement`, cell data `c`, `KernelBound (fun y => |c.curlGradError y|²) Λ` and
  `√Λ ≤ c.curlGradLoss`. Then for every field `(v, G, H)` of second order,
  `√(∫ |c.curlGradError|² |v|²) ≤ c.curlGradLoss · √(∫ entrySq G)`.

## Relations

Uses `Breakdown.CellCert.Reduction.KernelPotentialStatement` and
`Breakdown.CellCert.Reduction.KernelBound` of `NavierStokes.Unforced.FracCell.ReductionLossDefs`.
`NavierStokes.Unforced.FracCell.FinalChain` applies the theorem to
`Breakdown.CellCert.Reduction.kernelPotential`, with the potential bound from
`Breakdown.CellCert.Reduction.kernelBound_of_cellSums`, and obtains the clause
`curlGradLoss_bound` of `Breakdown.CellCert.IsFracCell`.

## What stays open

The potential bound of `|E|²` and the inequality `√Λ ≤ c.curlGradLoss` are hypotheses. The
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

theorem curlGradLoss_of_kernel (hK : KernelPotentialStatement) {k N : ℕ} (c : FracCellData k N) (Λ : ℝ)
    (hV : KernelBound (fun y => ‖c.curlGradError y‖ ^ 2) Λ) (hbound : Real.sqrt Λ ≤ c.curlGradLoss) :
    ∀ v G H, IsSecondOrderField c.order v G H →
      Real.sqrt (∫ y, ‖c.curlGradError y‖ ^ 2 * ‖v y‖ ^ 2) ≤ c.curlGradLoss * Real.sqrt (∫ y, entrySq (G y)) := by
  intro v G H hv
  have hpair : IsGradientPair v G :=
    ⟨hv.measurable_velocity, hv.velocity_six, hv.measurable_gradient, hv.gradient_two, hv.weak_gradient⟩
  obtain ⟨_, hle⟩ := hK _ Λ hV v G hpair
  have hE : 0 ≤ ∫ y, entrySq (G y) :=
    integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  calc Real.sqrt (∫ y, ‖c.curlGradError y‖ ^ 2 * ‖v y‖ ^ 2)
      ≤ Real.sqrt (Λ * ∫ y, entrySq (G y)) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt Λ * Real.sqrt (∫ y, entrySq (G y)) := Real.sqrt_mul' _ hE
    _ ≤ c.curlGradLoss * Real.sqrt (∫ y, entrySq (G y)) :=
        mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _)

end Reduction

end CellCert

end Breakdown
