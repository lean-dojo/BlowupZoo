/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements

/-!
# The recovery of a pressure from its five parts

A perturbation solves the linearized equation only against divergence-free test fields, so no
pressure is given. The one theorem,
`Breakdown.CertCell.Assembly.pressureRecoveryHolds_of_pressureParts`, derives
`PressureRecoveryHolds` from five propositions taken as hypotheses: with `PressureFacts`, the
remainder of the equation for an admissible tuple is a periodic pressure.
`Breakdown.CertCell.pressureRecovery_closed` in `NavierStokes.Unforced.CertCell.CellLayerPartProofs`
applies it to the five proofs, among them `Breakdown.CertCell.Assembly.annihilatorGradient_holds`
and `Breakdown.CertCell.Assembly.harmonicAnnihilator_holds`.

## Motivation

A perturbation solves the linearized equation only against divergence-free test fields, so no
pressure is given. The cell calculus needs one: a periodic field whose harmonics in time are
gradients. This module composes the five statements that produce it. It serves the cell layer
(question `unforced`), in the recovery of a pressure.

## The idea

For an admissible tuple, replace the right side `F` by its flip average, which is again a
right side. The remainder is the flip average minus the other terms of the equation,
`g - ΔH + coupling + ∑ κᵢ bᵢ`, where `ΔH` is the trace of the second derivative. It is
measurable, periodic and locally square integrable, and it is orthogonal to all
divergence-free test fields on time and space. Then each of its harmonics in time is
orthogonal to all divergence-free test fields on space, and such a field is a gradient. So
the remainder is a periodic pressure.

## Main results

* **all** `Breakdown.CertCell.Assembly.pressureRecoveryHolds_of_pressureParts`: the
  propositions `AnnihilatorGradientHolds`, `HarmonicAnnihilatorHolds`,
  `FlipAverageRightSideHolds`, `RemainderAnnihilatesHolds` and `RemainderRegularHolds` give
  `PressureRecoveryHolds`: for cell layer data with `PressureFacts` and every admissible
  tuple, the remainder field is a periodic pressure (`PressureRecovered`).

The module has only this theorem.

## Relations

The six propositions are stated in `NavierStokes.Unforced.CertCell.AssemblyStatements`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` applies this theorem to
`Breakdown.CertCell.Assembly.annihilatorGradient_holds`,
`Breakdown.CertCell.Assembly.harmonicAnnihilator_holds`,
`Breakdown.CertCell.Assembly.flipAverageRightSide_holds`,
`Breakdown.CertCell.Assembly.remainderAnnihilates_holds` and
`Breakdown.CertCell.Assembly.remainderRegular_holds`.

## What stays open

The five parts are hypotheses of this theorem; each is proved in its own module. The facts
`PressureFacts` on the data are a hypothesis of the conclusion.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCalculus

/-- Five propositions on annihilators, the flip average and the remainder imply
`PressureRecoveryHolds`. They are `AnnihilatorGradientHolds`, `HarmonicAnnihilatorHolds`,
`FlipAverageRightSideHolds`, `RemainderAnnihilatesHolds` and `RemainderRegularHolds`. The conclusion
says that for cell layer data with `PressureFacts` and every admissible tuple `x`, `flipAverage x.F`
minus the terms of the linearized equation is a periodic pressure (`PressureRecovered`). -/
theorem pressureRecoveryHolds_of_pressureParts (hA : AnnihilatorGradientHolds)
    (hH : HarmonicAnnihilatorHolds) (hF : FlipAverageRightSideHolds) (hS : RemainderAnnihilatesHolds)
    (hR : RemainderRegularHolds) : PressureRecoveryHolds := by
  intro k C nE nM D hD q hq x
  obtain ⟨hFm, hFp, hF2, hFr⟩ := hF D hD q hq x
  obtain ⟨hRm, hRp, hRl⟩ :=
    hR D hD q hq x.v x.G x.H x.g x.perturbation x.κ (flipAverage x.F) hFm hFp hF2
  have hSa := hS D hD q hq x.v x.G x.H x.g x.perturbation x.κ (flipAverage x.F) hFm hFp hF2 hFr
  have hHa := hH _ hRm hRp hRl hSa
  refine ⟨hRm, hRp, hRl, fun ν => ?_⟩
  obtain ⟨hcm, hsm, hcl, hsl, hco, hso⟩ := hHa ν
  exact ⟨hA _ hcm hcl hco, hA _ hsm hsl hso⟩

end Assembly

end CertCell

end Breakdown
