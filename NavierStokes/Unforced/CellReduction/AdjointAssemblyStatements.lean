/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointEntryDefs

/-!
# Two auxiliary propositions for the assembly of the adjoint defect

The assembly of the clause `adjoint_defect` needs two facts besides its five estimates, and we state
them here as propositions without proof. `Breakdown.AdjointDefect.WeightedPairingIntegrableHolds`
says that a field `v` in `L⁶` on time slices with weak gradient in `L²` over a period pairs
integrably with every `T` such that `∫₀¹ ∫ |y|² |T|² < ∞`.
`Breakdown.AdjointDefect.CentreResidualFieldHolds` says that, for an adjoint field, a flow piece and
pin data, the adjoint transport and the pin flux form a residual field with the same rate.
`Breakdown.AdjointDefect.adjointDefectBridge_of_parts` takes both as hypotheses.

## Motivation

The assembly of the clause `adjoint_defect` needs two facts besides the five estimates of
`NavierStokes.Unforced.CellReduction.AdjointStatements`. This module states them as
propositions, so that the proof modules import the statements and not each other. It serves
the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

The first proposition says that a field `v` with `v σ` in `L⁶` and weak gradient in `L²` over a
period pairs integrably with every field `T` such that `∫₀¹ ∫ |y|² |T|² < ∞`. The second says
that for an adjoint field `ζ` with rate `γ`, a flow piece `W` and pin data, the adjoint
transport of `ζ` at `W` and the pin flux form a residual field with the same rate `γ` and some
constant. The pin flux is `∇ζ` minus a combination of the antisymmetric gradients of the
generators of the pin data; the gradients of the generators take the place of the pins, the
matrix fields of the certificate.

## Main results

The module has definitions only.

* **definition** `Breakdown.AdjointDefect.WeightedPairingIntegrableHolds`: the first
  proposition, for all measurable `v`, `G`, `T` on `ℝ × ℝ³`.
* **definition** `Breakdown.AdjointDefect.CentreResidualFieldHolds`: the second proposition,
  for every entry `r`, every family of pins, every real `P` and every field `W`.

## Relations

The classes of fields come from `NavierStokes.Unforced.CellReduction.AdjointEntryDefs`.
`Breakdown.AdjointDefect.weightedPairingIntegrable_proof` and
`Breakdown.AdjointDefect.centreResidualField_proof` prove the two propositions, and
`Breakdown.AdjointDefect.adjointDefectBridge_of_parts` takes them as hypotheses.

## What stays open

Nothing is proved here. Both propositions are proved in the modules
`NavierStokes.Unforced.CellReduction.AdjointAssemblyPairing` and
`NavierStokes.Unforced.CellReduction.AdjointAssemblyCentre`.
-/

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

/-- The proposition that a field `v` with slices in `L⁶` and weak gradient `G` in `L²` over a period
pairs integrably with weighted `L²` fields. For measurable `v`, `G`, `T` on `ℝ × ℝ³` with `G σ` the
weak gradient of `v σ` and `∫ |v σ|⁶ < ∞` for almost every `σ`, `∫₀¹ ∫ |G|² < ∞` and
`∫₀¹ ∫ |y|² |T|² < ∞`, the pairing `⟨v, T⟩` is integrable on `[0, 1] × ℝ³`. -/
def WeightedPairingIntegrableHolds : Prop :=
  ∀ (v T : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)),
    AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume →
    AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume →
    (∀ᵐ σ, IsWeakGradient (v σ) (G σ)) →
    (∀ᵐ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) < ⊤) →
    periodLIntegral (fun σ y => matSq (G σ y)) < ⊤ →
    AEStronglyMeasurable (fun z : ℝ × Space => T z.1 z.2) volume →
    periodLIntegral (fun σ y => ‖y‖ ^ 2 * ‖T σ y‖ ^ 2) < ⊤ →
    Integrable (fun z : ℝ × Space => inner ℝ (v z.1 z.2) (T z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)

/-- The proposition that the adjoint transport of an adjoint field and its pin flux form a residual
field with the same rate. For every entry `r`, every family of pins `χ`, every real `P` and every
field `W`: if `IsAdjointField r.field C γ`, `IsFlowPiece W D` and `IsPinData χ r.pins C' R₀`, then
`IsResidualField (adjointTransport P W r.field) r.pinFlux C'' γ` for some `C''`. -/
def CentreResidualFieldHolds : Prop :=
  ∀ {k : ℕ} (r : AdjointDefectEntry k) (χ : Fin k → ℝ → Space → (Space →L[ℝ] Space))
    (P C γ D C' R₀ : ℝ) (W : ℝ → Space → Space),
    IsAdjointField r.field C γ → IsFlowPiece W D → IsPinData χ r.pins C' R₀ →
      ∃ C'' : ℝ, IsResidualField (adjointTransport P W r.field) r.pinFlux C'' γ

end AdjointDefect

end Breakdown
