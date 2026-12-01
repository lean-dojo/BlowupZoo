/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointAssembly
public import NavierStokes.Unforced.CellReduction.AdjointDualBounded
public import NavierStokes.Unforced.CellReduction.AdjointFreeShift
public import NavierStokes.Unforced.CellReduction.AdjointPinCharge
public import NavierStokes.Unforced.CellReduction.AdjointPotentialBound
public import NavierStokes.Unforced.CellReduction.AdjointQuadTerm
public import NavierStokes.Unforced.CellReduction.AdjointQuadraticBridge
public import NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthal
public import NavierStokes.Unforced.CellReduction.AdjointRemainderPlain
public import NavierStokes.Unforced.CellReduction.AdjointRepresentation
public import NavierStokes.Unforced.CellReduction.AdjointTestDensity
public import NavierStokes.Unforced.CellReduction.ConvectionIdentityClosed
public import NavierStokes.Unforced.CellReduction.CubicWeightProduct
public import NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose
public import NavierStokes.Unforced.CellReduction.InstAdjointField
public import NavierStokes.Unforced.CellReduction.InstAdjointStructure
public import NavierStokes.Unforced.CellReduction.InstAssembly
public import NavierStokes.Unforced.CellReduction.InstFieldDecayOrder
public import NavierStokes.Unforced.CellReduction.InstFieldPotential
public import NavierStokes.Unforced.CellReduction.InstMovedDecay
public import NavierStokes.Unforced.CellReduction.InstMovedSmooth
public import NavierStokes.Unforced.CellReduction.InstOffsetClause
public import NavierStokes.Unforced.CellReduction.InstOffsetIdentity
public import NavierStokes.Unforced.CellReduction.InstPinContinuous
public import NavierStokes.Unforced.CellReduction.InstPressureRegular
public import NavierStokes.Unforced.CellReduction.InstProfilePieces
public import NavierStokes.Unforced.CellReduction.InstStepPhase
public import NavierStokes.Unforced.CellReduction.InstWeakDivergence
public import NavierStokes.Unforced.CellReduction.MatrixFacts
public import NavierStokes.Unforced.CellReduction.PeriodGlue
public import NavierStokes.Unforced.CellReduction.PerturbationSlice
public import NavierStokes.Unforced.CellReduction.PotentialPartsClosed
public import NavierStokes.Unforced.CellReduction.ReductionClosed
public import NavierStokes.Unforced.CellReduction.SmoothShiftPieces

/-!
# A cell system contains an extended certificate, and so gives the conclusion on ℝ³

The cell chain ends here: if data of seven kinds on a mesh of cells satisfy `CellSystemCondition`,
then the conclusion on `ℝ³` holds.
`Breakdown.CellLayerSystem.spaceBreakdown_of_cell_system_condition` states it as `BreakdownOnSpace`:
for every viscosity `ν > 0` some smooth, compactly supported, divergence-free initial velocity
starts no global smooth solution of bounded energy. The proof passes through the extended
certificate of `Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition`, and Lean
has checked `CellSystemCondition` for no data. `NavierStokes.Unforced.Solution` uses the theorem.

## Motivation

This module closes the step from a cell system to an extended certificate: it feeds the
proofs of the ten bridge statements of the folder into the composition theorem. It is the end
of the cell chain inside the folder (question `unforced`), and the solution file of the
library imports it.

## The idea

A cell system is data of seven kinds on a mesh of cells with the conditions
`CellSystemCondition`. The composition theorem derives every clause of `IsExtendedCertificate`
for the data `D.cert`, with a suitable decay constant, from ten propositions: the structural
clauses of the profile given by shape data, the clause `adjoint_offset`, the bridges for
`gap_transfer`, `form_shift`, `frozen_form`, `adjoint_quadratic` and `adjoint_defect`, the
structure of the adjoint entries, the regularity of the shift pieces, and the regularity of
the potentials. Each proposition is a theorem of the folder, and this module names the ten
proofs. The second theorem composes the result with two theorems of the library: an extended
certificate gives a weak profile, and a weak profile gives the conclusion on `ℝ³`.

## Main results

Both theorems are implications from `CellSystemCondition`.

* **all** `Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition`: for all
  data `D`, `X`, `R`, `T`, `Y`, `N`, `B` with `CellSystemCondition D X R T Y N B`, the
  proposition `ExtendedCertificateHypothesis` holds.
* **all** `Breakdown.CellLayerSystem.spaceBreakdown_of_cell_system_condition`: under the same
  hypothesis, `BreakdownOnSpace` holds: for every viscosity `ν > 0` there is a smooth,
  compactly supported, divergence-free initial velocity on `ℝ³` from which no smooth solution
  on `[0, ∞) × ℝ³` with bounded energy starts.

## Relations

The composition theorem is
`Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition_of_parts`. The proofs
that enter are, among others, `Breakdown.CellReduction.Instantiation.instantiation_holds_of_open`,
`Breakdown.CellReduction.Instantiation.offsetClause_holds_of`,
`Breakdown.CertReduction.gapTransferBridgeHolds_proof`,
`Breakdown.CertReduction.formShiftBridgeHolds_proof`,
`Breakdown.CertReduction.frozenFormBridgeHolds_of_convection`,
`Breakdown.CertReduction.adjointQuadraticBridge_of`,
`Breakdown.AdjointDefect.adjointDefectBridge_of_pieces`,
`Breakdown.CellReduction.Instantiation.adjointStructure_holds_of`,
`Breakdown.CertReduction.smoothShiftPiecesHolds` and
`Breakdown.PotentialShape.potentialParts_holds`. The second theorem uses
`Breakdown.extended_certificate_orbit_proved` and `Breakdown.breakdownOnSpace_of_weak`.
`NavierStokes.Unforced.Solution` and `NavierStokes.Unforced.CertTorus.CertificateCorollary`
import the module; the latter has the statement on the torus,
`Breakdown.CellLayerSystem.torusBreakdown_of_cell_system_condition`.

## What stays open

The hypothesis. No cell system is in the repository, and the certificate of the paper is not
released, so Lean has checked `CellSystemCondition` for no data. The theorems do not say that
the Navier–Stokes equations blow up.
-/

@[expose] public section

open Breakdown.CertCell

namespace Breakdown

namespace CellLayerSystem

/-- **A cell system contains an extended certificate.** Data of the seven kinds that satisfy
`CellSystemCondition` give `ExtendedCertificateHypothesis`. Proof:
`extendedCertificate_of_cell_system_condition_of_parts`, with the ten bridge statements that the
modules of this folder prove. -/
theorem extendedCertificate_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) : ExtendedCertificateHypothesis :=
  extendedCertificate_of_cell_system_condition_of_parts
    (CellReduction.Instantiation.instantiation_holds_of_open CellReduction.Instantiation.stepPhase_holds CellReduction.Instantiation.movedFieldJointSmooth_holds CellReduction.Instantiation.movedFieldUniformDecay_holds CellReduction.Instantiation.pinValueContinuous_holds CellReduction.Instantiation.pressureFieldRegular_holds)
    (CellReduction.Instantiation.offsetClause_holds_of CellReduction.Instantiation.stepPhase_holds CellReduction.Instantiation.pressureFieldRegular_holds CellReduction.Instantiation.offsetBallIdentity_holds)
    CertReduction.gapTransferBridgeHolds_proof
    CertReduction.formShiftBridgeHolds_proof
    (CertReduction.frozenFormBridgeHolds_of_convection Breakdown.CertReduction.convectionIdentity_holds)
    (CertReduction.adjointQuadraticBridge_of (CertReduction.adjointQuadTerm_of CertReduction.matrixFacts CertReduction.perturbationSliceHolds CertReduction.energyBoundsHolds_proof CertReduction.cubicWeightProductHolds CertReduction.periodGlue) CertReduction.periodGlue)
    (AdjointDefect.adjointDefectBridge_of_pieces (AdjointDefect.representationHolds_of_density AdjointDefect.testFieldDensityHolds_proof) AdjointDefect.potentialBoundHolds_proof (AdjointDefect.dualBoundedBound_of_parts AdjointDefect.remainderPlainHolds_proof AdjointDefect.remainderAzimuthalHolds_proof) AdjointDefect.pinChargeHolds_proof AdjointDefect.freeShiftBoundHolds_proof)
    (CellReduction.Instantiation.adjointStructure_holds_of (CellReduction.Instantiation.adjointField_holds_of CellReduction.Instantiation.fieldDecayOrder_holds CellReduction.Instantiation.fieldPotential_holds CellReduction.Instantiation.classicalDivergenceWeak_holds) (CellReduction.Instantiation.profilePiecesFlow_of CellReduction.Instantiation.stepPhase_holds CellReduction.Instantiation.movedFieldUniformDecay_holds))
    CertReduction.smoothShiftPiecesHolds
    PotentialShape.potentialParts_holds
    D X R T Y N B h

/-- **From a cell system to breakdown on `ℝ³`.** Proof: the extended certificate of the cell
system (`extendedCertificate_of_cell_system_condition`) gives a weak profile
(`extended_certificate_orbit_proved`), and a weak profile gives the statement
(`breakdownOnSpace_of_weak`). -/
theorem spaceBreakdown_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) : BreakdownOnSpace :=
  breakdownOnSpace_of_weak
    (extended_certificate_orbit_proved (extendedCertificate_of_cell_system_condition D X R T Y N B h))

end CellLayerSystem

end Breakdown
