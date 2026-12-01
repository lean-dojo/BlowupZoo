/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed
public import NavierStokes.Unforced.CertTorus.Main

/-!
# From a cell system to the breakdown statement on the torus, and to both statements

## Motivation

A certificate gives a weak profile, and the construction on the torus starts from a profile.
This module closes the gap for a cell system: it states that a cell system gives the
breakdown statement on the torus, and it joins this with the statement on `ℝ³`. It is the
last step of the chain from a cell system to the two conclusions of the library (question
`unforced`).

## The idea

The module composes four theorems. A cell system gives an extended certificate. An extended
certificate gives a weak profile. If a weak profile exists, then a profile exists: the proof
shows that the orbit of a weak profile is smooth, satisfies an integral equation and decays.
A profile gives the statement on the torus. The implication from a cell system to the
statement on `ℝ³` is a theorem of the folder `CellReduction`; the second theorem of this module
is the conjunction of the two implications.

## Main results

* **all** `Breakdown.CellLayerSystem.torusBreakdown_of_cell_system_condition`: for all data
  `D`, `X`, `R`, `T`, `Y`, `N`, `B` with `CellSystemCondition D X R T Y N B`, the proposition
  `BreakdownOnTorus` holds.
* **all** `Breakdown.CellLayerSystem.spaceAndTorusBreakdown_of_cell_system_condition`: under
  the same hypothesis, `BreakdownOnSpace ∧ BreakdownOnTorus`.

## Relations

The module uses `Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition` and
`Breakdown.CellLayerSystem.spaceBreakdown_of_cell_system_condition` of
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed`,
`Breakdown.extended_certificate_orbit_proved` of `NavierStokes.Unforced.Cert.ExtendedMain`,
and `Breakdown.FarField.breakdownOnTorus_of_weak` of `NavierStokes.Unforced.CertTorus.Main`.
`NavierStokes.Unforced.Solution` uses both theorems for its statement from a cell system.

## What stays open

The hypothesis. Both theorems are implications from `CellSystemCondition`. No cell system is
in the library: the certificate of the paper is not released, and Lean has checked none of its
conditions.
-/

@[expose] public section

open Breakdown.CertCell

namespace Breakdown

namespace CellLayerSystem

/-- **From a cell system to breakdown on the torus.** Proof: the extended certificate of the cell
system (`extendedCertificate_of_cell_system_condition`) gives a weak profile, and a weak profile
gives the statement on the torus (`FarField.breakdownOnTorus_of_weak`). -/
theorem torusBreakdown_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) : BreakdownOnTorus :=
  FarField.breakdownOnTorus_of_weak
    (extended_certificate_orbit_proved (extendedCertificate_of_cell_system_condition D X R T Y N B h))

theorem spaceAndTorusBreakdown_of_cell_system_condition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)
    (h : CellSystemCondition D X R T Y N B) :
    BreakdownOnSpace ∧ BreakdownOnTorus := by
  exact ⟨spaceBreakdown_of_cell_system_condition D X R T Y N B h, torusBreakdown_of_cell_system_condition D X R T Y N B h⟩

end CellLayerSystem

end Breakdown
