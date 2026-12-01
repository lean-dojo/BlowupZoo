/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowParts
public import NavierStokes.Unforced.CertCell.AssemblyPotentialParts
public import NavierStokes.Unforced.CertCell.AssemblyExteriorValueSets
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The list of the propositions of the cell layer

The proof of the cell layer is organized as a list of propositions, proved in separate modules, and
here we define the structure that holds the whole list. `Breakdown.CertCell.CellLayerParts` has 25
fields, from the initial state bound and the cell form assembly to the gauge statement and the
relations of the harmonic data. Three of the propositions are defined here, among them
`Breakdown.CertCell.CellResidualFromConditions`, the residual bound of each cell under the assembly
conditions. `Breakdown.CertCell.cellLayerParts_closed` proves the structure, and
`Breakdown.CertCell.cellJunctions_of_parts` uses it.

## Motivation

The proof of the cell layer is organized as a list of propositions, each proved in a module
of its own. This module defines the structure that holds the whole list, and three of the
propositions. It serves the cell layer, which derives the coercive estimate of an extended
certificate from a cell system (question `unforced`).

## The idea

`CellLayerParts` has 25 fields. They are: the initial state bound and the cell form assembly;
the bounds of the pair shares and of the credit leaves; the shape statements for scaled jets
and the support radius; the actuator pairing; the finiteness of the negative form; the tree
certificate; the row shares and the instance parts; the regularity of the fields; the
statements on the unresolved modes and on the exterior of the mesh; the recovery of the
pressure and its reflection symmetry; the residual bound of each cell; the tree state; the
three statements that link the rows of the tree entry to the fields; the gauge statement; and
the relations of the harmonic data. A proof of `CellLayerParts` is all that the top theorem
needs besides the conditions on the data.

## Main results

The module has only definitions.

* **definition** `Breakdown.CertCell.CellLayerParts`: the structure of the 25 propositions.
* **definition** `Breakdown.CertCell.CellResidualFromConditions`: for all data with a finite
  negative form, `(D.pieces q).c = D.coercivity` on the parameter set, positive slack weights,
  `Assembly.AssemblyConditions D R A P W` and `Assembly.CellStatesIn D R (Assembly.InRowRange W)`,
  every cell `K` satisfies `IsResidualFormBound D R K (R.cellForm K − energyLeafForm D R K)`.
* **definition** `Breakdown.CertCell.FieldGaugeParts`: for every tree entry `T`,
  `T.gauge.Conditions` implies `T.FieldGaugeHolds`.
* **definition** `Breakdown.CertCell.PressureFlipParts`: for all data, `Assembly.PressureFacts D`
  implies `Assembly.ChosenPressureFlips D`.

## Relations

The fields refer to propositions of `NavierStokes.Unforced.CertCell.TopStatements`,
`NavierStokes.Unforced.CertCell.AssemblyStatements`,
`NavierStokes.Unforced.CertCell.CellCalculusStatements` and other statements modules.
`Breakdown.CertCell.cellLayerParts_closed` (`NavierStokes.Unforced.CertCell.CellLayerClosed`)
proves the structure, and `Breakdown.CertCell.cellJunctions_of_parts`
(`NavierStokes.Unforced.CertCell.CellLayerJunctions`) uses it.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdown` imports this module.

## What stays open

Nothing is proved here. The propositions quantify over all data; they are statements of
analysis and algebra, not conditions on a cell system.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

/-- The proposition that, under the assembly conditions, every cell `K` satisfies
`IsResidualFormBound D R K (R.cellForm K − energyLeafForm D R K)`. The hypotheses on the data are a
finite negative form, `(D.pieces q).c = D.coercivity` on the parameter set, positive slack weights,
`Assembly.AssemblyConditions D R A P W` and `Assembly.CellStatesIn D R (Assembly.InRowRange W)`. -/
def CellResidualFromConditions : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (A : Assembly.AssemblyEntry D R) (P : Assembly.CouplingEntries D R) (T : TreeEntry D R)
    (W : Assembly.RowEntry D R T),
    FormNegFinite D D.coercivity → (∀ q ∈ D.cert.params, (D.pieces q).c = D.coercivity) →
    (∀ K, ∀ ι ∈ R.pairSlackLabels K, 0 < R.pairSlackWeight K ι) →
    Assembly.AssemblyConditions D R A P W → Assembly.CellStatesIn D R (Assembly.InRowRange W) →
    ∀ K, CellCalculus.IsResidualFormBound D R K (R.cellForm K - CellCalculus.energyLeafForm D R K)

/-- The proposition that for every tree entry `T`, `T.gauge.Conditions` implies `T.FieldGaugeHolds`.
-/
def FieldGaugeParts : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R), T.gauge.Conditions → T.FieldGaugeHolds

/-- The proposition that for all cell layer data `D`, `Assembly.PressureFacts D` implies
`Assembly.ChosenPressureFlips D`. The latter says that the pressure gradient chosen for an
admissible tuple commutes with the flip almost everywhere. -/
def PressureFlipParts : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM), Assembly.PressureFacts D →
    Assembly.ChosenPressureFlips D

/-- The list of the 25 propositions of the cell layer, as the fields of one structure. They run from
the initial state bound and the cell form assembly to the gauge statement and the relations of the
harmonic data. Each field is a statement, and `Breakdown.CertCell.cellLayerParts_closed` proves the
structure. -/
structure CellLayerParts : Prop where
  initial_state : InitialStateHolds
  cell_form : CellCalculus.CellFormAssemblyStatement
  pair_shares : InstancePair.PairSharesFromSurrogateProfiles
  credit_leaves : CreditEval.CreditLeavesBoundHolds
  scaled_jets : GivenShape.ScaledJetParts
  actuator_pairing : ActuatorPairingHolds
  form_negative : FormNegFiniteHolds
  state_certificate : Certificate.StateEnclosureCertificateNonneg
  support_radius : GivenShape.CompactFieldSupportRadius
  row_shares : RowSharesOfInstanceHolds
  instance_parts : Instance.InstanceParts
  true_field : Assembly.TrueFieldRegularHolds
  off_modes : Assembly.OffModesVanishHolds
  exterior : Assembly.ExteriorNonnegHolds
  exterior_stretch : Assembly.ExteriorStretchChargedHolds
  exterior_values : Assembly.ExteriorValuesChargeHolds
  pressure : Assembly.PressureRecoveryHolds
  residual : CellResidualFromConditions
  tree_state : Assembly.TreeStateHolds
  rows_fields : Assembly.RowsMatchFieldsHolds
  rows_state : Assembly.RowsMatchStateOfFieldsHolds
  states_in : Assembly.CellStateInRowRangeHolds
  field_gauge : FieldGaugeParts
  pressure_flip : PressureFlipParts
  relations : CellCalculus.HarmonicRelationsStatement

section Closure

variable {k : ℕ} {C : Type} {nE nM : ℕ}

end Closure

end CertCell

end Breakdown
