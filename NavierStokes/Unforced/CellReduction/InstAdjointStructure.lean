/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.CellReduction.InstParamsBounded
public import NavierStokes.Unforced.CellReduction.InstProfileSplit

/-!
# The adjoint entries of a cell system have the structure that the adjoint defect needs

The bridge of the adjoint defect asks each adjoint entry for `AdjointDefectStructure`: an adjoint
field with a curl potential, a split of the profile into flow pieces, and an affine `1/P`.
`Breakdown.CellReduction.Instantiation.adjointStructure_holds_of` derives it for a cell system from
`AdjointFieldHolds` and `ProfilePiecesFlowHolds`, if the entries have the links `AdjointEntryLinks`.
The other hypotheses are nonzero scales, `InstantiationBounded` and the affine form of `1/P`.
`Breakdown.CellLayerSystem.isExtendedCertificate_of_parts` takes the conclusion as a hypothesis.

## Motivation

The bridge of the adjoint defect asks, for each index `j` of the adjoint set, for the
structure `AdjointDefectStructure`: the entry gives the adjoint field and the coupling
coefficients, the field is an adjoint field with a curl potential, the profile splits into
flow pieces, and the inverse period is affine in the parameter. This module derives the
structure from the links between the entries and the shape data of a cell system. It serves
the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

The links `AdjointEntryLinks` say that the field of the entry is the shape field of the
adjoint, that the fitted set is empty, that the centre and the free pieces are the centre
field and the tangent fields of the profile at the parameter `q`, and that the centre period
and the period rates are the centre frequency and the tangent frequencies of the offset
expansion. So the profile split is the affine form `W_q = centre_q + Σ qᵢ tangent_{q,i}` of
the shape profile, and the period split is the affine form of `1/P`. The class of the field
comes from `AdjointFieldHolds`. The pieces are flow pieces with one constant, because the box
of parameters is bounded.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.adjointStructure_holds_of`: `AdjointFieldHolds`
  and `ProfilePiecesFlowHolds` imply `AdjointStructureHolds`. That is: for cell layer data
  with nonzero scales, entries with `InstantiationBounded`, the affine form of `1/P` and
  `AdjointEntryLinks`, every `j` of the adjoint set satisfies
  `AdjointDefectStructure D.cert j (r j)`.

This is the only declaration of the module.

## Relations

The propositions are defined in `NavierStokes.Unforced.CellReduction.InstanceStatements`. The
proof uses `Breakdown.CellReduction.Instantiation.paramsBounded_holds` and
`Breakdown.CellReduction.Instantiation.profileSplit_holds`.
`Breakdown.CellReduction.Instantiation.adjointField_holds_of` and
`Breakdown.CellReduction.Instantiation.profilePiecesFlow_of` supply the two hypotheses.
`Breakdown.CellLayerSystem.isExtendedCertificate_of_parts` takes the conclusion and passes the
structure to the bridge of the adjoint defect.

## What stays open

Nothing beyond the hypotheses on the data: `InstantiationBounded`, the affine form of the
inverse period and `AdjointEntryLinks` are conditions of a cell system.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

/-- `AdjointFieldHolds` and `ProfilePiecesFlowHolds` imply `AdjointStructureHolds`. That is: for
cell layer data with nonzero scales, entries with `InstantiationBounded`, the affine form of `1/P`
and `AdjointEntryLinks`, every `j` of the adjoint set satisfies
`AdjointDefectStructure D.cert j (r j)`. -/
theorem adjointStructure_holds_of (hA : AdjointFieldHolds)
    (hP : ProfilePiecesFlowHolds) : AdjointStructureHolds := by
  intro k C nE nM D R Pr Z O r hscale hcert hperiod hlinks j hj
  obtain ⟨hR, _, hZ⟩ := hcert
  have hfield : ∀ q, D.cert.adjoint j q = (r j).field := fun q => by
    rw [hZ.adjoint_eq j hj q, hlinks.field_eq j hj]
  have hfacts := hA D Z hZ
  obtain ⟨A, Cf, hclass, hpot⟩ := hfacts.field j hj
  obtain ⟨M, hM⟩ := paramsBounded_holds D.cert hscale
  obtain ⟨B, hB⟩ := hP D R M hR
  have hempty := hlinks.fitted_empty j hj
  refine
    { adjoint_eq := fun q _ => hfield q
      coupling_eq := fun q hq l => hlinks.coupling_eq j hj q hq l
      field_class := ⟨Cf, 3, by simpa [hfield 0] using hclass 0⟩
      field_potential := ⟨A, Cf, 2, by simpa [hfield 0] using hpot 0⟩
      pieces := ⟨B, ?_, ?_, ?_⟩
      profile_split := ?_
      period_split := ?_ }
  · intro q hq
    rw [hlinks.centre_eq j hj]
    exact (hB q (hM q hq)).1
  · intro i hi
    rw [hempty] at hi
    exact absurd hi (Finset.notMem_empty i)
  · intro q hq i _
    rw [hlinks.free_eq j hj q i]
    exact (hB q (hM q hq)).2 i
  · intro q _ σ y
    rw [hempty, Finset.sum_empty, Finset.compl_empty, add_zero, hlinks.centre_eq j hj,
      profileSplit_holds D R hR q σ y]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [hlinks.free_eq j hj q i]
  · intro q hq
    rw [hperiod q hq, hlinks.centrePeriod_eq j hj, hlinks.periodRate_eq j hj]

end Instantiation

end CellReduction

end Breakdown
