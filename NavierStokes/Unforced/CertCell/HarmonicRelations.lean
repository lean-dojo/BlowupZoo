/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.CertCell.LocalRelations

/-!
# The linear relations of a cell layout hold for the data of each time harmonic

The data of an admissible field in a cell layout satisfy finitely many linear relations, and we
carry them over to the data of each time harmonic. The main result is
`Breakdown.CertCell.CellCalculus.harmonicRelations_holds`: if `HarmonicLiftStatement` holds, then
`∑_d L.relationRow ρ d * harmonicData L ν v G H Pg d = 0` for every relation `ρ` of a harmonic
layout `L`. Here `(v, G, H)` is a periodic field of second order, `Pg` a periodic pressure and `ν`
any integer. `NavierStokes.Unforced.CertCell.CellLayerPartProofs` applies it to
`Breakdown.CertCell.CellCalculus.harmonicLift_holds`.

## Motivation

In a cell layout the data of an admissible field satisfy finitely many linear relations
(`relationRow`). The data of a time harmonic of a perturbation are defined as the data of its
cosine part plus `i` times the data of its sine part (`harmonicData`). Do they satisfy the
same relations? The module proves the proposition `HarmonicRelationsStatement`. It serves the
cell calculus of the cell layer (question `unforced`): the proposition is a hypothesis of the
statement that the rows of the tree match the fields
(`Breakdown.CertCell.Assembly.RowsMatchFieldsHolds`).

## The idea

By the harmonic lift the cosine and the sine harmonics of `(v, G, H)` are local fields of
second order. By `IsPeriodicPressure` the two harmonics of the pressure gradient are gradient
fields. So the tuples `cosTuple` and `sinTuple` are locally admissible, and each of them
satisfies the relations of the layout (`localRelationsHold`). The relations are linear, so
they hold for the complex combination.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.harmonicRelations_holds`: assume
  `HarmonicLiftStatement`. Then for every harmonic layout `IsHarmonicLayout m K B modes L`,
  every `(v, G, H)` with `IsPeriodicSecondOrder`, every `Pg` with `IsPeriodicPressure`, every
  integer `ν` and every relation index `ρ` of `L`:
  `∑_d L.relationRow ρ d * harmonicData L ν v G H Pg d = 0`.

## Relations

The module uses `Breakdown.CertCell.LocalField.localRelationsHold` of
`NavierStokes.Unforced.CertCell.LocalRelations`. The statement and `harmonicData`
are in `NavierStokes.Unforced.CertCell.CellCalculusStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`.

## What stays open

The harmonic lift is a hypothesis here; `NavierStokes.Unforced.CertCell.HarmonicProfiles`
proves it. Nothing else is assumed.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CertCell.CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

/-- The lift of time harmonics gives the linear relations of a cell layout for the data of each time
harmonic. If `HarmonicLiftStatement` holds, then for a harmonic layout `L`,
`IsPeriodicSecondOrder v G H`, `IsPeriodicPressure Pg`, every `ν` and every relation index `ρ`,
`∑_d L.relationRow ρ d * harmonicData L ν v G H Pg d = 0`. The proof shows that `cosTuple` and
`sinTuple` are locally admissible, applies `Breakdown.CertCell.LocalField.localRelationsHold` to
each, and uses that `harmonicData` is the data of the first plus `i` times the data of the second.
-/
theorem harmonicRelations_holds (h1 : HarmonicLiftStatement) : HarmonicRelationsStatement := by
  intro m K B modes L hL v G H Pg hP hPg ν ρ
  obtain ⟨c, S, _, _, hcl⟩ := hL
  obtain ⟨hc, hs, _⟩ := h1 m v G H hP ν
  have hac : IsLocalAdmissible (cosTuple ν v G H Pg) := ⟨hc, (hPg.harmonic_gradient ν).1⟩
  have has : IsLocalAdmissible (sinTuple ν v G H Pg) := ⟨hs, (hPg.harmonic_gradient ν).2⟩
  have e1 := localRelationsHold c K S B L hcl _ hac ρ
  have e2 := localRelationsHold c K S B L hcl _ has ρ
  unfold harmonicData
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ Complex.I, ← Finset.mul_sum, e1, e2, mul_zero,
    add_zero]

end Breakdown.CertCell.CellCalculus
