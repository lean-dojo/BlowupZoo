/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchAssemble
public import NavierStokes.Unforced.CertCell.RowsMatchKeyRows
public import NavierStokes.Unforced.CertCell.RowsMatchFlux
public import NavierStokes.Unforced.CertCell.RowsMatchDerivedNormal

/-!
# The five kinds of rows match the fields, each from its key facts

The induction that shows that the rows of the tree entry match the fields needs one step for each
kind of row: key, split, flux, derived and normal.
`Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_parts` derives the five steps from seven facts,
among them `KeyHeadMatch`, `KeyFluxHolds` and `NormalSegmentHolds`, and concludes
`RowsMatchFieldsHolds`. `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_lift` in
`NavierStokes.Unforced.CertCell.RowsMatchBridge` supplies the seven facts from four inputs.

## Motivation

The induction that proves that the rows of the tree entry match the fields needs one step
for each kind of row. This module derives the five steps from the theorems on the single
kinds and from the facts on key values, and composes them. It serves the tree certificate
of the cell layer (question `unforced`).

## The idea

Each step is the theorem of its kind applied to the hypotheses collected in
`RowMatchHypotheses`. Key rows need `KeyHeadMatch` and `KeyEvalTransfer`. Split rows need in
addition `KeySplitAdditive`, and `KeyFluxHolds` for their flux tiles. Flux rows need
`KeyFluxHolds` and `SideVelocityKeyMatch`. Derived rows need that a perturbation is a
periodic field of second order, so that the harmonic relations of the layout hold. Normal
rows need `NormalSegmentHolds`. The key facts are taken as functions of the hypotheses, so
that they may use the conditions on the tree entry, for example the order of the key
layout.

## Main results

* **all** `Breakdown.CertCell.Assembly.keyRowsMatchHolds_of`: `KeyHeadMatch` and
  `KeyEvalTransfer` for the key layout of every tree entry with `RowMatchHypotheses` give
  `KeyRowsMatchHolds`.
* **all** `Breakdown.CertCell.Assembly.splitRowsMatchHolds_of`: `KeyHeadMatch`,
  `KeyEvalTransfer`, `KeySplitAdditive` and `KeyFluxHolds` give `SplitRowsMatchHolds`.
* **all** `Breakdown.CertCell.Assembly.fluxRowsMatchHolds_of`: `KeyFluxHolds` and
  `SideVelocityKeyMatch` give `FluxRowsMatchHolds`.
* **all** `Breakdown.CertCell.Assembly.derivedRowsMatchHolds_of`: if every perturbation is a
  periodic field of second order, then `DerivedRowsMatchHolds`.
* **all** `Breakdown.CertCell.Assembly.normalRowsMatchHolds_of`: `NormalSegmentHolds` gives
  `NormalRowsMatchHolds`.
* **all** `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_parts`: the seven facts
  together give `RowsMatchFieldsHolds`.

## Relations

The module uses `Breakdown.CertCell.Assembly.keyRow_fields` and
`Breakdown.CertCell.Assembly.splitRow_fields` of
`NavierStokes.Unforced.CertCell.RowsMatchKeyRows`,
`Breakdown.CertCell.Assembly.fluxRow_fields` and
`Breakdown.CertCell.Assembly.tileFlux_fields` of
`NavierStokes.Unforced.CertCell.RowsMatchFlux`, the derived and normal rows of
`NavierStokes.Unforced.CertCell.RowsMatchDerived` and
`NavierStokes.Unforced.CertCell.RowsMatchDerivedNormal`, and
`Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_kinds`. The last theorem is used by
`NavierStokes.Unforced.CertCell.RowsMatchBridge`.

## What stays open

The seven facts are hypotheses here; `NavierStokes.Unforced.CertCell.RowsMatchBridge`
supplies them from four inputs.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellCoordinates

/-- `KeyHeadMatch` and `KeyEvalTransfer` for the key layout of every tree entry with
`RowMatchHypotheses` imply `KeyRowsMatchHolds`. That proposition says that, under
`RowMatchHypotheses`, every key row maps the field data to the shifted datum of its variable if the
rows of lower rank in its cell do. -/
theorem keyRowsMatchHolds_of
    (hS : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyHeadMatch D R T.keyLayout)
    (hX : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyEvalTransfer D T.keyLayout) :
    KeyRowsMatchHolds := by
  intro k C nE nM D R e T W h q v G H g Pg hfh κ K d ⟨rd, re, im, hw⟩ _
  exact keyRow_fields W (hS D R e T W h) (hX D R e T W h) h.field_gauge h.gauge_keys.values h.real_keys h.transport
    h.cell_conditions hfh κ K d rd re im hw

/-- `KeyFluxHolds` and `SideVelocityKeyMatch`, each for every tree entry and row entry with
`RowMatchHypotheses`, imply `FluxRowsMatchHolds`. That proposition says that, under
`RowMatchHypotheses`, every flux row maps the field data to the shifted datum of its variable if the
rows of lower rank in its cell do. -/
theorem fluxRowsMatchHolds_of
    (hF : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyFluxHolds D)
    (hM : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → SideVelocityKeyMatch D R T) :
    FluxRowsMatchHolds := by
  intro k C nE nM D R e T W h q v G H g Pg hfh κ K d ⟨w, hw⟩ hprev
  exact fluxRow_fields W (hF D R e T W h) (hM D R e T W h) (TreeEntry.fieldKeyConj_holds T) h.field_gauge
    h.cell_conditions h.rows.key_order hfh κ K d w hw hprev

/-- Split rows match the fields, `SplitRowsMatchHolds`, given four facts on key values. The facts
are `KeyHeadMatch`, `KeyEvalTransfer` and `KeySplitAdditive` for the key layout of the tree and
`KeyFluxHolds D`, each for every tree entry and row entry with `RowMatchHypotheses`. The proof is
`splitRow_fields`, with `tileFlux_fields` for the tiles that use the flux vector. -/
theorem splitRowsMatchHolds_of
    (hS : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyHeadMatch D R T.keyLayout)
    (hX : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyEvalTransfer D T.keyLayout)
    (hA : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeySplitAdditive D T.keyLayout)
    (hF : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyFluxHolds D) :
    SplitRowsMatchHolds := by
  intro k C nE nM D R e T W h q v G H g Pg hfh κ K d ⟨w, hw⟩ _
  exact splitRow_fields W (hS D R e T W h) (hX D R e T W h) (hA D R e T W h) h.field_gauge h.gauge_keys.values
    h.real_keys h.transport h.cell_conditions hfh κ K d w hw
    (fun hgeom j hj => tileFlux_fields W (hF D R e T W h) (TreeEntry.fieldKeyConj_holds T) h.field_gauge
      h.cell_conditions h.rows.key_order hfh κ K d w hgeom hw j hj)

/-- If every perturbation is a periodic field of second order (`IsPeriodicSecondOrder`), then
`DerivedRowsMatchHolds` holds. That proposition says that, under `RowMatchHypotheses`, every derived
row maps the field data to the shifted datum of its variable if the rows of lower rank in its cell
do. -/
theorem derivedRowsMatchHolds_of
    (hP : ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
      IsPerturbation Γ P v G H g → IsPeriodicSecondOrder v G H) :
    DerivedRowsMatchHolds := by
  intro k C nE nM D R e T W h q v G H g Pg hfh κ K d ⟨rows, mult, hw⟩ hprev
  obtain ⟨-, -, hpert, hPg, -⟩ := hfh
  exact W.derived_row_fields K d rows mult hw v G H Pg κ
    (fun ρ => h.relations _ _ _ _ _ ((h.cell_conditions.layouts_valid K).layout_valid d.1.1 d.1.2) v G H Pg
      (hP _ _ v G H g hpert) hPg _ ρ)
    (fun d' hne hc => hprev ⟨d.1, d'⟩ (hw.2.2.1 d' hne hc).1 (hw.2.2.1 d' hne hc).2)

/-- `NormalSegmentHolds` implies `NormalRowsMatchHolds`. The hypothesis is the identity
`NormalSegmentIdentity` for the harmonic data of a perturbation and a periodic pressure in every
harmonic layout. The conclusion says that, under `RowMatchHypotheses`, every normal row maps the
field data to the shifted datum of its variable if the rows of lower rank in its cell do. -/
theorem normalRowsMatchHolds_of (hN : NormalSegmentHolds) : NormalRowsMatchHolds := by
  intro k C nE nM D R e T W h q v G H g Pg hfh κ K d ⟨pcoef, pdeg, hw⟩ hprev
  obtain ⟨-, -, hpert, hPg, -⟩ := hfh
  exact W.normal_row_fields K d pcoef pdeg hw v G H Pg κ
    (hN _ _ _ _ _ ((h.cell_conditions.layouts_valid K).layout_valid d.1.1 d.1.2) _ _ v G H g Pg hpert hPg _)
    (fun e hr hu => hprev ⟨d.1, e⟩ hr hu)

/-- The rows of the tree entry match the fields, `RowsMatchFieldsHolds`, given seven facts. They are
`KeyHeadMatch`, `KeyEvalTransfer`, `KeySplitAdditive`, `KeyFluxHolds` and `SideVelocityKeyMatch`
under `RowMatchHypotheses`, that every perturbation is a periodic field of second order, and
`NormalSegmentHolds`. The proof is `rowsMatchFieldsHolds_of_kinds` applied to the five theorems of
this file, one for each kind of row. -/
theorem rowsMatchFieldsHolds_of_parts
    (hS : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyHeadMatch D R T.keyLayout)
    (hX : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyEvalTransfer D T.keyLayout)
    (hA : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeySplitAdditive D T.keyLayout)
    (hF : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → KeyFluxHolds D)
    (hM : ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
      (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → SideVelocityKeyMatch D R T)
    (hP : ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
      IsPerturbation Γ P v G H g → IsPeriodicSecondOrder v G H)
    (hN : NormalSegmentHolds) : RowsMatchFieldsHolds :=
  rowsMatchFieldsHolds_of_kinds (keyRowsMatchHolds_of hS hX) (splitRowsMatchHolds_of hS hX hA hF)
    (fluxRowsMatchHolds_of hF hM) (derivedRowsMatchHolds_of hP) (normalRowsMatchHolds_of hN)

end Assembly

end CertCell

end Breakdown
