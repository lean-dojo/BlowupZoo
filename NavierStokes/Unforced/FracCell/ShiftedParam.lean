/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCoordsProof
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula

/-!
# The data of a cell layout shifted by a pressure gauge still satisfy the parametrization

## Motivation

In the cell calculus an admissible field is replaced, on one cell, by finitely many numbers:
coefficients of low parts and moments on the sides and at the corners of the rectangle. These
data satisfy linear relations, and a parametrization solves the relations for some of the
data. The pressure is fixed only up to a gauge, and the cell matrices are evaluated at data
shifted by a gauge term. Do the shifted data still satisfy the parametrization? This module
proves that they do. It serves the analogue with fractional dissipation, in the bound of one
cell (question `unforced`).

## The idea

The map `P.param` keeps the free data and recomputes the solved data from the relations; it is
additive. The shifted data are `trueData x + pressureShift g x`. The pressure shift is not
zero only at the pressure moments on the sides, for the mode zero. No relation involves a
pressure moment: every row of the relation matrix vanishes at these data. So the pressure
shift lies in the kernel of the relations, and `P.param` fixes every vector of the kernel
(`ParamRecoverStatement`). With `P.param (trueData x) = trueData x` (`TrueParamStatement`) and
additivity, `P.param` fixes the shifted data.

## Main results

* **all** `Breakdown.CellCert.CellFormula.shiftedParam_of_recover`: `TrueParamStatement` and
  `ParamRecoverStatement` imply `ShiftedParamStatement`: for every cell layout `L` of a cell,
  every parametrization `P` with `IsCellParam L P sel`, every gauge shift `g` and every
  admissible field `x`, `P.param (L.shiftedData g x) = L.shiftedData g x`.
* **definition** `Breakdown.CellCert.CellFormula.ShiftedParamInternal.presPt`: the datum of a
  pressure moment on a side.
* **general lemma** `Breakdown.CellCert.CellFormula.ShiftedParamInternal.relationRow_presPt`: every
  relation row of a layout vanishes at a pressure datum.
* **general lemma**
  `Breakdown.CellCert.CellFormula.ShiftedParamInternal.relationRow_mul_pressureShift`:
  `∑ L.relationRow ρ d · L.pressureShift g x d = 0`, the sum over the data `d`, for every relation
  `ρ`.

The module has 7 further lemmas (the elementary rows of a layout vanish at a pressure datum)
and 1 private lemma.

## Relations

`Breakdown.CellCert.CellFormula.TrueParamStatement` and
`Breakdown.CellCert.CellFormula.ShiftedParamStatement` are defined in
`NavierStokes.Unforced.FracCell.FormulaDataDefs`,
`Breakdown.CellCert.CellFormula.ParamRecoverStatement` in
`NavierStokes.Unforced.FracCell.ParamDefs`, the layout and its relation rows in
`NavierStokes.Unforced.FracCell.StatementDefs`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` applies the theorem with
`Breakdown.CellCert.CellFormula.paramRecover`.

The module uses the shared lemma `Breakdown.CellCert.CellFormula.param_add` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`.

## What stays open

The two statements are hypotheses here. `TrueParamStatement` rests on the relations of the
true data, which other modules prove; this module is algebra on the layout.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

namespace ShiftedParamInternal

variable {D : Type} [Fintype D] [DecidableEq D]

variable (L : CellLayout)

def presPt (i : L.modes × Fin L.presCount × Fin L.degSide) : L.Datum :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))

theorem unitAt_presPt (d : L.Datum) (i) (h : presPt L i ≠ d) : L.unitAt d (presPt L i) = 0 := by
  simp [CellLayout.unitAt, h]

theorem velocityAt_presPt (n a j l i) : L.velocityAt n a j l (presPt L i) = 0 := by
  unfold CellLayout.velocityAt
  split_ifs
  · exact unitAt_presPt L _ i (by simp [presPt, CellDatum.lowVelocity])
  · rfl

theorem strainAt_presPt (n a b j l i) : L.strainAt n a b j l (presPt L i) = 0 := by
  unfold CellLayout.strainAt
  split_ifs
  · exact unitAt_presPt L _ i (by simp [presPt, CellDatum.lowStrain])
  · rfl

theorem extraAt_presPt (n e a d i) : L.extraAt n e a d (presPt L i) = 0 := by
  unfold CellLayout.extraAt
  split_ifs
  · exact unitAt_presPt L _ i (by simp [presPt, CellDatum.extraVelocity])
  · rfl

theorem streamAt_presPt (c i) : L.streamAt c (presPt L i) = 0 := by
  cases c with
  | none => rfl
  | some c => exact unitAt_presPt L _ i (by simp [presPt, CellDatum.cornerStream])

theorem sideVelocity_presPt (n s a d i) : L.unitAt (CellDatum.sideVelocity n s a d) (presPt L i) = 0 :=
  unitAt_presPt L _ i (by simp [presPt, CellDatum.sideVelocity])

theorem turnRow_presPt (n a j l i) : L.turnRow n a j l (presPt L i) = 0 := by
  unfold CellLayout.turnRow
  split_ifs <;> simp [velocityAt_presPt]

theorem relationRow_presPt (ρ : L.RelIndex) (i) : L.relationRow ρ (presPt L i) = 0 := by
  rcases ρ with ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ
  · simp only [CellLayout.relationRow, Sum.elim_inl]
    split_ifs <;> simp [Finset.sum_apply, velocityAt_presPt, strainAt_presPt]
  · simp only [CellLayout.relationRow, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp [Finset.sum_apply, velocityAt_presPt, strainAt_presPt]
  · simp [CellLayout.relationRow, Finset.sum_apply, turnRow_presPt, strainAt_presPt]
  · simp [CellLayout.relationRow, Finset.sum_apply, strainAt_presPt]
  · simp only [CellLayout.relationRow, Sum.elim_inl, Sum.elim_inr]
    rcases L.zeroMode with _ | n0
    · rfl
    · exact strainAt_presPt L _ _ _ _ _ i
  · simp only [CellLayout.relationRow, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp [Finset.sum_apply, velocityAt_presPt, strainAt_presPt, extraAt_presPt]
  · simp [CellLayout.relationRow, Finset.sum_apply, velocityAt_presPt, strainAt_presPt, extraAt_presPt]
  · simp only [CellLayout.relationRow, Sum.elim_inl, Sum.elim_inr]
    rcases L.zeroMode with _ | n0
    · rfl
    · dsimp only
      split_ifs <;> simp [Finset.sum_apply, strainAt_presPt, extraAt_presPt]
  · simp only [CellLayout.relationRow, Sum.elim_inl, Sum.elim_inr]
    rcases L.zeroMode with _ | n0
    · rfl
    · dsimp only
      by_cases hr : (L.segment ρ).radial <;>
        simp [hr, streamAt_presPt, sideVelocity_presPt]
  · simp only [CellLayout.relationRow, Sum.elim_inr]
    split_ifs <;> simp [Finset.sum_apply, extraAt_presPt, sideVelocity_presPt]

theorem relationRow_mul_pressureShift {k : ℕ} (g : GaugeShift k) (x : FieldTuple k) (ρ : L.RelIndex) :
    ∑ d, L.relationRow ρ d * L.pressureShift g x d = 0 := by
  refine Finset.sum_eq_zero fun d _ => ?_
  rcases d with d | d | d | d | d | d | d | d
  · simp [CellLayout.pressureShift]
  · simp [CellLayout.pressureShift]
  · simp [CellLayout.pressureShift]
  · simp [CellLayout.pressureShift]
  · have := relationRow_presPt L ρ d
    simp only [presPt] at this
    simp [this]
  · simp [CellLayout.pressureShift]
  · simp [CellLayout.pressureShift]
  · simp [CellLayout.pressureShift]

end ShiftedParamInternal

open ShiftedParamInternal in
theorem shiftedParam_of_recover (h1 : TrueParamStatement) (h2 : ParamRecoverStatement) : ShiftedParamStatement := by
  intro k N c K S B L hL P sel hP g x hx
  have hsplit : L.shiftedData g x = L.trueData x + L.pressureShift g x := rfl
  have hrel : P.relation *ᵥ L.pressureShift g x = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hP.rows i, Pi.zero_apply]
    exact relationRow_mul_pressureShift L g x (sel i)
  rw [hsplit, param_add, h1 c K S B L hL P sel hP x hx, h2 P hP.param _ hrel]

end Breakdown.CellCert.CellFormula
