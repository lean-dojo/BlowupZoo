/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.FiniteDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Admissible tuples, the split of the quadratic form into cells, and the form data

## Motivation

The central clause of a fractional cell certificate says that a quadratic form is nonnegative
on every perturbation (`form_nonneg` of `IsFracCell`). The proof splits the form into one part
for each cell of a mesh and one part for the exterior, and bounds each cell part from below by
a finite quadratic form in moments of the perturbation. This module holds the definitions of
that split. It serves the analogue with fractional dissipation, and the cell layer of the
unforced chain uses the same definitions (question `unforced`).

## The idea

A tuple `x = (v, G, H, κ, Q)` is admissible if `(v, G, H)` is a field of second order of the
symmetry class of the data and `Q` is a gradient field of that class. The density
`localDensity` is the sum of the integrands of the form `formOf` of the certificate, without
the coercive term `coercivity · weightedEnergy`. A cell split `S` (`CellSplit`) has finitely
many cells, a map `moment` from tuples to finitely many real slots, and one real matrix for
each cell. The state of a tuple `x` and of pin multipliers `ζ` is the vector
`(moment x + freeMap ζ, ζ)`. The part of a cell is the integral of the density over the cell,
plus the weighted squares of the rows that live in the cell, plus pin terms. `IsCellSplit`
collects what the assembly needs. The cells are measurable, overlap in null sets and cover the
cell region. Each row vanishes outside its cell. The moment map is linear on admissible tuples
and has one slot for each multiplier `κ_i`. The value of the matrix of a cell on the state is
at most the part of the cell. The exterior part is nonnegative. The delay forms vanish on
states.

## Main results

The module has definitions only.

* **definition** `Breakdown.CellCert.Assembly.IsAdmissible`: `IsAdmissible c x` says that the
  first three components of `x` form a field of second order of class `c.order`, and that the
  last component is a gradient field and a class field of order `c.order`.
* **definition** `Breakdown.CellCert.Assembly.CellSplit.localDensity`: the density at a point,
  `(innerWeight - coercivity) |H|² + (splitVisc - innerWeight) |∇ curl|²`
  `+ (1 - 3/(4α) - curlWeight) |curl G|² + (curlWeight - coercivity · weight) |G|²`
  `+ jForm(modelStrain, modelCurlGrad, G, v) + ∑_i κ_i ⟨G, modelActuatorGrad_i⟩`.
* **definition** `Breakdown.CellCert.Assembly.CellSplit.stateOf`: the state
  `(moment x + freeMap ζ, ζ)` of a tuple `x` and of `ζ`.
* **definition** `Breakdown.CellCert.Assembly.CellSplit.cellPart`: the part of the cell `K`,
  `∫_K localDensity + ∑_{a in K} rowWeight_a ⟨modelFieldOf + Q, row_a⟩²`
  `+ ∑_i 2 ζ_i ∫_K ⟨G, modelPinField_i⟩`.
* **definition** `Breakdown.CellCert.Assembly.CellSplit.exteriorPart`: the integral of the
  density over the complement of the union of the cells.
* **definition** `Breakdown.CellCert.Assembly.CellSplit.IsCellSplit`: the thirteen conditions
  on a cell split described above. The two bounds are `cell_bound`
  (`quadValue (cellMatrix K) (stateOf x ζ) ≤ cellPart c α K x ζ` for admissible `x` and all
  `ζ`) and `exterior_bound` (`0 ≤ exteriorPart c α x` for admissible `x`).
* **definition** `Breakdown.CellCert.Assembly.IsFormData`: eight of the clauses of
  `IsFracCell`: the base clauses, a bounded cell region, the decay of the centre field, the
  measurability and boundedness of the model fields, their values outside the cell region, and
  the data of the model actuator gradients and of the model pin fields.

## Relations

The module builds on `NavierStokes.Unforced.FracCell.Defs` (`Breakdown.CellCert.IsFracCell`,
`Breakdown.CellCert.FracCellData.formOf`), `NavierStokes.Unforced.FracCell.FiniteDefs` and
`NavierStokes.Unforced.FracCell.StatementDefs` (`Breakdown.CellCert.Assembly.CellSplit`,
`Breakdown.CellCert.Finite.quadValue`). It is imported by
`NavierStokes.Unforced.FracCell.CellDataDefs`, `NavierStokes.Unforced.FracCell.CellSystemDefs`,
`NavierStokes.Unforced.FracCell.ExteriorDefs` and `NavierStokes.Unforced.FracCell.StAssembly`.
`IsAdmissible` is used in 150 other modules, of `FracCell` and of `CertCell`, and `IsFormData`
in 115.

## What stays open

Nothing is proved here. `IsCellSplit` contains the two bounds `cell_bound` and
`exterior_bound`; other modules of the folder prove them from the conditions of a fractional
cell system.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace Assembly

open SteadyCert _root_.Breakdown.CellCert.Finite

def IsAdmissible {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) : Prop :=
  IsSecondOrderField c.order x.1 x.2.1 x.2.2.1 ∧ IsGradientField x.2.2.2.2 ∧ IsClassField c.order x.2.2.2.2

namespace CellSplit

variable {k N : ℕ} (c : FracCellData k N) (S : CellSplit k N)

def localDensity (α : ℝ) (x : FieldTuple k) (y : Space) : ℝ :=
  (c.innerWeight - c.coercivity) * fullSecondSq (x.2.2.1 y)
    + (c.splitVisc - c.innerWeight) * curlGradSq (x.2.2.1 y)
    + ((1 - 3 / (4 * α) - c.curlWeight) * ‖curlOf (x.2.1 y)‖ ^ 2
      + (c.curlWeight - c.coercivity * c.weight y) * entrySq (x.2.1 y))
    + jForm (c.modelStrain y) (c.modelCurlGrad y) (x.2.1 y) (x.1 y)
    + ∑ i, x.2.2.2.1 i * entryInner (x.2.1 y) (c.modelActuatorGrad i y)

def stateOf (x : FieldTuple k) (ζ : Fin k → ℝ) : Fin S.slots ⊕ Fin k → ℝ :=
  Sum.elim (S.moment x + S.freeMap *ᵥ ζ) ζ

def cellPart (α : ℝ) (K : Fin S.cellCount) (x : FieldTuple k) (ζ : Fin k → ℝ) : ℝ :=
  (∫ y in S.cell K, localDensity c α x y)
    + ∑ a ∈ Finset.univ.filter (fun a => S.rowCell a = K),
        c.rowWeight a * l2Pair (fun y => c.modelFieldOf α x.1 x.2.1 x.2.2.1 x.2.2.2.1 y + x.2.2.2.2 y) (c.row a) ^ 2
    + ∑ i, 2 * ζ i * ∫ y in S.cell K, entryInner (x.2.1 y) (c.modelPinField i y)

def exteriorPart (α : ℝ) (x : FieldTuple k) : ℝ :=
  ∫ y in (⋃ K, S.cell K)ᶜ, localDensity c α x y

structure IsCellSplit (α : ℝ) : Prop where
  cell_measurable : ∀ K, MeasurableSet (S.cell K)
  cells_apart : ∀ K L, K ≠ L → volume (S.cell K ∩ S.cell L) = 0
  cells_cover : (⋃ K, S.cell K) = c.cellRegion
  row_support : ∀ a, ∀ y ∉ S.cell (S.rowCell a), c.row a y = 0
  moment_zero : S.moment 0 = 0
  moment_additive : ∀ x x', IsAdmissible c x → IsAdmissible c x' → S.moment (x + x') = S.moment x + S.moment x'
  moment_homogeneous : ∀ (r : ℝ) x, IsAdmissible c x → S.moment (r • x) = r • S.moment x
  kappa_slot_injective : Function.Injective S.kappaSlot
  kappa_slot_value : ∀ x, IsAdmissible c x → ∀ i, S.moment x (S.kappaSlot i) = x.2.2.2.1 i
  kappa_slot_free : ∀ i j, S.freeMap (S.kappaSlot i) j = 0
  cell_bound : ∀ K, ∀ x, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
    quadValue (S.cellMatrix K) (S.stateOf x ζ) ≤ S.cellPart c α K x ζ
  exterior_bound : ∀ x, IsAdmissible c x → 0 ≤ S.exteriorPart c α x
  delay_vanish : ∀ j, ∀ x, IsAdmissible c x → ∀ ζ : Fin k → ℝ, quadValue (S.delayForm j) (S.stateOf x ζ) = 0

end CellSplit

structure IsFormData (α : ℝ) {k N : ℕ} (c : FracCellData k N) : Prop where
  base : IsFracCertBase α c.toFracCertData
  cellRegion_bounded : Bornology.IsBounded c.cellRegion
  centre_bounds : ∃ C : ℝ, ∀ y, ‖c.centre y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧
    ‖c.centreGrad y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) ∧ ‖c.centreSecond y‖ ≤ C * (1 + ‖y‖) ^ (-(3 : ℝ))
  model_measurable : AEStronglyMeasurable c.modelVelocity volume ∧ AEStronglyMeasurable c.modelCurl volume ∧
    AEStronglyMeasurable c.modelStrain volume ∧ AEStronglyMeasurable c.modelCurlGrad volume
  model_bounded : ∃ C : ℝ, ∀ y ∈ c.cellRegion, ‖c.modelVelocity y‖ ≤ C ∧ ‖c.modelCurl y‖ ≤ C ∧
    ‖c.modelStrain y‖ ≤ C ∧ ‖c.modelCurlGrad y‖ ≤ C
  model_outside : ∀ y ∉ c.cellRegion, c.modelStrain y = c.centreStrain y ∧ c.modelCurlGrad y = c.centreCurlGrad y
  modelActuatorGrad_data : ∀ i, AEStronglyMeasurable (c.modelActuatorGrad i) volume ∧
    Integrable (fun y => entrySq (c.modelActuatorGrad i y)) ∧ ∀ y ∉ c.cellRegion, c.modelActuatorGrad i y = 0
  modelPin_data : ∀ i, AEStronglyMeasurable (c.modelPinField i) volume ∧
    Integrable (fun y => entrySq (c.modelPinField i y)) ∧ ∀ y ∉ c.cellRegion, c.modelPinField i y = 0

end Assembly

end CellCert

end Breakdown
