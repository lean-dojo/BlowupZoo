/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StAssembly
public import NavierStokes.Unforced.FracCell.FormNonneg
public import NavierStokes.Unforced.FracCell.QuadFormSplit
public import NavierStokes.Unforced.FracCell.AdmissibleLinear
public import NavierStokes.Unforced.FracCell.IntervalIdentity
public import NavierStokes.Unforced.FracCell.IntervalMinimal
public import NavierStokes.Unforced.FracCell.IntervalMonotone
public import NavierStokes.Unforced.FracCell.SpectralTail
public import NavierStokes.Unforced.FracCell.AxisClosed
public import NavierStokes.Unforced.FracCell.IntervalClosed
public import NavierStokes.Unforced.FracCell.SpectralBlocksMode
public import NavierStokes.Unforced.FracCell.BlockLocal
public import NavierStokes.Unforced.FracCell.CylIntegral
public import NavierStokes.Unforced.FracCell.FieldWitness
public import NavierStokes.Unforced.FracCell.OffAxisCore
public import NavierStokes.Unforced.FracCell.OnAxisCore
public import NavierStokes.Unforced.FracCell.RectOff
public import NavierStokes.Unforced.FracCell.RectAxis
public import NavierStokes.Unforced.FracCell.OffAxisCoreSlope
public import NavierStokes.Unforced.FracCell.AxisLiftSlope
public import NavierStokes.Unforced.FracCell.AxisLiftDeriv
public import NavierStokes.Unforced.FracCell.ShapeGrad

/-!
# Assembly: the quadratic form of a cell certificate is nonnegative, and the spectral bounds

## Motivation

A cell certificate has three clauses that the final chain derives from finite data: the
quadratic form is nonnegative (`form_nonneg`), and the smoothing form of a combination of rows
is bounded by spectral values of the blocks, which decay like `λ^(-1/2)` (`spectral_bound`,
`spectral_tail`). The proofs are spread over many modules, each with its hypotheses. This
module feeds them into each other. It serves the analogue with fractional dissipation, in the
step from a cell system to a cell certificate (question `unforced`).

## The idea

For the form: the quadratic form of an admissible field is at least the sum of the cell
parts, the exterior part and a global diagonal term; each cell part is at least the cell
matrix at the state of the field; the exterior part is nonnegative and the delay forms vanish
on states. So the quadratic form dominates the sum of the forms of the tree at the state of
the field. The admissible fields form a linear space, and the theorem on tree certificates
gives the nonnegativity of the quadratic form on it. For the spectral bounds: the statements
on the smoothed polynomial of an interval follow from one identity; the bound of a block
follows from core statements for blocks off the axis and on the axis; the bound of all blocks
follows from the bound of one block and the integral in cylinder coordinates; the tail bound
is separate.

## Main results

* **all** `Breakdown.CellCert.Assembly.formNonneg_of_tree`: for `1 < α < 5/4`, form data, a
  cell split `S` with `S.IsCellSplit c α`, a tree certificate `T` with `IsTreeCertificate T`
  whose cell forms are the cell matrices and the delay forms of `S` and whose global form is
  `S.globalMatrix c`: `0 ≤ c.quadForm α v G H κ Q` for every field of second order `(v, G, H)`,
  every `κ` and every gradient field `Q` of the class.
* **all** `Breakdown.CellCert.Spectral.spectral_of_blocks`: for `IsSpectralData c sd`: for
  every `λ > 0` and `x`, `smoothingForm λ (∑ x_b e_b) ≤ ∑ sd.blockSpectral β(b) λ · x_b²`,
  with `β(b)` the block of the row `e_b`; and for every row `a` and every `λ ≥ c.cutoff`,
  `sd.blockSpectral β(a) λ ≤ sd.tailFormula c.cutoff β(a) · λ^(-1/2)`.
* **general lemma** `Breakdown.CellCert.Spectral.intervalMinimal_holds`,
  `Breakdown.CellCert.Spectral.intervalMonotone_holds`,
  `Breakdown.CellCert.Spectral.intervalClosed_holds`: the propositions
  `IntervalMinimalStatement`, `IntervalMonotoneStatement` and `IntervalClosedStatement` on the
  smoothed polynomial of `[-1, 1]`.
* **all** `Breakdown.CellCert.Spectral.blockBound_of_cores`: `OffAxisCoreStatement` and
  `OnAxisCoreStatement` imply `BlockBoundStatement`.
* **all** `Breakdown.CellCert.Spectral.spectral_of_blocks_of_bound`,
  `Breakdown.CellCert.Spectral.spectral_of_blocks_of_cores`,
  `Breakdown.CellCert.Spectral.spectral_of_blocks_of_derivs`: the conclusion of
  `spectral_of_blocks` from `BlockBoundStatement`; from the two core statements; and from
  `ShapeSlopeStatement`, `ShapeDerivStatement` and `LiftDerivStatement`.

The module has no other declaration.

## Relations

The module imports the modules that prove the steps, among them
`NavierStokes.Unforced.FracCell.FormNonneg`, `NavierStokes.Unforced.FracCell.QuadFormSplit`,
`NavierStokes.Unforced.FracCell.SpectralBlocksMode`, `NavierStokes.Unforced.FracCell.BlockLocal`,
`NavierStokes.Unforced.FracCell.FieldWitness`, `NavierStokes.Unforced.FracCell.SpectralTail` and
the modules of the interval and of the axis. The theorem on tree certificates is
`Breakdown.CellCert.Finite.tree_final`. `NavierStokes.Unforced.FracCell.FinalChain` uses
`formNonneg_of_tree` and `spectral_of_blocks` in
`Breakdown.CellCert.FinalChain.isFracCell_of_layers`, for the three clauses of
`Breakdown.CellCert.IsFracCell` named above.

## What stays open

The two end theorems have no proposition named `...Statement` among their hypotheses. They
assume a cell split with its cell bounds, a tree certificate and spectral data; a cell system
supplies these, and this module does not prove that they exist.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace Assembly

open SteadyCert _root_.Breakdown.CellCert.Finite

theorem formNonneg_of_tree (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4) {k N : ℕ} (c : FracCellData k N)
    (hc : IsFormData α c) (S : CellSplit k N) (hS : S.IsCellSplit c α) (T : TreeCertificate S.slots k)
    (hT : IsTreeCertificate T)
    (hcells : ∃ e : T.Cell ≃ Fin S.cellCount ⊕ Fin S.delayCount,
      ∀ K, T.cellForm K = Sum.elim S.cellMatrix S.delayForm (e K))
    (hglobal : T.globalForm = S.globalMatrix c) :
    ∀ v G H, IsSecondOrderField c.order v G H → ∀ κ : Fin k → ℝ, ∀ Q, IsGradientField Q →
      IsClassField c.order Q → 0 ≤ c.quadForm α v G H κ Q :=
  formNonneg_of_tree_of quadFormSplit admissibleLinear α hα₁ hα₂ c hc S hS T hT hcells hglobal

end Assembly

namespace Spectral

open SteadyCert

theorem intervalMinimal_holds : IntervalMinimalStatement := intervalMinimal_of intervalIdentity

theorem intervalMonotone_holds : IntervalMonotoneStatement := intervalMonotone_of intervalIdentity intervalMinimal_holds

theorem intervalClosed_holds : IntervalClosedStatement := intervalClosed_of intervalIdentity intervalMinimal_holds

theorem blockBound_of_cores (hOff : OffAxisCoreStatement) (hOn : OnAxisCoreStatement) : BlockBoundStatement :=
  blockBound_of_field_cyl intervalIdentity intervalMinimal_holds intervalMonotone_holds intervalClosed_holds
    axisClosed_holds (fieldWitness_of_cores intervalClosed_holds hOff hOn) cylIntegral

theorem spectral_of_blocks_of_bound (hb : BlockBoundStatement) {k N : ℕ} (c : FracCellData k N) (sd : SpectralData)
    (h : IsSpectralData c sd) :
    (∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
      smoothingForm lam (fun y => ∑ b, x b • c.row b y) ≤ ∑ b, sd.blockSpectral (c.blockIndex b) lam * x b ^ 2) ∧
    ∀ a, ∀ lam : ℝ, c.cutoff ≤ lam →
      sd.blockSpectral (c.blockIndex a) lam ≤ sd.tailFormula c.cutoff (c.blockIndex a) * lam ^ (-(1 / 2 : ℝ)) :=
  ⟨hb c sd h, tail_holds c sd h⟩

theorem spectral_of_blocks_of_cores (hOff : OffAxisCoreStatement) (hOn : OnAxisCoreStatement) {k N : ℕ}
    (c : FracCellData k N) (sd : SpectralData) (h : IsSpectralData c sd) :
    (∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
      smoothingForm lam (fun y => ∑ b, x b • c.row b y) ≤ ∑ b, sd.blockSpectral (c.blockIndex b) lam * x b ^ 2) ∧
    ∀ a, ∀ lam : ℝ, c.cutoff ≤ lam →
      sd.blockSpectral (c.blockIndex a) lam ≤ sd.tailFormula c.cutoff (c.blockIndex a) * lam ^ (-(1 / 2 : ℝ)) :=
  spectral_of_blocks_of_bound (blockBound_of_cores hOff hOn) c sd h

theorem spectral_of_blocks_of_derivs (hL : ShapeSlopeStatement) (hD : ShapeDerivStatement) (hA : LiftDerivStatement)
    {k N : ℕ} (c : FracCellData k N) (sd : SpectralData) (h : IsSpectralData c sd) :
    (∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
      smoothingForm lam (fun y => ∑ b, x b • c.row b y) ≤ ∑ b, sd.blockSpectral (c.blockIndex b) lam * x b ^ 2) ∧
    ∀ a, ∀ lam : ℝ, c.cutoff ≤ lam →
      sd.blockSpectral (c.blockIndex a) lam ≤ sd.tailFormula c.cutoff (c.blockIndex a) * lam ^ (-(1 / 2 : ℝ)) :=
  spectral_of_blocks_of_cores (offAxisCore_of_parts rectOff_holds hL hD)
    (onAxisCore_of_rect rectAxis_holds (axisLift_of_parts liftSlope_holds hA)) c sd h

theorem spectral_of_blocks {k N : ℕ} (c : FracCellData k N) (sd : SpectralData) (h : IsSpectralData c sd) :
    (∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
      smoothingForm lam (fun y => ∑ b, x b • c.row b y) ≤ ∑ b, sd.blockSpectral (c.blockIndex b) lam * x b ^ 2) ∧
    ∀ a, ∀ lam : ℝ, c.cutoff ≤ lam →
      sd.blockSpectral (c.blockIndex a) lam ≤ sd.tailFormula c.cutoff (c.blockIndex a) * lam ^ (-(1 / 2 : ℝ)) :=
  spectral_of_blocks_of_derivs Breakdown.CellCert.Spectral.Internal.ShapeSlope.shapeSlope shapeDeriv_holds liftDeriv_holds c sd h

end Spectral

end CellCert

end Breakdown
