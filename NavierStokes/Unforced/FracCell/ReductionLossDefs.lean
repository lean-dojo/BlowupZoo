/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.ExteriorDefs
public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Definitions for the loss constants: potential bounds, cell sums and rows under rotation

## Motivation

The cell certificate of the fractional chain contains loss constants. They bound the errors
made when the profile is replaced by a centre field and the centre field by a model on the
cells. This module defines the propositions from which the library derives these bounds. It
serves the analogue with fractional dissipation, in the loss constants of the cell certificate
(question `unforced`). The module is also in the import closure of the cell layer of the
unforced equations.

## The idea

The main tool is a weighted inequality. If the Newtonian potential `∫ V(y)/(4π|x - y|) dy` of a
function `V ≥ 0` is at most `Λ` at every point `x` (`KernelBound V Λ`), then
`∫ V |v|² ≤ Λ ∫ |∇v|²` for every field `v` in `L⁶` with a square integrable weak gradient
(`KernelPotentialStatement`). The structure `IsCellSumData` is a finite description of a
function `V` from which such a potential bound can be computed. `V` is invariant under the
rotation by `2π/m` about the axis and under the reflection `z ↦ -z`. It vanishes outside
finitely many pieces, which are invariant under all rotations, and their mirror images; on each
piece it has a supremum and a mass. For each box of a cover of the quarter plane `ρ ≥ 0`,
`z ≥ 0`, a sum of terms, one for each piece and its mirror image, is at most a number
`boxBound`. A second group of definitions is about the rows of the certificate.
`IsRowTurnData` says that each row field is a single angular mode with a partner row, supported
in a rotation invariant cell. `RowModeGradientStatement` bounds the weighted pairings of a field
with the rows of high angular mode by the gradient of the field. `SupNormStatement` is a
pointwise bound of a field by the `L²` norms of its gradient and of its Laplacian.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions; five of them are
structures.

* **definition** `Breakdown.CellCert.Reduction.IsGradientPair`: `v` is measurable and in `L⁶`,
  `G` is measurable with `entrySq G` integrable, and `G` is the weak gradient of `v`.
* **definition** `Breakdown.CellCert.Reduction.KernelBound`: `V ≥ 0`, `V` is measurable, and for
  every `x` the function `y ↦ V(y)/(4π|x - y|)` is integrable with integral at most `Λ`.
* **definition** `Breakdown.CellCert.Reduction.KernelPotentialStatement`: `KernelBound V Λ` and
  `IsGradientPair v G` imply that `V |v|²` is integrable and `∫ V |v|² ≤ Λ ∫ entrySq G`.
* **definition** `Breakdown.CellCert.Reduction.turnBy`: the rotation of `ℝ³` by the angle `φ`
  about the axis.
* **definition** `Breakdown.CellCert.Reduction.IsCellSumData`: the 18 conditions on an order
  `m`, a function `V` and data `D : CellSumData` described above. `m` is even and at least `4`.
  The last condition is `Σ_b Σ_mirrored D.pairTerm m a b mirrored ≤ D.boxBound a` for every
  box `a`.
* **definition** `Breakdown.CellCert.Reduction.RowTurnData`,
  `Breakdown.CellCert.Reduction.IsRowTurnData`: for each row a partner row, a mode number `n`
  and a cell; the cells with their outer radii; a constant `rateRowConst`. The 18 conditions
  say, among other things: the row `a` at the rotated point is the rotation of
  `cos(nφ) row a + sin(nφ) row (partner a)`; the rows are orthonormal in `L²`; each row is
  supported in its cell; `rowWeight a · R² ≤ rateRowConst²` for the rows with `n ≠ 0`, `R` the
  outer radius of the cell.
* **definition** `Breakdown.CellCert.Reduction.RowModeGradientStatement`: for data with
  `IsRowTurnData` and every field `(v, G, H)` of second order,
  `Σ_a rowWeight a · max(|n_a| - 1, 0)² ⟨v, row a⟩² ≤ rateRowConst² ∫ entrySq G`.
* **definition** `Breakdown.CellCert.Reduction.SupNormStatement`: for every field `(v, G, H)` of
  second order, almost everywhere
  `|v(y)|² ≤ (1/(2π)) √(∫ entrySq G) √(∫ |secondTrace H|²)`.
* **definition** `Breakdown.CellCert.Reduction.CentreKernelSplit`,
  `Breakdown.CellCert.Reduction.IsCentreKernelSplit`: numbers `supBound p` and
  `kernelBound ≥ 0` such that, for `p` in the box, `|W_p - W_c| ≤ supBound p` at every point and
  `KernelBound |∇W_p - ∇W_c|² kernelBound²`.
* **general lemma** `Breakdown.CellCert.Reduction.norm_turn`, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

Uses `Breakdown.CellCert.Reduction.CellSumData` with its terms `pairTerm` and `kernelShell` of
`NavierStokes.Unforced.FracCell.StatementDefs`, and `Breakdown.SteadyCert.IsSecondOrderField`.
Seventeen modules import it, among them `NavierStokes.Unforced.FracCell.CellSystemDefs`,
`NavierStokes.Unforced.FracCell.GivenModelDefs`,
`NavierStokes.Unforced.FracCell.ReductionAdjointDefs` and the modules that prove the loss
clauses. The three statements are proved in
`NavierStokes.Unforced.FracCell.ReductionLossKernelPotential`,
`NavierStokes.Unforced.FracCell.ReductionLossRowModeGradient` and
`NavierStokes.Unforced.FracCell.ReductionLossSupNorm`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest only states
definitions and propositions. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

def IsGradientPair (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) : Prop :=
  AEStronglyMeasurable v volume ∧ MemLp v 6 volume ∧ AEStronglyMeasurable G volume ∧
    Integrable (fun y => entrySq (G y)) ∧ IsWeakGradientOf v G

def KernelBound (V : Space → ℝ) (Λ : ℝ) : Prop :=
  (∀ y, 0 ≤ V y) ∧ Measurable V ∧
    ∀ x, Integrable (fun y => V y / (4 * Real.pi * ‖x - y‖)) ∧ (∫ y, V y / (4 * Real.pi * ‖x - y‖)) ≤ Λ

def KernelPotentialStatement : Prop :=
  ∀ (V : Space → ℝ) (Λ : ℝ), KernelBound V Λ → ∀ v G, IsGradientPair v G →
    Integrable (fun y => V y * ‖v y‖ ^ 2) ∧ (∫ y, V y * ‖v y‖ ^ 2) ≤ Λ * ∫ y, entrySq (G y)

def turnBy (φ : ℝ) (y : Space) : Space :=
  EuclideanSpace.single 0 (Real.cos φ * y 0 - Real.sin φ * y 1) +
    EuclideanSpace.single 1 (Real.sin φ * y 0 + Real.cos φ * y 1) + EuclideanSpace.single 2 (y 2)

structure IsCellSumData (m : ℕ) (V : Space → ℝ) (D : CellSumData) : Prop where
  order_even : Even m ∧ 4 ≤ m
  measurable : Measurable V
  nonneg : ∀ y, 0 ≤ V y
  turn_invariant : ∀ y, V (turnBy (2 * Real.pi / m) y) = V y
  mirror_even : ∀ y, V (mirror y) = V y
  piece_box : ∀ b, 0 ≤ D.pieceRhoLo b ∧ (∀ h, D.pieceRhoHi b = some h → D.pieceRhoLo b ≤ h) ∧ 0 ≤ D.pieceZLo b ∧
    (∀ h, D.pieceZHi b = some h → D.pieceZLo b ≤ h)
  piece_solid : ∀ b, ∀ y ∈ D.pieceSolid b, D.pieceRhoLo b ≤ horizontalNorm y ∧
    (∀ h, D.pieceRhoHi b = some h → horizontalNorm y ≤ h) ∧ D.pieceZLo b ≤ y 2 ∧ (∀ h, D.pieceZHi b = some h → y 2 ≤ h)
  solid_measurable : ∀ b, MeasurableSet (D.pieceSolid b)
  solid_turn : ∀ b (φ : ℝ) y, y ∈ D.pieceSolid b ↔ turnBy φ y ∈ D.pieceSolid b
  sup_le : ∀ b, ∀ᵐ y ∂volume, y ∈ D.pieceSolid b → V y ≤ D.pieceSup b
  sup_nonneg : ∀ b, 0 ≤ D.pieceSup b
  mass_integrable : ∀ b, MeasureTheory.IntegrableOn V (D.pieceSolid b)
  mass_le : ∀ b, (∫ y in D.pieceSolid b, V y) ≤ D.pieceMass b
  support : ∀ y, V y ≠ 0 → ∃ b, y ∈ D.pieceSolid b ∨ mirror y ∈ D.pieceSolid b
  box_cover : ∀ ρ z : ℝ, 0 ≤ ρ → 0 ≤ z → ∃ a, D.boxRhoLo a ≤ ρ ∧ (∀ h, D.boxRhoHi a = some h → ρ ≤ h) ∧
    D.boxZLo a ≤ z ∧ (∀ h, D.boxZHi a = some h → z ≤ h)
  box_lower : ∀ a, 0 ≤ D.boxRhoLo a ∧ 0 ≤ D.boxZLo a
  near_valid : ∀ a b mirrored, D.rule a b mirrored = 2 →
    0 < D.sectorLength a b mirrored ∧ 0 < D.sectorConst m a b ∧ (D.pieceRhoHi b).isSome ∧ (D.pieceZHi b).isSome
  box_sum : ∀ a, (∑ b, ∑ mirrored : Bool, D.pairTerm m a b mirrored) ≤ D.boxBound a

structure RowTurnData (N : ℕ) where
  partner : Fin N → Fin N
  modeNum : Fin N → ℤ
  cellOf : Fin N → ℕ
  cellSet : ℕ → Set Space
  outerRadius : ℕ → ℝ
  rateRowConst : ℝ

structure IsRowTurnData {k N : ℕ} (c : FracCellData k N) (T : RowTurnData N) : Prop where
  order_ge : 2 ≤ c.order
  row_mode : ∀ a (φ : ℝ) y, horizontalNorm y ≠ 0 → c.row a (turnBy φ y) =
    turnBy φ (Real.cos ((T.modeNum a : ℝ) * φ) • c.row a y + Real.sin ((T.modeNum a : ℝ) * φ) • c.row (T.partner a) y)
  partner_invol : ∀ a, T.partner (T.partner a) = a
  partner_mode : ∀ a, T.modeNum (T.partner a) = -T.modeNum a
  partner_cell : ∀ a, T.cellOf (T.partner a) = T.cellOf a
  partner_weight : ∀ a, c.rowWeight (T.partner a) = c.rowWeight a
  mode_large : ∀ a, T.modeNum a ≠ 0 → (c.order : ℝ) ≤ |(T.modeNum a : ℝ)|
  mode_multiple : ∀ a, (c.order : ℤ) ∣ T.modeNum a
  cell_measurable : ∀ i, MeasurableSet (T.cellSet i)
  cell_bounded : ∀ i, Bornology.IsBounded (T.cellSet i)
  cell_turn : ∀ i (φ : ℝ) y, y ∈ T.cellSet i ↔ turnBy φ y ∈ T.cellSet i
  cell_disjoint : ∀ i j, i ≠ j → volume (T.cellSet i ∩ T.cellSet j) = 0
  row_support : ∀ a, ∀ᵐ y ∂volume, c.row a y ≠ 0 → y ∈ T.cellSet (T.cellOf a)
  cell_radius : ∀ i, ∀ y ∈ T.cellSet i, horizontalNorm y ≤ T.outerRadius i
  row_orthonormal : ∀ a b, l2Pair (c.row a) (c.row b) = if a = b then 1 else 0
  row_memLp : ∀ a, MemLp (c.row a) 2 volume
  weight_nonneg : ∀ a, 0 ≤ c.rowWeight a
  const_ge : 0 ≤ T.rateRowConst ∧ ∀ a, T.modeNum a ≠ 0 → c.rowWeight a * T.outerRadius (T.cellOf a) ^ 2 ≤ T.rateRowConst ^ 2

def RowModeGradientStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (T : RowTurnData N), IsRowTurnData c T →
    ∀ v G H, IsSecondOrderField c.order v G H →
      (∑ a, c.rowWeight a * ((|(T.modeNum a : ℝ)| - 1) ⊔ 0) ^ 2 * l2Pair v (c.row a) ^ 2)
        ≤ T.rateRowConst ^ 2 * ∫ y, entrySq (G y)

def SupNormStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsSecondOrderField m v G H →
      ∀ᵐ y ∂volume, ‖v y‖ ^ 2 ≤ (1 / (2 * Real.pi)) * Real.sqrt (∫ z, entrySq (G z)) *
        Real.sqrt (∫ z, ‖secondTrace (H z)‖ ^ 2)

structure CentreKernelSplit (k : ℕ) where
  supBound : (Fin k → ℝ) → ℝ
  kernelBound : ℝ

structure IsCentreKernelSplit {k N : ℕ} (c : FracCellData k N) (S : CentreKernelSplit k) : Prop where
  sup_le : ∀ p ∈ box c.radius, ∀ y, ‖c.profile p y - c.centre y‖ ≤ S.supBound p
  kernel : ∀ p ∈ box c.radius,
    KernelBound (fun y => ‖c.gradProfile p y - c.centreGrad y‖ ^ 2) (S.kernelBound ^ 2)
  bound_nonneg : 0 ≤ S.kernelBound

end Reduction

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.Reduction

open MeasureTheory in
/-- The rotation `turnBy φ` about the third axis preserves the norm: `‖turnBy φ y‖ = ‖y‖` for
every real `φ` and every `y` in `ℝ³`. By `Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1`. -/
theorem norm_turn (φ : ℝ) (y : Space) : ‖turnBy φ y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp [turnBy]
  have := Real.sin_sq_add_cos_sq φ
  nlinarith [this]

end Breakdown.CellCert.Reduction
