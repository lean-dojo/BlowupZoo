/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolvePrograms
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolveTables
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactRows
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rows of the adjoint residual, the Stokes residual and the Laplacian at the exact leaves

## Motivation

The row program of `SolvePrograms.lean` evaluates three families of three row expressions at 32
leaves of a stored odd field of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43)
and nine scalars of a node. Its integers approximate the entries of the expressions at exact
leaves. Which real rows are the five new leaves, and are the entries of the expressions at the
exact leaves the Laurent rows of the tables of the adjoint residual `L_Ū^* v - λ v`, of the
Stokes residual `Δv - ∇q - λ v` and of the Laplacian `Δv`, slot by slot?

## The idea

The 27 leaves of the residual program are kept (`residualLeaves`). The leaf `27 + c` is the
row of the derivative in `β` of the velocity table of the source `c` (`fieldDerivRow`), and
the leaves `30, 31` are `B.scale ^ 2 λ` times the rows of the weighted velocity of the radial
and of the polar source (`massRow`), the eigenvalue term without the pressure gradient.

Each expression is derived by the rules of `RowExpr.IsSeries`: a cosine series for the radial
component and a sine series for the other two, on the window `2L + 2K + 1`. So the series of
its entries is the expression evaluated at the values `u i` of the series of the leaves, with
the sign `-1` at every product of two sine series: the polynomials `adjointValue`,
`stokesValue`, `laplaceValue`.

The values of the leaves are values of tables: the leaves `3` to `12` and `27, 28, 29` those
of `B.velocityTrig`, its derivatives and its swirl quotient, the leaves `13` to `22` those of
the profile (`LeafTableValues`). With them the products of the polynomials are `B.scale ^ 2`
times the tables of the transport and of the transposed term, for all tables
(`LeafTableValues.exprValue_eq_transport`, `adjointValue_eq_transport`); a factor `1 / s` of a
table against `s²` of the leaves is `s`, for every `s`. The three tables are the residual table
plus tables of first order, and the residual table is the value of the velocity expressions
(`exprValue_residualLeaves`). What remains is linear: the eigenvalue term and the pressure
gradient in the leaves `24, 25, 26`, `30, 31`.

A row with the shape of a component whose series is a multiple of a table with the parity of
a velocity is that multiple of the Laurent row of the table
(`eq_mul_velocityLaurentRow_of_laurentEval`), for any derived expression.

The next layers use three facts about a family of three expressions and its three tables: the
expressions are derived series, the tables have the parities of a velocity, and the series of
the entries at the exact leaves has `B.scale ^ 2` times the values of the tables. They are the
record `SolveRowTables`. The adjoint residual at `λ + 1/2`, the Stokes residual and the
Laplacian are three families with this record.

## Main results

General (scope: all leaves, all scalars, all tables).

* `isSeries_widenE_of_shape`, `isSeries_prodE_of_shape`, `isSeries_prodCosE_of_shape`: the
  three building blocks as derived series, for any lengths, windows and kinds of the leaves.
* `solveLeafValue`, `SolveLeafShapes`, `SolveLeafShapes.isSeries_adjointExprOf`,
  `isSeries_fieldTerms`, `isSeries_stokesExprOf`, `isSeries_laplaceExprOf`: the expressions of
  the three families are derived series on the window `2L + 2K + 1`, at 32 leaves with the
  shapes of their kinds; the Stokes and the Laplacian expressions are sums of the same terms.
* `adjointValue`, `stokesValue`, `laplaceValue`, `laurentEval_coeff_adjointExprOf`,
  `laurentEval_coeff_stokesExprOf`, `laurentEval_coeff_laplaceExprOf`: the values of the series
  of the entries.
* `LeafTableValues`, `LeafTableValues.exprValue_eq_transport`,
  `LeafTableValues.adjointValue_eq_transport`, `LeafTableValues.drift_eq` (all tables of a
  field and of a profile, all `s`): the polynomials as tables.
* `coeff_eq_mul_velocityLaurentRow_of_isSeries`: the entries of a derived expression are the
  Laurent row of a table with their values.

For every stored odd field `B`, every profile `A`, every `λ`, `β`, `θ` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1` (scope: all; no condition on the scale).

* `fieldDerivRow`, `solveLeaves`, `solveScalars`: the exact leaves and scalars.
* `laurentEval_fieldValueRow`, `laurentEval_fieldDerivRow`, `laurentEval_fieldWeightedRow`,
  `laurentEval_fieldDθRow`, `laurentCos_fieldQuotRow_eq_eval`, `leafTableValues_solveLeaves`:
  the series of the leaves of the field are the tables `B.velocityTrig`.
* `adjointValue_solveLeaves`, `stokesValue_solveLeaves`, `laplaceValue_solveLeaves`: the
  polynomials at the values of the series of the exact leaves are `B.scale ^ 2` times the
  values of `B.adjointResidualTrig A (lam + 1 / 2) k`, `B.stokesResidualTrig A lam k`,
  `B.laplacianTrig A k`.
* `SolveRowTables`, `solveRowTables_adjointExprOf`, `solveRowTables_stokesExprOf`,
  `solveRowTables_laplaceExprOf`: the record of a family of three expressions that computes
  `B.scale ^ 2` times three tables (derived series, tables with the parities of a velocity,
  the series of the entries at the exact leaves is `B.scale ^ 2` times the table), and the
  three families with it, at the tables `B.adjointResidualTrig A (lam + 1 / 2)`,
  `B.stokesResidualTrig A lam` and `B.laplacianTrig A`.
* `SolveRowTables.coeff_eq` (every family with the record): the entries are `B.scale ^ 2`
  times the Laurent rows of the tables, at every slot below `2 (2L + 2K + 1) + 1`.

## Relations

`RowExpr.IsSeries`, `RowExpr.seriesValue` (`Exact/OddPrograms/RowExprSeries.lean`);
`LeafShapes`, `leafIsCos`, `leafWindow`, `exprValue`, `opLeafLen_eq_leafWindow`
(`ExprValues.lean`), whose three building blocks are cases of the general ones here (three
`example`s); `residualLeaves`, `stageValue`, `massRow` (`ExactLeaves.lean`); the series of the
leaves `laurentCos_fieldValueRow_zero` and its companions, `sum_stageValue_zero_deriv`,
`_one_deriv`, `_two_deriv` (`LeafValues.lean`, `FieldOnlyValues.lean`);
`exprValue_residualLeaves`, `leafShapes_residualLeaves` (`ExactValues.lean`);
`eq_mul_velocityLaurentRow_of_laurentEval` (`ExactRows.lean`), of which
`coeff_velExprOf_eq_mul_velocityLaurentRow` and the general statement here are cases; the
tables `velocityTrig`, `adjointResidualTrig`, `stokesResidualTrig`, `laplacianTrig` with their
parities in `θ` (`Exact/AuxSolve/SolveTables.lean`) and `transposedConvection` with
`eval_transposedConvection_zero`, `_one`, `_two` (`Exact/AuxSolve/TransposedConvection.lean`);
`drift`, `convection`, `eval_drift`, `eval_convection_zero`, `_one`, `_two`,
`eval_pressureGradient_zero`, `_one`, `_two` (`Profile/CompactifiedTrig.lean`); the tables of
column `0`, `EigenResidual.eval_firstVelocityTrig_zero` and its companions
(`ExactCert/EigenResidual/ExactVars.lean`); `dβ_add`, `dθ_add`, `divSinθ_add` (PDEAtlas,
`TrigPoly2Separable.lean`). The expressions and the tables of kinds are in
`SolvePrograms.lean`. The record `SolveRowTables` is a hypothesis of
`RowKernel.solveRowsNear` (`SolveRowsSound.lean`), the distance of the rows of the program,
and of `SolveRowTables.hasFrequencyBudget_eval` (`SolveBudgets.lean`), the budgets of the
tables.

## What stays open

Nothing is said here about integers. The entries at and past the slot `2 (2L + 2K + 1) + 1`
are not compared.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection transposedConvection
  swirlDivSinθ)
open NavierStokes.Nonuniqueness.FiniteRank (LaurentShape velocityParityθ₀ rowCombination
  scalarLaurent polarLaurent swirlLaurent laurentCos_rowCombination laurentSin_rowCombination
  laurentCos_scalarLaurent laurentSin_polarLaurent laurentSin_swirlLaurent)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (opLeafLen opScalars prodE prodCosE
  widenE four_mul_add_one)

/-! ### A factor `1 / s` against `s²` -/

/-- If `x = (1 / s) y`, then `s² x = s y`, for every real `s`: at `s = 0` both sides are zero.
The one fact used is `s · s / s = s`. -/
theorem sq_mul_eq_mul_of_eq_one_div_mul {s x y : ℝ} (h : x = 1 / s * y) :
    s ^ 2 * x = s * y := by
  rw [h]
  linear_combination y * mul_self_div_self s

/-! ### The three building blocks as derived series, for any leaves -/

section Blocks

variable {n w : ℕ → ℕ} {c : ℕ → Bool} {ρ : ℕ → ℕ → ℝ} {L K f p : ℕ} {b : Bool}

/-- **The block `widenE K f` is a derived series**, for any lengths `n`, windows `w` and kinds
`c` of the leaves: if the leaf `f` has `2 w f + 1` slots, the shape of its kind and the window
`2L`, the block is a series of the kind of the leaf on the window `2L + 2K + 1`. -/
theorem isSeries_widenE_of_shape (hn : n f = 2 * w f + 1)
    (hρ : LaurentShape (c f) (w f) (ρ f)) (hw : w f = 2 * L) (hb : c f = b) :
    RowExpr.IsSeries n w c ρ (widenE K f) b (2 * L + 2 * K + 1) :=
  ((RowExpr.IsSeries.leaf f hn hρ).shift (2 * K + 1)).of_eq hb (by omega)

/-- **The block `prodE f p` is a derived series**, for any lengths, windows and kinds of the
leaves: if the leaves `f` and `p` have `2 w f + 1` and `2 w p + 1` slots, the shapes of their
kinds and the windows `2L` and `2K`, the block is a series on the window `2L + 2K + 1`, a
cosine series if the two leaves have one kind and a sine series otherwise. -/
theorem isSeries_prodE_of_shape (hnf : n f = 2 * w f + 1)
    (hρf : LaurentShape (c f) (w f) (ρ f)) (hnp : n p = 2 * w p + 1)
    (hρp : LaurentShape (c p) (w p) (ρ p)) (hwf : w f = 2 * L) (hwp : w p = 2 * K)
    (hb : (c f == c p) = b) :
    RowExpr.IsSeries n w c ρ (prodE f p) b (2 * L + 2 * K + 1) :=
  (((RowExpr.IsSeries.leaf f hnf hρf).mul (RowExpr.IsSeries.leaf p hnp hρp) hnf hnp).shift
    1).of_eq hb (by omega)

/-- **The block `prodCosE f p` is a derived series**, for any lengths, windows and kinds of the
leaves: if the leaves `f`, `p` and `23` have the slots of their windows and the shapes of their
kinds, with the windows `2L`, `2K` and `1`, the block is a series on the window `2L + 2K + 1`,
of the kind of the product of the three. -/
theorem isSeries_prodCosE_of_shape (hnf : n f = 2 * w f + 1)
    (hρf : LaurentShape (c f) (w f) (ρ f)) (hnp : n p = 2 * w p + 1)
    (hρp : LaurentShape (c p) (w p) (ρ p)) (hn : n 23 = 2 * w 23 + 1)
    (hρ : LaurentShape (c 23) (w 23) (ρ 23)) (hwf : w f = 2 * L) (hwp : w p = 2 * K)
    (hw : w 23 = 1) (hb : (c f == (c p == c 23)) = b) :
    RowExpr.IsSeries n w c ρ (prodCosE f p) b (2 * L + 2 * K + 1) := by
  have hlen : RowExpr.len n (.mul (.leaf p) (.leaf 23) : RowExpr ℕ ℕ) =
      2 * (w p + w 23) + 1 := by
    change n p + n 23 - 1 = 2 * (w p + w 23) + 1
    omega
  exact ((RowExpr.IsSeries.leaf f hnf hρf).mul
    ((RowExpr.IsSeries.leaf p hnp hρp).mul (RowExpr.IsSeries.leaf 23 hn hρ) hnp hn) hnf
    hlen).of_eq hb (by omega)

end Blocks

/-- `LeafShapes.isSeries_widenE` is `isSeries_widenE_of_shape` at the 27 leaves of the residual
program. -/
example : type_of% @LeafShapes.isSeries_widenE := by
  intro L K ρ h f b hf hw hb
  exact isSeries_widenE_of_shape (opLeafLen_eq_leafWindow L K hf) (h.shape hf) hw hb

/-- `LeafShapes.isSeries_prodE` is `isSeries_prodE_of_shape` at the 27 leaves of the residual
program. -/
example : type_of% @LeafShapes.isSeries_prodE := by
  intro L K ρ h f p b hf hp hwf hwp hb
  exact isSeries_prodE_of_shape (opLeafLen_eq_leafWindow L K hf) (h.shape hf)
    (opLeafLen_eq_leafWindow L K hp) (h.shape hp) hwf hwp hb

/-- `LeafShapes.isSeries_prodCosE` is `isSeries_prodCosE_of_shape` at the 27 leaves of the
residual program. -/
example : type_of% @LeafShapes.isSeries_prodCosE := by
  intro L K ρ h f p b hf hp hwf hwp hb
  exact isSeries_prodCosE_of_shape (opLeafLen_eq_leafWindow L K hf) (h.shape hf)
    (opLeafLen_eq_leafWindow L K hp) (h.shape hp)
    (opLeafLen_eq_leafWindow L K (by omega : (23 : ℕ) < 27))
    (h.shape (by omega : (23 : ℕ) < 27)) hwf hwp rfl hb

/-! ### The kinds, the lengths and the shapes of the 32 leaves -/

/-- Below the leaf `27` the kinds of the 32 leaves are those of the residual program. -/
theorem solveLeafIsCos_of_lt {i : ℕ} (hi : i < 27) : solveLeafIsCos i = leafIsCos i := by
  interval_cases i <;> rfl

/-- For the 32 leaves the number of slots of the leaf `i` is that of its window:
`opLeafLen L K i = 2 * leafWindow L K i + 1`. The five new leaves have `4L + 1` slots and the
window `2L`. -/
theorem opLeafLen_eq_leafWindow_of_lt (L K : ℕ) {i : ℕ} (hi : i < 32) :
    opLeafLen L K i = 2 * leafWindow L K i + 1 := by
  by_cases h27 : i < 27
  · exact opLeafLen_eq_leafWindow L K h27
  · have h : 27 ≤ i := Nat.le_of_not_lt h27
    interval_cases i <;> exact four_mul_add_one L

/-- The value at `θ` of the series of the leaf `i` of the 32 leaves: the cosine or the sine
series, as `solveLeafIsCos i` says, of the row `ρ i` on the window `leafWindow L K i`. -/
def solveLeafValue (L K : ℕ) (ρ : ℕ → ℕ → ℝ) (θ : ℝ) (i : ℕ) : ℝ :=
  laurentEval (solveLeafIsCos i) (leafWindow L K i) (ρ i) θ

/-- **The shapes of the 32 leaves**, for a field with `L` and a profile with `K` angular
columns: every leaf `i < 32` is symmetric on its window if `solveLeafIsCos i` and antisymmetric
otherwise. Below the leaf `27` these are the shapes `LeafShapes`. -/
def SolveLeafShapes (L K : ℕ) (ρ : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < 32, LaurentShape (solveLeafIsCos i) (leafWindow L K i) (ρ i)

namespace SolveLeafShapes

variable {L K : ℕ} {ρ : ℕ → ℕ → ℝ}

/-- The block `widenE K f` of a leaf `f < 32` on the window `2L` is a series of the kind of the
leaf on the window `2L + 2K + 1`. -/
theorem isSeries_widenE (h : SolveLeafShapes L K ρ) (f : ℕ) (b : Bool) (hf : f < 32)
    (hw : leafWindow L K f = 2 * L) (hb : solveLeafIsCos f = b) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (widenE K f) b
      (2 * L + 2 * K + 1) :=
  isSeries_widenE_of_shape (opLeafLen_eq_leafWindow_of_lt L K hf) (h f hf) hw hb

/-- The block `prodE f p` of a leaf `f < 32` on the window `2L` and a leaf `p < 32` on the
window `2K` is a series on the window `2L + 2K + 1`: a cosine series if the two leaves have one
kind, a sine series otherwise. -/
theorem isSeries_prodE (h : SolveLeafShapes L K ρ) (f p : ℕ) (b : Bool) (hf : f < 32)
    (hp : p < 32) (hwf : leafWindow L K f = 2 * L) (hwp : leafWindow L K p = 2 * K)
    (hb : (solveLeafIsCos f == solveLeafIsCos p) = b) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (prodE f p) b
      (2 * L + 2 * K + 1) :=
  isSeries_prodE_of_shape (opLeafLen_eq_leafWindow_of_lt L K hf) (h f hf)
    (opLeafLen_eq_leafWindow_of_lt L K hp) (h p hp) hwf hwp hb

/-- The block `prodCosE f p` of a leaf `f < 32` on the window `2L`, a leaf `p < 32` on the
window `2K` and the leaf `23` is a series on the window `2L + 2K + 1`, of the kind of the
product of the three. -/
theorem isSeries_prodCosE (h : SolveLeafShapes L K ρ) (f p : ℕ) (b : Bool) (hf : f < 32)
    (hp : p < 32) (hwf : leafWindow L K f = 2 * L) (hwp : leafWindow L K p = 2 * K)
    (hb : (solveLeafIsCos f == (solveLeafIsCos p == solveLeafIsCos 23)) = b) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (prodCosE f p) b
      (2 * L + 2 * K + 1) :=
  isSeries_prodCosE_of_shape (opLeafLen_eq_leafWindow_of_lt L K hf) (h f hf)
    (opLeafLen_eq_leafWindow_of_lt L K hp) (h p hp)
    (opLeafLen_eq_leafWindow_of_lt L K (by omega : (23 : ℕ) < 32))
    (h 23 (by omega)) hwf hwp rfl hb

/-! ### The three families as derived series -/

-- In the derivations below every `rfl` is a closed computation of `leafWindow` or of
-- `solveLeafIsCos` at numerals, as in `LeafShapes.isSeries_velExpr0`.

/-- **The radial expression of the adjoint residual is a cosine series on the window
`2L + 2K + 1`**, at leaves with their shapes: every term is a widened cosine row, a product of
two cosine rows or a product of two sine rows. -/
theorem isSeries_adjointExpr0 (h : SolveLeafShapes L K ρ) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (adjointExpr0 K) true
      (2 * L + 2 * K + 1) :=
  ((((((((((h.isSeries_widenE 0 true (by omega) rfl rfl).add
    ((h.isSeries_widenE 3 true (by omega) rfl rfl).smul 5)).add
    ((h.isSeries_widenE 27 true (by omega) rfl rfl).smul 6)).add
    (((h.isSeries_prodE 6 13 true (by omega) (by omega) rfl rfl rfl).smul 0).smul 2)).add
    ((h.isSeries_prodE 9 14 true (by omega) (by omega) rfl rfl rfl).smul 1)).add
    (((h.isSeries_prodE 4 14 true (by omega) (by omega) rfl rfl rfl).smul 1).smul 2)).add
    (((h.isSeries_prodE 5 15 true (by omega) (by omega) rfl rfl rfl).smul 1).smul 2)).add
    ((h.isSeries_prodE 3 16 true (by omega) (by omega) rfl rfl rfl).smul 0)).add
    (((h.isSeries_prodE 4 17 true (by omega) (by omega) rfl rfl rfl).smul 0).smul 2)).add
    (((h.isSeries_prodE 5 18 true (by omega) (by omega) rfl rfl rfl).smul 0).smul 2)).add
    ((h.isSeries_widenE 30 true (by omega) rfl rfl).smul 2)

/-- **The polar expression of the adjoint residual is a sine series on the window
`2L + 2K + 1`**, at leaves with their shapes: every term is a widened sine row or a product
with one sine row. -/
theorem isSeries_adjointExpr1 (h : SolveLeafShapes L K ρ) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (adjointExpr1 K) false
      (2 * L + 2 * K + 1) :=
  (((((((((((h.isSeries_widenE 1 false (by omega) rfl rfl).add
    ((h.isSeries_widenE 4 false (by omega) rfl rfl).smul 5)).add
    ((h.isSeries_widenE 28 false (by omega) rfl rfl).smul 6)).add
    (((h.isSeries_prodE 7 13 false (by omega) (by omega) rfl rfl rfl).smul 0).smul 2)).add
    (((h.isSeries_prodE 10 14 false (by omega) (by omega) rfl rfl rfl).smul 1).smul 2)).add
    ((((h.isSeries_prodE 3 14 false (by omega) (by omega) rfl rfl rfl).smul 1).smul 3).smul
      2)).add
    ((h.isSeries_prodCosE 12 15 false (by omega) (by omega) rfl rfl rfl).smul 4)).add
    ((h.isSeries_prodE 3 19 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodE 4 20 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodE 4 13 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodE 5 21 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_widenE 31 false (by omega) rfl rfl).smul 2)

/-- **The azimuthal expression of the adjoint residual is a sine series on the window
`2L + 2K + 1`**, at leaves with their shapes: every term is a widened sine row or a product
with one sine row. -/
theorem isSeries_adjointExpr2 (h : SolveLeafShapes L K ρ) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (adjointExpr2 K) false
      (2 * L + 2 * K + 1) :=
  (((((((((h.isSeries_widenE 2 false (by omega) rfl rfl).add
    ((h.isSeries_widenE 5 false (by omega) rfl rfl).smul 5)).add
    ((h.isSeries_widenE 29 false (by omega) rfl rfl).smul 6)).add
    (((h.isSeries_prodE 8 13 false (by omega) (by omega) rfl rfl rfl).smul 0).smul 2)).add
    (((h.isSeries_prodE 11 14 false (by omega) (by omega) rfl rfl rfl).smul 1).smul 2)).add
    ((((h.isSeries_prodE 3 15 false (by omega) (by omega) rfl rfl rfl).smul 1).smul 3).smul
      2)).add
    ((((h.isSeries_prodCosE 4 22 false (by omega) (by omega) rfl rfl rfl).smul 4).smul 3).smul
      2)).add
    ((h.isSeries_prodE 5 13 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodCosE 12 14 false (by omega) (by omega) rfl rfl rfl).smul 4)).add
    ((h.isSeries_widenE 26 false (by omega) rfl rfl).smul 2)

/-- **The expression of the component `k` of the adjoint residual is a series on the window
`2L + 2K + 1`**: a cosine series for the radial component `k = 0`, a sine series for the polar
and the azimuthal one. -/
theorem isSeries_adjointExprOf (h : SolveLeafShapes L K ρ) (k : Fin 3) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (adjointExprOf K k)
      (decide (k = 0)) (2 * L + 2 * K + 1) := by
  fin_cases k
  · exact h.isSeries_adjointExpr0
  · exact h.isSeries_adjointExpr1
  · exact h.isSeries_adjointExpr2

/-- **The four terms of the expressions of the Stokes residual and of the Laplacian are series
of the kind of the component.** For the component `k`, the widened rows of the leaves `k`,
`24 + k`, `3 + k` and `27 + k`, with the multiples that the two expressions give them, are
series on the window `2L + 2K + 1`: cosine series for `k = 0`, sine series for `k = 1, 2`. -/
theorem isSeries_fieldTerms (h : SolveLeafShapes L K ρ) (k : Fin 3) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ
        (RowExpr.smul 2 (widenE K k)) (decide (k = 0)) (2 * L + 2 * K + 1) ∧
      RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ
        (RowExpr.smul 2 (widenE K (Nat.add 24 k))) (decide (k = 0)) (2 * L + 2 * K + 1) ∧
      RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ
        (RowExpr.smul 2 (RowExpr.smul 7 (widenE K (Nat.add 3 k)))) (decide (k = 0))
        (2 * L + 2 * K + 1) ∧
      RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ
        (RowExpr.smul 2 (RowExpr.smul 8 (widenE K (Nat.add 27 k)))) (decide (k = 0))
        (2 * L + 2 * K + 1) := by
  fin_cases k
  · exact ⟨(h.isSeries_widenE 0 true (by omega) rfl rfl).smul 2,
      (h.isSeries_widenE 24 true (by omega) rfl rfl).smul 2,
      ((h.isSeries_widenE 3 true (by omega) rfl rfl).smul 7).smul 2,
      ((h.isSeries_widenE 27 true (by omega) rfl rfl).smul 8).smul 2⟩
  · exact ⟨(h.isSeries_widenE 1 false (by omega) rfl rfl).smul 2,
      (h.isSeries_widenE 25 false (by omega) rfl rfl).smul 2,
      ((h.isSeries_widenE 4 false (by omega) rfl rfl).smul 7).smul 2,
      ((h.isSeries_widenE 28 false (by omega) rfl rfl).smul 8).smul 2⟩
  · exact ⟨(h.isSeries_widenE 2 false (by omega) rfl rfl).smul 2,
      (h.isSeries_widenE 26 false (by omega) rfl rfl).smul 2,
      ((h.isSeries_widenE 5 false (by omega) rfl rfl).smul 7).smul 2,
      ((h.isSeries_widenE 29 false (by omega) rfl rfl).smul 8).smul 2⟩

/-- **The expression of the component `k` of the Stokes residual is a series on the window
`2L + 2K + 1`**: a cosine series for `k = 0`, a sine series for `k = 1, 2`. It is the sum of
the four terms of `isSeries_fieldTerms`. -/
theorem isSeries_stokesExprOf (h : SolveLeafShapes L K ρ) (k : Fin 3) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (stokesExprOf K k)
      (decide (k = 0)) (2 * L + 2 * K + 1) := by
  obtain ⟨h0, h24, h3, h27⟩ := h.isSeries_fieldTerms k
  exact ((h0.add h24).add h3).add h27

/-- **The expression of the component `k` of the Laplacian is a series on the window
`2L + 2K + 1`**: a cosine series for `k = 0`, a sine series for `k = 1, 2`. It is the sum of
three of the four terms of `isSeries_fieldTerms`: the leaf `24 + k` is not read. -/
theorem isSeries_laplaceExprOf (h : SolveLeafShapes L K ρ) (k : Fin 3) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (laplaceExprOf K k)
      (decide (k = 0)) (2 * L + 2 * K + 1) := by
  obtain ⟨h0, -, h3, h27⟩ := h.isSeries_fieldTerms k
  exact (h0.add h3).add h27

end SolveLeafShapes

/-! ### The exact scalars and the polynomials -/

/-- **The exact scalars** of the three families at the scale `s` and at `β`: the five scalars
`opScalars s β` of the residual program, then `s² sin β cos β`, `s² sin² β`,
`(s² / 2) sin β cos β`, `(s² / 2) sin² β`. Zero past the ninth. -/
def solveScalars (s β : ℝ) : ℕ → ℝ
  | 5 => s ^ 2 * Real.sin β * Real.cos β
  | 6 => s ^ 2 * Real.sin β ^ 2
  | 7 => s ^ 2 / 2 * Real.sin β * Real.cos β
  | 8 => s ^ 2 / 2 * Real.sin β ^ 2
  | k => opScalars s β k

/-- The value of the cosine series of the radial expression `adjointExpr0 K` of the adjoint
residual from the values `u i` of the series of the leaves, the scale `s` and `β`. The products
`u 9 * u 14`, `u 4 * u 14`, `u 5 * u 15`, `u 4 * u 17`, `u 5 * u 18` are products of two sine
series. -/
def adjointValue0 (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  u 0 + s ^ 2 * (Real.sin β * Real.cos β * u 3 + Real.sin β ^ 2 * u 27) -
    s * Real.sin β * Real.cos β * (u 6 * u 13) -
    s * Real.cos β * (u 9 * u 14 - u 4 * u 14 - u 5 * u 15) +
    s * Real.sin β * Real.cos β * (u 3 * u 16 + u 4 * u 17 + u 5 * u 18) - u 30

/-- The value of the sine series of the polar expression `adjointExpr1 K` of the adjoint
residual from the values `u i` of the series of the leaves, the scale `s` and `β`. -/
def adjointValue1 (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  u 1 + s ^ 2 * (Real.sin β * Real.cos β * u 4 + Real.sin β ^ 2 * u 28) -
    s * Real.sin β * Real.cos β * (u 7 * u 13) -
    s * Real.cos β * (u 10 * u 14 + 2 * (u 3 * u 14)) +
    s * Real.cos β / 2 * (u 12 * (u 15 * u 23)) +
    s * Real.cos β * (u 3 * u 19 + u 4 * u 20 + u 4 * u 13 + u 5 * u 21) - u 31

/-- The value of the sine series of the azimuthal expression `adjointExpr2 K` of the adjoint
residual from the values `u i` of the series of the leaves, the scale `s` and `β`. -/
def adjointValue2 (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  u 2 + s ^ 2 * (Real.sin β * Real.cos β * u 5 + Real.sin β ^ 2 * u 29) -
    s * Real.sin β * Real.cos β * (u 8 * u 13) -
    s * Real.cos β * (u 11 * u 14 + 2 * (u 3 * u 15) - u 5 * u 13) -
    s * Real.cos β / 2 * (2 * (u 4 * (u 22 * u 23)) - u 12 * (u 14 * u 23)) - u 26

/-- The value of the series of the expression of the component `k` of the adjoint residual:
`adjointValue0` for the radial component, `adjointValue1` for the polar one, `adjointValue2`
for the azimuthal one. -/
def adjointValue (k : Fin 3) (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  if k = 0 then adjointValue0 u s β else if k = 1 then adjointValue1 u s β
  else adjointValue2 u s β

/-- The value of the series of the expression `stokesExprOf K k` of the Stokes residual from
the values `u i` of the series of the leaves, the scale `s` and `β`:
`-u_k - u_(24+k) - (s² / 2) (sin β cos β u_(3+k) + sin² β u_(27+k))`. -/
def stokesValue (k : ℕ) (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  -u k - u (24 + k) -
    s ^ 2 / 2 * (Real.sin β * Real.cos β * u (3 + k) + Real.sin β ^ 2 * u (27 + k))

/-- The value of the series of the expression `laplaceExprOf K k` of the Laplacian from the
values `u i` of the series of the leaves, the scale `s` and `β`:
`-u_k - (s² / 2) (sin β cos β u_(3+k) + sin² β u_(27+k))`. -/
def laplaceValue (k : ℕ) (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  -u k - s ^ 2 / 2 * (Real.sin β * Real.cos β * u (3 + k) + Real.sin β ^ 2 * u (27 + k))

-- In the lemmas below each `change` states what `RowExpr.seriesValue` computes, term by term
-- in the order of the expression, with `laurentSign` evaluated (`-1` for two sine rows, `1`
-- otherwise) and the scalars `solveScalars s β` written out.

/-- The radial expression of the adjoint residual evaluated at numbers `u i` in the place of
the leaves, with the sign `-1` at its five products of two sine series, is `adjointValue0`
(all `u`, `s`, `β`). -/
theorem seriesValue_adjointExpr0 (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue solveLeafIsCos u (solveScalars s β) (adjointExpr0 K) =
      adjointValue0 u s β := by
  change u 0 + s ^ 2 * Real.sin β * Real.cos β * u 3 + s ^ 2 * Real.sin β ^ 2 * u 27 +
      -1 * (s * Real.sin β * Real.cos β * (1 * (u 6 * u 13))) +
      s * Real.cos β * (-1 * (u 9 * u 14)) +
      -1 * (s * Real.cos β * (-1 * (u 4 * u 14))) +
      -1 * (s * Real.cos β * (-1 * (u 5 * u 15))) +
      s * Real.sin β * Real.cos β * (1 * (u 3 * u 16)) +
      -1 * (s * Real.sin β * Real.cos β * (-1 * (u 4 * u 17))) +
      -1 * (s * Real.sin β * Real.cos β * (-1 * (u 5 * u 18))) +
      -1 * u 30 = adjointValue0 u s β
  unfold adjointValue0
  ring

/-- The polar expression of the adjoint residual evaluated at numbers `u i` in the place of
the leaves is `adjointValue1` (all `u`, `s`, `β`). No product of it has two sine factors. -/
theorem seriesValue_adjointExpr1 (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue solveLeafIsCos u (solveScalars s β) (adjointExpr1 K) =
      adjointValue1 u s β := by
  change u 1 + s ^ 2 * Real.sin β * Real.cos β * u 4 + s ^ 2 * Real.sin β ^ 2 * u 28 +
      -1 * (s * Real.sin β * Real.cos β * (1 * (u 7 * u 13))) +
      -1 * (s * Real.cos β * (1 * (u 10 * u 14))) +
      -1 * (2 * (s * Real.cos β * (1 * (u 3 * u 14)))) +
      s * Real.cos β / 2 * (1 * (u 12 * (1 * (u 15 * u 23)))) +
      s * Real.cos β * (1 * (u 3 * u 19)) +
      s * Real.cos β * (1 * (u 4 * u 20)) +
      s * Real.cos β * (1 * (u 4 * u 13)) +
      s * Real.cos β * (1 * (u 5 * u 21)) +
      -1 * u 31 = adjointValue1 u s β
  unfold adjointValue1
  ring

/-- The azimuthal expression of the adjoint residual evaluated at numbers `u i` in the place
of the leaves is `adjointValue2` (all `u`, `s`, `β`). No product of it has two sine factors. -/
theorem seriesValue_adjointExpr2 (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue solveLeafIsCos u (solveScalars s β) (adjointExpr2 K) =
      adjointValue2 u s β := by
  change u 2 + s ^ 2 * Real.sin β * Real.cos β * u 5 + s ^ 2 * Real.sin β ^ 2 * u 29 +
      -1 * (s * Real.sin β * Real.cos β * (1 * (u 8 * u 13))) +
      -1 * (s * Real.cos β * (1 * (u 11 * u 14))) +
      -1 * (2 * (s * Real.cos β * (1 * (u 3 * u 15)))) +
      -1 * (2 * (s * Real.cos β / 2 * (1 * (u 4 * (1 * (u 22 * u 23)))))) +
      s * Real.cos β * (1 * (u 5 * u 13)) +
      s * Real.cos β / 2 * (1 * (u 12 * (1 * (u 14 * u 23)))) +
      -1 * u 26 = adjointValue2 u s β
  unfold adjointValue2
  ring

/-- The expression of the component `k` of the adjoint residual evaluated at numbers `u i` in
the place of the leaves is `adjointValue k` (all `u`, `s`, `β`, `k`). -/
theorem seriesValue_adjointExprOf (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) (k : Fin 3) :
    RowExpr.seriesValue solveLeafIsCos u (solveScalars s β) (adjointExprOf K k) =
      adjointValue k u s β := by
  fin_cases k
  · exact seriesValue_adjointExpr0 K u s β
  · exact seriesValue_adjointExpr1 K u s β
  · exact seriesValue_adjointExpr2 K u s β

/-- The expression `stokesExprOf K k` evaluated at numbers `u i` in the place of the leaves is
`stokesValue k` (all `u`, `s`, `β` and every index `k`). It has no product. -/
theorem seriesValue_stokesExprOf (K k : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue solveLeafIsCos u (solveScalars s β) (stokesExprOf K k) =
      stokesValue k u s β := by
  change -1 * u k + -1 * u (24 + k) +
      -1 * (s ^ 2 / 2 * Real.sin β * Real.cos β * u (3 + k)) +
      -1 * (s ^ 2 / 2 * Real.sin β ^ 2 * u (27 + k)) = stokesValue k u s β
  unfold stokesValue
  ring

/-- The expression `laplaceExprOf K k` evaluated at numbers `u i` in the place of the leaves
is `laplaceValue k` (all `u`, `s`, `β` and every index `k`). It has no product. -/
theorem seriesValue_laplaceExprOf (K k : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue solveLeafIsCos u (solveScalars s β) (laplaceExprOf K k) =
      laplaceValue k u s β := by
  change -1 * u k + -1 * (s ^ 2 / 2 * Real.sin β * Real.cos β * u (3 + k)) +
      -1 * (s ^ 2 / 2 * Real.sin β ^ 2 * u (27 + k)) = laplaceValue k u s β
  unfold laplaceValue
  ring

/-! ### The values of the series of the entries, at any leaves with their shapes -/

section Values

variable {L K : ℕ} {ρ : ℕ → ℕ → ℝ}

/-- **The value of the expression of the component `k` of the adjoint residual**: the series
on the window `2L + 2K + 1` of the entries of `adjointExprOf K k` at the scalars
`solveScalars s β`, a cosine series for `k = 0` and a sine series for `k = 1, 2`, has at `θ`
the value `adjointValue k` of the values of the series of the leaves (all leaves with their
shapes, all `s`, `β`, `θ`, `k`). -/
theorem laurentEval_coeff_adjointExprOf (h : SolveLeafShapes L K ρ) (s β θ : ℝ) (k : Fin 3) :
    laurentEval (decide (k = 0)) (2 * L + 2 * K + 1)
        (RowExpr.coeff (opLeafLen L K) ρ (solveScalars s β) (adjointExprOf K k)) θ =
      adjointValue k (solveLeafValue L K ρ θ) s β :=
  ((h.isSeries_adjointExprOf k).laurentEval_coeff (solveScalars s β) θ).trans
    (seriesValue_adjointExprOf K (solveLeafValue L K ρ θ) s β k)

/-- **The value of the expression of the component `k` of the Stokes residual**: the series on
the window `2L + 2K + 1` of the entries of `stokesExprOf K k` at the scalars
`solveScalars s β` has at `θ` the value `stokesValue k` of the values of the series of the
leaves (all leaves with their shapes, all `s`, `β`, `θ`, `k`). -/
theorem laurentEval_coeff_stokesExprOf (h : SolveLeafShapes L K ρ) (s β θ : ℝ) (k : Fin 3) :
    laurentEval (decide (k = 0)) (2 * L + 2 * K + 1)
        (RowExpr.coeff (opLeafLen L K) ρ (solveScalars s β) (stokesExprOf K k)) θ =
      stokesValue k (solveLeafValue L K ρ θ) s β :=
  ((h.isSeries_stokesExprOf k).laurentEval_coeff (solveScalars s β) θ).trans
    (seriesValue_stokesExprOf K k (solveLeafValue L K ρ θ) s β)

/-- **The value of the expression of the component `k` of the Laplacian**: the series on the
window `2L + 2K + 1` of the entries of `laplaceExprOf K k` at the scalars `solveScalars s β`
has at `θ` the value `laplaceValue k` of the values of the series of the leaves (all leaves
with their shapes, all `s`, `β`, `θ`, `k`). -/
theorem laurentEval_coeff_laplaceExprOf (h : SolveLeafShapes L K ρ) (s β θ : ℝ) (k : Fin 3) :
    laurentEval (decide (k = 0)) (2 * L + 2 * K + 1)
        (RowExpr.coeff (opLeafLen L K) ρ (solveScalars s β) (laplaceExprOf K k)) θ =
      laplaceValue k (solveLeafValue L K ρ θ) s β :=
  ((h.isSeries_laplaceExprOf k).laurentEval_coeff (solveScalars s β) θ).trans
    (seriesValue_laplaceExprOf K k (solveLeafValue L K ρ θ) s β)

end Values

/-! ### The polynomials as tables, for all tables of a field and of a profile -/

section Tables

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ}

/-- **The values of the series of the leaves as values of tables.** For numbers `u i`, the
velocity tables `U` of a field and `P` of a profile, at `(β, θ)`: the leaves `3, 4, 5` are the
tables of the field, `6, 7, 8` their weighted derivatives `cos β ∂_β U_k - sin β U_k`,
`9, 10, 11` their derivatives in `θ`, `12` the swirl table over `sin θ`, `13` to `22` the same
ten numbers of the profile, `23` is `2 cos θ`, and `27, 28, 29` are the derivatives in `β` of
the tables of the field. One field for each leaf. -/
structure LeafTableValues (u : ℕ → ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ)
    (P : Fin 3 → TrigPoly2 Kβ Kθ ℝ) (β θ : ℝ) : Prop where
  /-- The leaf `3` is the radial table of the field. -/
  value0 : u 3 = (U 0).eval β θ
  /-- The leaf `4` is the polar table of the field. -/
  value1 : u 4 = (U 1).eval β θ
  /-- The leaf `5` is the azimuthal table of the field. -/
  value2 : u 5 = (U 2).eval β θ
  /-- The leaf `6` is the weighted derivative of the radial table of the field. -/
  weighted0 : u 6 = Real.cos β * (U 0).dβ.eval β θ - Real.sin β * (U 0).eval β θ
  /-- The leaf `7` is the weighted derivative of the polar table of the field. -/
  weighted1 : u 7 = Real.cos β * (U 1).dβ.eval β θ - Real.sin β * (U 1).eval β θ
  /-- The leaf `8` is the weighted derivative of the azimuthal table of the field. -/
  weighted2 : u 8 = Real.cos β * (U 2).dβ.eval β θ - Real.sin β * (U 2).eval β θ
  /-- The leaf `9` is the derivative in `θ` of the radial table of the field. -/
  dθ0 : u 9 = (U 0).dθ.eval β θ
  /-- The leaf `10` is the derivative in `θ` of the polar table of the field. -/
  dθ1 : u 10 = (U 1).dθ.eval β θ
  /-- The leaf `11` is the derivative in `θ` of the azimuthal table of the field. -/
  dθ2 : u 11 = (U 2).dθ.eval β θ
  /-- The leaf `12` is the azimuthal table of the field divided by `sin θ`. -/
  quot : u 12 = (swirlDivSinθ U).eval β θ
  /-- The leaf `13` is the radial table of the profile. -/
  profValue0 : u 13 = (P 0).eval β θ
  /-- The leaf `14` is the polar table of the profile. -/
  profValue1 : u 14 = (P 1).eval β θ
  /-- The leaf `15` is the azimuthal table of the profile. -/
  profValue2 : u 15 = (P 2).eval β θ
  /-- The leaf `16` is the weighted derivative of the radial table of the profile. -/
  profWeighted0 : u 16 = Real.cos β * (P 0).dβ.eval β θ - Real.sin β * (P 0).eval β θ
  /-- The leaf `17` is the weighted derivative of the polar table of the profile. -/
  profWeighted1 : u 17 = Real.cos β * (P 1).dβ.eval β θ - Real.sin β * (P 1).eval β θ
  /-- The leaf `18` is the weighted derivative of the azimuthal table of the profile. -/
  profWeighted2 : u 18 = Real.cos β * (P 2).dβ.eval β θ - Real.sin β * (P 2).eval β θ
  /-- The leaf `19` is the derivative in `θ` of the radial table of the profile. -/
  profDθ0 : u 19 = (P 0).dθ.eval β θ
  /-- The leaf `20` is the derivative in `θ` of the polar table of the profile. -/
  profDθ1 : u 20 = (P 1).dθ.eval β θ
  /-- The leaf `21` is the derivative in `θ` of the azimuthal table of the profile. -/
  profDθ2 : u 21 = (P 2).dθ.eval β θ
  /-- The leaf `22` is the azimuthal table of the profile divided by `sin θ`. -/
  profQuot : u 22 = (swirlDivSinθ P).eval β θ
  /-- The leaf `23` is `2 cos θ`. -/
  twoCos : u 23 = 2 * Real.cos θ
  /-- The leaf `27` is the derivative in `β` of the radial table of the field. -/
  deriv0 : u 27 = (U 0).dβ.eval β θ
  /-- The leaf `28` is the derivative in `β` of the polar table of the field. -/
  deriv1 : u 28 = (U 1).dβ.eval β θ
  /-- The leaf `29` is the derivative in `β` of the azimuthal table of the field. -/
  deriv2 : u 29 = (U 2).dβ.eval β θ

/-- The leaf of the eigenvalue term alone of the component `k`: `30` and `31` for the radial
and the polar component, `26` for the azimuthal one, whose leaf has no pressure gradient. -/
def massLeafIndex : Fin 3 → ℕ
  | 0 => 30
  | 1 => 31
  | 2 => 26

namespace LeafTableValues

variable {u : ℕ → ℝ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} {P : Fin 3 → TrigPoly2 Kβ Kθ ℝ}
  {β θ : ℝ}

/-- **The drift table in the leaves**: for numbers `u i` with the values of tables and every
component `k`, the value of the table `drift U k` of `-(u + x·∇u)/2` is
`-(sin β cos β u_(3+k) + sin² β u_(27+k)) / 2`. The degrees `Nβ ≥ Mβ + 2`, `Nθ ≥ Mθ` hold the
table. -/
theorem drift_eq (hu : LeafTableValues u U P β θ) (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ)
    (k : Fin 3) :
    (drift U k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      -(1 / 2) * (Real.sin β * Real.cos β * u (3 + (k : ℕ)) +
        Real.sin β ^ 2 * u (27 + (k : ℕ))) := by
  have e3 : u (3 + (k : ℕ)) = (U k).eval β θ := by
    fin_cases k
    exacts [hu.value0, hu.value1, hu.value2]
  have e27 : u (27 + (k : ℕ)) = (U k).dβ.eval β θ := by
    fin_cases k
    exacts [hu.deriv0, hu.deriv1, hu.deriv2]
  rw [e3, e27]
  exact CompactifiedTrig.eval_drift U β θ h₁ h₂ k

/-- **The products of the velocity expressions are the two transports.** For numbers `u i`
with the values of the tables `U` of a field and `P` of a profile, every `s` and every
component `k`: the polynomial `exprValue k u s β` of the residual program is
`u_k + s² (P·∇)U_k + s² (U·∇)P_k - u_(24+k)`, with the values of the tables
`convection s P U k` and `convection s U P k`. The degrees `Nβ ≥ Kβ + Mβ + 3`,
`Nθ ≥ Kθ + Mθ + 1` hold the tables. The scale is any real number: a table has the factor
`1 / s` and the leaves the factor `s`. -/
theorem exprValue_eq_transport (hu : LeafTableValues u U P β θ) (s : ℝ)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (k : Fin 3) :
    exprValue k u s β =
      u k + s ^ 2 * (convection s P U k : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        s ^ 2 * (convection s U P k : TrigPoly2 Nβ Nθ ℝ).eval β θ - u (24 + (k : ℕ)) := by
  fin_cases k
  · have hPU := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_zero (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    have hUP := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_zero (Nβ := Nβ) (Nθ := Nθ) s U P β θ (by omega)
        (by omega))
    change exprValue0 u s β =
      u 0 + s ^ 2 * (convection s P U 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        s ^ 2 * (convection s U P 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ - u 24
    rw [hPU, hUP, exprValue0, hu.weighted0, hu.profValue0, hu.value0, hu.profWeighted0, hu.dθ0,
      hu.profValue1, hu.value1, hu.value2, hu.profValue2, hu.profDθ0]
    ring
  · have hPU := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_one (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    have hUP := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_one (Nβ := Nβ) (Nθ := Nθ) s U P β θ (by omega)
        (by omega))
    change exprValue1 u s β =
      u 1 + s ^ 2 * (convection s P U 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        s ^ 2 * (convection s U P 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ - u 25
    rw [hPU, hUP, exprValue1, hu.weighted1, hu.profValue0, hu.value0, hu.profWeighted1, hu.dθ1,
      hu.profValue1, hu.value1, hu.profDθ1, hu.quot, hu.profValue2, hu.twoCos, hu.value2,
      hu.profQuot]
    ring
  · have hPU := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_two (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    have hUP := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_two (Nβ := Nβ) (Nθ := Nθ) s U P β θ (by omega)
        (by omega))
    change exprValue2 u s β =
      u 2 + s ^ 2 * (convection s P U 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        s ^ 2 * (convection s U P 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ - u 26
    rw [hPU, hUP, exprValue2, hu.weighted2, hu.profValue0, hu.value0, hu.profWeighted2, hu.dθ2,
      hu.profValue1, hu.profValue2, hu.value1, hu.profDθ2, hu.value2, hu.profQuot, hu.twoCos,
      hu.quot]
    ring

/-- **The products of the expressions of the adjoint residual are the transposed term less the
transport.** For numbers `u i` with the values of the tables `U` of a field and `P` of a
profile, every `s` and every component `k`: the polynomial `adjointValue k u s β` is
`u_k + s² (sin β cos β u_(3+k) + sin² β u_(27+k)) + s² ((∇P)ᵀ U)_k - s² (P·∇)U_k` minus the
leaf of the eigenvalue term, with the values of the tables `transposedConvection s P U k` and
`convection s P U k`. The degrees `Nβ ≥ Kβ + Mβ + 3`, `Nθ ≥ Kθ + Mθ + 1` hold the tables. The
scale is any real number. -/
theorem adjointValue_eq_transport (hu : LeafTableValues u U P β θ) (s : ℝ)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (k : Fin 3) :
    adjointValue k u s β =
      u k + s ^ 2 * (Real.sin β * Real.cos β * u (3 + (k : ℕ)) +
          Real.sin β ^ 2 * u (27 + (k : ℕ))) +
        s ^ 2 * (transposedConvection s P U k : TrigPoly2 Nβ Nθ ℝ).eval β θ -
        s ^ 2 * (convection s P U k : TrigPoly2 Nβ Nθ ℝ).eval β θ - u (massLeafIndex k) := by
  fin_cases k
  · have hT := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_transposedConvection_zero (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    have hC := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_zero (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    change adjointValue0 u s β =
      u 0 + s ^ 2 * (Real.sin β * Real.cos β * u 3 + Real.sin β ^ 2 * u 27) +
        s ^ 2 * (transposedConvection s P U 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ -
        s ^ 2 * (convection s P U 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ - u 30
    rw [hT, hC, adjointValue0, hu.value0, hu.weighted0, hu.profValue0, hu.dθ0, hu.profValue1,
      hu.value1, hu.value2, hu.profValue2, hu.profWeighted0, hu.profWeighted1,
      hu.profWeighted2]
    ring
  · have hT := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_transposedConvection_one (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    have hC := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_one (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    change adjointValue1 u s β =
      u 1 + s ^ 2 * (Real.sin β * Real.cos β * u 4 + Real.sin β ^ 2 * u 28) +
        s ^ 2 * (transposedConvection s P U 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ -
        s ^ 2 * (convection s P U 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ - u 31
    rw [hT, hC, adjointValue1, hu.value1, hu.weighted1, hu.profValue0, hu.dθ1, hu.profValue1,
      hu.value0, hu.quot, hu.profValue2, hu.twoCos, hu.profDθ0, hu.profDθ1, hu.value2,
      hu.profDθ2]
    ring
  · have hT := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_transposedConvection_two (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    have hC := sq_mul_eq_mul_of_eq_one_div_mul
      (CompactifiedTrig.eval_convection_two (Nβ := Nβ) (Nθ := Nθ) s P U β θ h₁ h₂)
    change adjointValue2 u s β =
      u 2 + s ^ 2 * (Real.sin β * Real.cos β * u 5 + Real.sin β ^ 2 * u 29) +
        s ^ 2 * (transposedConvection s P U 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ -
        s ^ 2 * (convection s P U 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ - u 26
    rw [hT, hC, adjointValue2, hu.value2, hu.weighted2, hu.profValue0, hu.dθ2, hu.profValue1,
      hu.value0, hu.profValue2, hu.value1, hu.profQuot, hu.twoCos, hu.quot]
    ring

end LeafTableValues

end Tables

/-! ### The exact leaves -/

variable {M L N K Nβ Nθ : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- The row at `β` of the derivative in `β` of the velocity table of the source `c`. -/
def fieldDerivRow (c : ℕ) (β : ℝ) : ℕ → ℝ :=
  rowCombination (stageValue B c .deriv · β) (fieldLaurent L c)

/-- **The exact leaves** of the row expressions of the adjoint residual, of the Stokes residual
and of the Laplacian of the stored odd field `B` at the profile `A`, at `β`: the 27 leaves
`residualLeaves B A lam β` of the residual; `27, 28, 29`: the rows of the derivatives in `β` of
the three velocity tables; `30, 31`: `B.scale ^ 2 λ` times the rows of the weighted velocity of
the radial and of the polar source, the eigenvalue term without the pressure gradient. Zero
past the 32nd. -/
def solveLeaves (lam β : ℝ) : ℕ → ℕ → ℝ
  | 27 => fieldDerivRow B 0 β
  | 28 => fieldDerivRow B 1 β
  | 29 => fieldDerivRow B 2 β
  | 30 => B.scale ^ 2 • (lam • massRow B 0 β)
  | 31 => B.scale ^ 2 • (lam • massRow B 1 β)
  | i => residualLeaves B A lam β i

/-- Below the leaf `27` the exact leaves are those of the residual. -/
theorem solveLeaves_of_lt (lam β : ℝ) {i : ℕ} (hi : i < 27) :
    solveLeaves B A lam β i = residualLeaves B A lam β i := by
  interval_cases i <;> rfl

/-- The exact leaves from the 32nd on are zero. -/
theorem solveLeaves_of_le (lam β : ℝ) {i : ℕ} (h : 32 ≤ i) : solveLeaves B A lam β i = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- **The shape of the row of the derivative in `β`** of the velocity table of the component
`k` of a stored odd field, at every `β`: symmetric on the window `2L` for the radial component,
antisymmetric for the polar and the azimuthal one. -/
theorem laurentShape_fieldDerivRow (k : Fin 3) (β : ℝ) :
    LaurentShape (decide (k = 0)) (2 * L) (fieldDerivRow B k β) := by
  fin_cases k
  · change IsLaurentSymm (2 * L) (fieldDerivRow B 0 β)
    exact FiniteRank.IsLaurentSymm.rowCombination
      (fun l ↦ FiniteRank.isLaurentSymm_scalarLaurent l) _
  · change IsLaurentAnti (2 * L) (fieldDerivRow B 1 β)
    exact FiniteRank.IsLaurentAnti.rowCombination
      (fun l ↦ FiniteRank.isLaurentAnti_polarLaurent l) _
  · change IsLaurentAnti (2 * L) (fieldDerivRow B 2 β)
    exact FiniteRank.IsLaurentAnti.rowCombination
      (fun l ↦ FiniteRank.isLaurentAnti_swirlLaurent l) _

/-- **The exact leaves have the shapes of their kinds.** For every stored odd field `B`, every
profile `A`, every number `lam` and every `β`: each of the 32 leaves of `solveLeaves B A lam β`
is a symmetric row or an antisymmetric row on its window, as `SolveLeafShapes` asks. Below the
leaf `27` this is `leafShapes_residualLeaves`. -/
theorem solveLeafShapes_solveLeaves (lam β : ℝ) :
    SolveLeafShapes L K (solveLeaves B A lam β) := by
  intro i hi
  by_cases h27 : i < 27
  · rw [solveLeafIsCos_of_lt h27, solveLeaves_of_lt B A lam β h27]
    exact (leafShapes_residualLeaves B A lam β).shape h27
  · have h : 27 ≤ i := Nat.le_of_not_lt h27
    interval_cases i
    · exact laurentShape_fieldDerivRow B 0 β
    · exact laurentShape_fieldDerivRow B 1 β
    · exact laurentShape_fieldDerivRow B 2 β
    · exact ((isLaurentSymm_massRow_zero B β).smul lam).smul (B.scale ^ 2)
    · exact ((isLaurentAnti_massRow_one B β).smul lam).smul (B.scale ^ 2)

/-! ### The series of the leaves of the field are its velocity tables -/

/-- The velocity tables of a stored odd field are those of column `0` plus those of the later
columns, at every point. -/
theorem eval_velocityTrig_eq_add (c : Fin 3) (β θ : ℝ) :
    (B.velocityTrig c).eval β θ =
      (B.firstColumn.velocityTrig c).eval β θ + (B.laterVelocityTrig c).eval β θ :=
  eval_add (B.firstColumn.velocityTrig c) (B.laterVelocityTrig c) β θ

/-- The derivatives in `β` of the velocity tables of a stored odd field are those of column
`0` plus those of the later columns, at every point. -/
theorem eval_dβ_velocityTrig_eq_add (c : Fin 3) (β θ : ℝ) :
    (B.velocityTrig c).dβ.eval β θ =
      (B.firstColumn.velocityTrig c).dβ.eval β θ + (B.laterVelocityTrig c).dβ.eval β θ := by
  change (B.firstColumn.velocityTrig c + B.laterVelocityTrig c).dβ.eval β θ = _
  rw [dβ_add, eval_add]

/-- The derivatives in `θ` of the velocity tables of a stored odd field are those of column
`0` plus those of the later columns, at every point. -/
theorem eval_dθ_velocityTrig_eq_add (c : Fin 3) (β θ : ℝ) :
    (B.velocityTrig c).dθ.eval β θ =
      (B.firstColumn.velocityTrig c).dθ.eval β θ + (B.laterVelocityTrig c).dθ.eval β θ := by
  change (B.firstColumn.velocityTrig c + B.laterVelocityTrig c).dθ.eval β θ = _
  rw [dθ_add, eval_add]

/-- The swirl table of a stored odd field divided by `sin θ` is that of the later columns, at
every point: column `0` has no swirl. -/
theorem eval_swirlDivSinθ_velocityTrig (β θ : ℝ) :
    (swirlDivSinθ B.velocityTrig).eval β θ = (swirlDivSinθ B.laterVelocityTrig).eval β θ := by
  have h0 : (divSinθ (B.firstColumn.velocityTrig 2)).eval β θ = 0 :=
    EigenResidual.eval_swirlDivSinθ_firstVelocityTrig B β θ
  change (divSinθ (B.firstColumn.velocityTrig 2 + B.laterVelocityTrig 2)).eval β θ =
    (divSinθ (B.laterVelocityTrig 2)).eval β θ
  rw [divSinθ_add, eval_add, h0, zero_add]

/-- **The leaves `3, 4, 5`**: the series of the row of the velocity table of the component `k`,
a cosine series for `k = 0` and a sine series for `k = 1, 2`, is the value of the table
`B.velocityTrig k`, at every `(β, θ)`. -/
theorem laurentEval_fieldValueRow (k : Fin 3) (β θ : ℝ) :
    laurentEval (decide (k = 0)) (2 * L) (fieldValueRow B k β) θ =
      (B.velocityTrig k).eval β θ := by
  fin_cases k
  · change laurentCos (2 * L) (fieldValueRow B 0 β) θ = (B.velocityTrig 0).eval β θ
    rw [laurentCos_fieldValueRow_zero, eval_velocityTrig_eq_add B,
      EigenResidual.eval_firstVelocityTrig_zero]
  · change laurentSin (2 * L) (fieldValueRow B 1 β) θ = (B.velocityTrig 1).eval β θ
    rw [laurentSin_fieldValueRow_one, eval_velocityTrig_eq_add B,
      EigenResidual.eval_firstVelocityTrig_one]
  · change laurentSin (2 * L) (fieldValueRow B 2 β) θ = (B.velocityTrig 2).eval β θ
    rw [laurentSin_fieldValueRow_two, eval_velocityTrig_eq_add B,
      EigenResidual.eval_firstVelocityTrig_two, zero_add]

/-- **The leaves `27, 28, 29`**: the series of the row of the derivative in `β` of the
velocity table of the component `k` is the value of the derivative in `β` of the table
`B.velocityTrig k`, at every `(β, θ)`. Column `0` is in closed form and the later columns are
`sum_stageValue_zero_deriv`, `_one_deriv`, `_two_deriv`. -/
theorem laurentEval_fieldDerivRow (k : Fin 3) (β θ : ℝ) :
    laurentEval (decide (k = 0)) (2 * L) (fieldDerivRow B k β) θ =
      (B.velocityTrig k).dβ.eval β θ := by
  fin_cases k
  · change laurentCos (2 * L)
      (rowCombination (fun l ↦ stageValue B 0 .deriv l β) (scalarLaurent L)) θ =
        (B.velocityTrig 0).dβ.eval β θ
    rw [eval_dβ_velocityTrig_eq_add B, EigenResidual.eval_dβ_firstVelocityTrig_zero,
      ← sum_stageValue_zero_deriv, laurentCos_rowCombination]
    exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]
  · change laurentSin (2 * L)
      (rowCombination (fun l ↦ stageValue B 1 .deriv l β) (polarLaurent L)) θ =
        (B.velocityTrig 1).dβ.eval β θ
    rw [eval_dβ_velocityTrig_eq_add B, EigenResidual.eval_dβ_firstVelocityTrig_one,
      ← sum_stageValue_one_deriv, laurentSin_rowCombination]
    exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]
  · change laurentSin (2 * L)
      (rowCombination (fun l ↦ stageValue B 2 .deriv l β) (swirlLaurent L)) θ =
        (B.velocityTrig 2).dβ.eval β θ
    rw [eval_dβ_velocityTrig_eq_add B, EigenResidual.eval_dβ_firstVelocityTrig_two, zero_add,
      ← sum_stageValue_two_deriv, laurentSin_rowCombination]
    exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]

/-- **The leaves `6, 7, 8`**: the series of the row of the weighted derivative of the velocity
table of the component `k` is `cos β ∂_β U_k - sin β U_k` for the table `U_k = B.velocityTrig k`,
at every `(β, θ)`. -/
theorem laurentEval_fieldWeightedRow (k : Fin 3) (β θ : ℝ) :
    laurentEval (decide (k = 0)) (2 * L) (fieldWeightedRow B k β) θ =
      Real.cos β * (B.velocityTrig k).dβ.eval β θ -
        Real.sin β * (B.velocityTrig k).eval β θ := by
  fin_cases k
  · change laurentCos (2 * L) (fieldWeightedRow B 0 β) θ =
      Real.cos β * (B.velocityTrig 0).dβ.eval β θ - Real.sin β * (B.velocityTrig 0).eval β θ
    rw [laurentCos_fieldWeightedRow_zero, eval_dβ_velocityTrig_eq_add B,
      eval_velocityTrig_eq_add B, EigenResidual.eval_dβ_firstVelocityTrig_zero,
      EigenResidual.eval_firstVelocityTrig_zero]
  · change laurentSin (2 * L) (fieldWeightedRow B 1 β) θ =
      Real.cos β * (B.velocityTrig 1).dβ.eval β θ - Real.sin β * (B.velocityTrig 1).eval β θ
    rw [laurentSin_fieldWeightedRow_one, eval_dβ_velocityTrig_eq_add B,
      eval_velocityTrig_eq_add B, EigenResidual.eval_dβ_firstVelocityTrig_one,
      EigenResidual.eval_firstVelocityTrig_one]
  · change laurentSin (2 * L) (fieldWeightedRow B 2 β) θ =
      Real.cos β * (B.velocityTrig 2).dβ.eval β θ - Real.sin β * (B.velocityTrig 2).eval β θ
    rw [laurentSin_fieldWeightedRow_two, eval_dβ_velocityTrig_eq_add B,
      eval_velocityTrig_eq_add B, EigenResidual.eval_dβ_firstVelocityTrig_two,
      EigenResidual.eval_firstVelocityTrig_two, zero_add, zero_add]

/-- **The leaves `9, 10, 11`**: the series of the row of the derivative in `θ` of the velocity
table of the component `k`, a sine series for `k = 0` and a cosine series for `k = 1, 2`, is
the value of the derivative in `θ` of the table `B.velocityTrig k`, at every `(β, θ)`. -/
theorem laurentEval_fieldDθRow (k : Fin 3) (β θ : ℝ) :
    laurentEval (!decide (k = 0)) (2 * L) (fieldDθRow B k β) θ =
      (B.velocityTrig k).dθ.eval β θ := by
  fin_cases k
  · change laurentSin (2 * L) (fieldDθRow B 0 β) θ = (B.velocityTrig 0).dθ.eval β θ
    rw [laurentSin_fieldDθRow_zero, eval_dθ_velocityTrig_eq_add B,
      EigenResidual.eval_dθ_firstVelocityTrig_zero]
  · change laurentCos (2 * L) (fieldDθRow B 1 β) θ = (B.velocityTrig 1).dθ.eval β θ
    rw [laurentCos_fieldDθRow_one, eval_dθ_velocityTrig_eq_add B,
      EigenResidual.eval_dθ_firstVelocityTrig_one]
  · change laurentCos (2 * L) (fieldDθRow B 2 β) θ = (B.velocityTrig 2).dθ.eval β θ
    rw [laurentCos_fieldDθRow_two, eval_dθ_velocityTrig_eq_add B,
      EigenResidual.eval_dθ_firstVelocityTrig_two, zero_add]

/-- **The leaf `12`**: the cosine series of the row of the swirl quotient is the value of the
table `swirlDivSinθ B.velocityTrig`, the swirl table divided by `sin θ`, at every `(β, θ)`. -/
theorem laurentCos_fieldQuotRow_eq_eval (β θ : ℝ) :
    laurentCos (2 * L) (fieldQuotRow B β) θ = (swirlDivSinθ B.velocityTrig).eval β θ := by
  rw [laurentCos_fieldQuotRow, eval_swirlDivSinθ_velocityTrig B]

/-- **The values of the series of the exact leaves are values of the tables of the field and
of the profile.** For every stored odd field `B`, every profile `A`, every `lam` and every
`(β, θ)`: the values of the series of the leaves `3` to `23` and `27, 28, 29` of
`solveLeaves B A lam β` are the values `LeafTableValues` of the tables `B.velocityTrig` and
`A.velocityTrig`. The leaves of the profile are level 8's. -/
theorem leafTableValues_solveLeaves (lam β θ : ℝ) :
    LeafTableValues (solveLeafValue L K (solveLeaves B A lam β) θ) B.velocityTrig
      A.velocityTrig β θ where
  value0 := laurentEval_fieldValueRow B 0 β θ
  value1 := laurentEval_fieldValueRow B 1 β θ
  value2 := laurentEval_fieldValueRow B 2 β θ
  weighted0 := laurentEval_fieldWeightedRow B 0 β θ
  weighted1 := laurentEval_fieldWeightedRow B 1 β θ
  weighted2 := laurentEval_fieldWeightedRow B 2 β θ
  dθ0 := laurentEval_fieldDθRow B 0 β θ
  dθ1 := laurentEval_fieldDθRow B 1 β θ
  dθ2 := laurentEval_fieldDθRow B 2 β θ
  quot := laurentCos_fieldQuotRow_eq_eval B β θ
  profValue0 := Determinant.laurentCos_profU_zero A β θ
  profValue1 := Determinant.laurentSin_profU_one A β θ
  profValue2 := Determinant.laurentSin_profU_two A β θ
  profWeighted0 := Determinant.laurentCos_profW_zero A β θ
  profWeighted1 := Determinant.laurentSin_profW_one A β θ
  profWeighted2 := Determinant.laurentSin_profW_two A β θ
  profDθ0 := Determinant.laurentSin_profDθ_zero A β θ
  profDθ1 := Determinant.laurentCos_profDθ_one A β θ
  profDθ2 := Determinant.laurentCos_profDθ_two A β θ
  profQuot := Determinant.laurentCos_profQ A β θ
  twoCos := laurentCos_twoCosRow θ
  deriv0 := laurentEval_fieldDerivRow B 0 β θ
  deriv1 := laurentEval_fieldDerivRow B 1 β θ
  deriv2 := laurentEval_fieldDerivRow B 2 β θ

/-! ### The leaves that do not enter a product -/

/-- The three velocity expressions of the residual program read the first 27 leaves only: at
the 32 exact leaves their polynomials are those at the 27 leaves of the residual. -/
theorem exprValue_solveLeafValue (lam β θ s : ℝ) (k : Fin 3) :
    exprValue k (solveLeafValue L K (solveLeaves B A lam β) θ) s β =
      exprValue k (leafValue L K (residualLeaves B A lam β) θ) s β := by
  fin_cases k <;> rfl

/-- The field-only leaves `0, 1, 2` do not depend on the number `lam`. -/
theorem solveLeafValue_fieldOnly_congr (lam lam' β θ : ℝ) (k : Fin 3) :
    solveLeafValue L K (solveLeaves B A lam β) θ k =
      solveLeafValue L K (solveLeaves B A lam' β) θ k := by
  fin_cases k <;> rfl

/-- **The leaves `24, 25, 26`**: the value of the series of the leaf `24 + k` is
`B.scale ^ 2` times `lam` times the series of the row of the weighted velocity of the component
`k`, plus `B.scale ^ 2` times the value of the pressure gradient table of the stored pressure.
For all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`; only `Nβ ≥ 2M + 5`, `Nθ ≥ 2L` are
used. -/
theorem solveLeafValue_subtracted (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) (β θ : ℝ) :
    solveLeafValue L K (solveLeaves B A lam β) θ (24 + (k : ℕ)) =
      B.scale ^ 2 * (lam * laurentEval (decide (k = 0)) (2 * L) (massRow B k β) θ) +
        B.scale ^ 2 * (B.firstColumn.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  fin_cases k
  · change laurentCos (2 * L)
        (B.scale ^ 2 • (lam • massRow B 0 β + pressureGradientRow B 0 β)) θ =
      B.scale ^ 2 * (lam * laurentCos (2 * L) (massRow B 0 β) θ) +
        B.scale ^ 2 * (B.firstColumn.pressureGradientTrig 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ
    rw [Determinant.laurentCos_smul', laurentCos_add, Determinant.laurentCos_smul',
      laurentCos_pressureGradientRow_zero, FiniteRank.OddCoefficients.pressureGradientTrig,
      CompactifiedTrig.eval_pressureGradient_zero _ _ _ _ (by omega) (by omega),
      Eigenpair.CandidateCoefficients.firstColumn_scale]
    ring
  · change laurentSin (2 * L)
        (B.scale ^ 2 • (lam • massRow B 1 β + pressureGradientRow B 1 β)) θ =
      B.scale ^ 2 * (lam * laurentSin (2 * L) (massRow B 1 β) θ) +
        B.scale ^ 2 * (B.firstColumn.pressureGradientTrig 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ
    rw [Determinant.laurentSin_smul', laurentSin_add, Determinant.laurentSin_smul',
      laurentSin_pressureGradientRow_one, FiniteRank.OddCoefficients.pressureGradientTrig,
      CompactifiedTrig.eval_pressureGradient_one _ _ _ _ (by omega) (by omega),
      Eigenpair.CandidateCoefficients.firstColumn_scale]
    ring
  · change laurentSin (2 * L)
        (B.scale ^ 2 • (lam • massRow B 2 β + pressureGradientRow B 2 β)) θ =
      B.scale ^ 2 * (lam * laurentSin (2 * L) (massRow B 2 β) θ) +
        B.scale ^ 2 * (B.firstColumn.pressureGradientTrig 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ
    rw [Determinant.laurentSin_smul', laurentSin_add, Determinant.laurentSin_smul',
      laurentSin_pressureGradientRow_two, FiniteRank.OddCoefficients.pressureGradientTrig,
      CompactifiedTrig.eval_pressureGradient_two]
    ring

/-- **The leaves `30, 31, 26` of the eigenvalue term alone**: the value of the series of the
leaf `massLeafIndex k` is `B.scale ^ 2` times `lam` times the series of the row of the weighted
velocity of the component `k`. The azimuthal pressure gradient is zero. -/
theorem solveLeafValue_massLeafIndex (lam : ℝ) (k : Fin 3) (β θ : ℝ) :
    solveLeafValue L K (solveLeaves B A lam β) θ (massLeafIndex k) =
      B.scale ^ 2 * (lam * laurentEval (decide (k = 0)) (2 * L) (massRow B k β) θ) := by
  fin_cases k
  · change laurentCos (2 * L) (B.scale ^ 2 • (lam • massRow B 0 β)) θ =
      B.scale ^ 2 * (lam * laurentCos (2 * L) (massRow B 0 β) θ)
    rw [Determinant.laurentCos_smul', Determinant.laurentCos_smul']
  · change laurentSin (2 * L) (B.scale ^ 2 • (lam • massRow B 1 β)) θ =
      B.scale ^ 2 * (lam * laurentSin (2 * L) (massRow B 1 β) θ)
    rw [Determinant.laurentSin_smul', Determinant.laurentSin_smul']
  · change laurentSin (2 * L)
        (B.scale ^ 2 • (lam • massRow B 2 β + pressureGradientRow B 2 β)) θ =
      B.scale ^ 2 * (lam * laurentSin (2 * L) (massRow B 2 β) θ)
    rw [Determinant.laurentSin_smul', laurentSin_add, Determinant.laurentSin_smul',
      laurentSin_pressureGradientRow_two, add_zero]

/-! ### The three polynomials at the exact leaves -/

/-- **The polynomial of the adjoint residual at the exact leaves.** For every stored odd field
`B`, every profile `A`, every `lam`, every component `k`, every `(β, θ)` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`: `adjointValue k` at the values of the series of the
leaves `solveLeaves B A lam β` is `B.scale ^ 2` times the value at `(β, θ)` of the table
`B.adjointResidualTrig A (lam + 1 / 2) k` of the weighted adjoint residual
`L_A^* v - (lam + 1/2) v`. The scale is any real number. The table is the residual table at
`lam` with the pressure gradient put back plus four tables of first order; the residual table
is `exprValue_residualLeaves`, the tables of first order are
`LeafTableValues.adjointValue_eq_transport`, `exprValue_eq_transport` and `drift_eq`, and the
pressure gradient is the difference of the leaves `24 + k` and `massLeafIndex k`. -/
theorem adjointValue_solveLeaves (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) (β θ : ℝ) :
    adjointValue k (solveLeafValue L K (solveLeaves B A lam β) θ) B.scale β =
      B.scale ^ 2 * (B.adjointResidualTrig A (lam + 1 / 2) k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hu := leafTableValues_solveLeaves B A lam β θ
  have hraw := (exprValue_solveLeafValue B A lam β θ B.scale k).trans
    (exprValue_residualLeaves B A lam h₁ h₂ k β θ)
  have hconv := hu.exprValue_eq_transport B.scale (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hadj := hu.adjointValue_eq_transport B.scale (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hD := hu.drift_eq (Nβ := Nβ) (Nθ := Nθ) (by omega) (by omega) k
  have hpg := solveLeafValue_subtracted B A lam h₁ h₂ k β θ
  have hms := solveLeafValue_massLeafIndex B A lam k β θ
  simp only [Eigenpair.CandidateCoefficients.adjointResidualTrig, eval_add, eval_sub,
    eval_smul, Algebra.algebraMap_self, RingHom.id_apply, add_sub_cancel_right]
  linear_combination hadj + hraw - hconv + hpg - hms + 2 * B.scale ^ 2 * hD

/-- **The polynomial of the Stokes residual at the exact leaves.** For every stored odd field
`B`, every profile `A`, every `lam`, every component `k`, every `(β, θ)` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`: `stokesValue k` at the values of the series of the
leaves `solveLeaves B A lam β` is `B.scale ^ 2` times the value at `(β, θ)` of the table
`B.stokesResidualTrig A lam k` of the weighted Stokes residual `Δv - ∇q - lam v`. The scale is
any real number. The table is minus the residual table at `-lam` plus tables of first order;
the two transports cancel against the products of the residual at `-lam`, and the eigenvalue
terms at `lam` and `-lam` cancel. -/
theorem stokesValue_solveLeaves (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) (β θ : ℝ) :
    stokesValue k (solveLeafValue L K (solveLeaves B A lam β) θ) B.scale β =
      B.scale ^ 2 * (B.stokesResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hu := leafTableValues_solveLeaves B A lam β θ
  have hm := leafTableValues_solveLeaves B A (-lam) β θ
  have hraw := (exprValue_solveLeafValue B A (-lam) β θ B.scale k).trans
    (exprValue_residualLeaves B A (-lam) h₁ h₂ k β θ)
  have hconv := hm.exprValue_eq_transport B.scale (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hD := hu.drift_eq (Nβ := Nβ) (Nθ := Nθ) (by omega) (by omega) k
  have h0 := solveLeafValue_fieldOnly_congr B A (-lam) lam β θ k
  have hp := solveLeafValue_subtracted B A lam h₁ h₂ k β θ
  have hq := solveLeafValue_subtracted B A (-lam) h₁ h₂ k β θ
  simp only [Eigenpair.CandidateCoefficients.stokesResidualTrig, eval_add, eval_sub, eval_neg,
    eval_smul, Algebra.algebraMap_self, RingHom.id_apply]
  unfold stokesValue
  linear_combination h0 - hp - hq - B.scale ^ 2 * hD + hconv - hraw

/-- **The polynomial of the Laplacian at the exact leaves.** For every stored odd field `B`,
every profile `A`, every `lam`, every component `k`, every `(β, θ)` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`: `laplaceValue k` at the values of the series of the
leaves `solveLeaves B A lam β` is `B.scale ^ 2` times the value at `(β, θ)` of the table
`B.laplacianTrig A k` of the weighted Laplacian `Δv`. The scale is any real number, and the
number `lam` of the leaves does not matter: the expression reads no leaf with it. The table is
minus the residual table at `0` plus tables of first order. -/
theorem laplaceValue_solveLeaves (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) (β θ : ℝ) :
    laplaceValue k (solveLeafValue L K (solveLeaves B A lam β) θ) B.scale β =
      B.scale ^ 2 * (B.laplacianTrig A k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hu := leafTableValues_solveLeaves B A lam β θ
  have hm := leafTableValues_solveLeaves B A 0 β θ
  have hraw := (exprValue_solveLeafValue B A 0 β θ B.scale k).trans
    (exprValue_residualLeaves B A 0 h₁ h₂ k β θ)
  have hconv := hm.exprValue_eq_transport B.scale (Nβ := Nβ) (Nθ := Nθ) h₁ h₂ k
  have hD := hu.drift_eq (Nβ := Nβ) (Nθ := Nθ) (by omega) (by omega) k
  have h0 := solveLeafValue_fieldOnly_congr B A 0 lam β θ k
  have hp := solveLeafValue_subtracted B A 0 h₁ h₂ k β θ
  simp only [Eigenpair.CandidateCoefficients.laplacianTrig, eval_add, eval_sub, eval_neg]
  unfold laplaceValue
  linear_combination h0 - hp - B.scale ^ 2 * hD + hconv - hraw

/-! ### The rows -/

/-- **The entries of a derived expression are the Laurent row of a table with their values.**
Let `e` be an expression derived, at leaves `ρ` with any lengths, windows and kinds, as a
series on the window `T` of the kind of the component `k`: a cosine series for `k = 0`, a sine
series otherwise. Let `ζ` be any scalars and let the three tables `p` have the parities in `θ`
about `0` of a velocity. If the series of the entries of `e` is `a` times the value of the
table `p k` at `β` for every `θ`, then every entry below the slot `2T + 1` is `a` times the
entry of `velocityLaurentRow p β T k`. No bound relates the window and the degree `Nθ`. This is
`eq_mul_velocityLaurentRow_of_laurentEval` for the row of the entries, whose shape is
`RowExpr.IsSeries.laurentShape_coeff`. -/
theorem coeff_eq_mul_velocityLaurentRow_of_isSeries {n w : ℕ → ℕ} {c : ℕ → Bool}
    {ρ : ℕ → ℕ → ℝ} {e : RowExpr ℕ ℕ} {T : ℕ} {k : Fin 3}
    (he : RowExpr.IsSeries n w c ρ e (decide (k = 0)) T) (ζ : ℕ → ℝ)
    {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k))
    {β a : ℝ}
    (hval : ∀ θ, laurentEval (decide (k = 0)) T (RowExpr.coeff n ρ ζ e) θ =
      a * (p k).eval β θ)
    {q : ℕ} (hq : q < 2 * T + 1) :
    RowExpr.coeff n ρ ζ e q = a * velocityLaurentRow p β T k q :=
  eq_mul_velocityLaurentRow_of_laurentEval hp k (he.laurentShape_coeff ζ) hval hq

/-- `coeff_velExprOf_eq_mul_velocityLaurentRow` is
`coeff_eq_mul_velocityLaurentRow_of_isSeries` for the three expressions of the residual
program. -/
example : type_of% @coeff_velExprOf_eq_mul_velocityLaurentRow := by
  intro L K Nβ Nθ ρ hρ ζ p hp β c k hval q hq
  exact coeff_eq_mul_velocityLaurentRow_of_isSeries (hρ.isSeries_velExprOf k) ζ hp hval hq

/-! ### A family of expressions with its tables -/

/-- **A family of three row expressions computes `B.scale ^ 2` times three tables of the
stored odd field `B`**, at the profile `A` and the number `lam`. For row expressions `e k`,
`k < 3`, over the 32 leaves and the nine scalars, and tables `p k` of the degrees `(Nβ, Nθ)`:

* at leaves with their shapes, `e k` is derived as a series on the window `2L + 2K + 1`, a
  cosine series for the radial component `k = 0` and a sine series for the other two;
* the tables have the parities in `θ` about `0` of a velocity;
* at the exact leaves `solveLeaves B A lam β` and the exact scalars `solveScalars B.scale β`,
  the series of the entries of `e k` has at every `θ` the value `B.scale ^ 2` times the value
  of `p k` at `(β, θ)`.

These are the facts about a family that its entries (`SolveRowTables.coeff_eq`), the rows of
the program (`RowKernel.solveRowsNear`) and the budgets of its tables
(`SolveRowTables.hasFrequencyBudget_eval`) use. The adjoint residual at `lam + 1/2`, the
Stokes residual and the Laplacian are three families with this record. -/
structure SolveRowTables (lam : ℝ) (e : ℕ → RowExpr ℕ ℕ) (p : Fin 3 → TrigPoly2 Nβ Nθ ℝ) :
    Prop where
  /-- At leaves with their shapes the expression of the component `k` is a series on the
  window `2L + 2K + 1`: a cosine series for `k = 0`, a sine series for `k = 1, 2`. -/
  isSeries : ∀ {ρ : ℕ → ℕ → ℝ}, SolveLeafShapes L K ρ → ∀ k : Fin 3,
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) solveLeafIsCos ρ (e k) (decide (k = 0))
      (2 * L + 2 * K + 1)
  /-- The tables have the parities in `θ` about `0` of a velocity. -/
  parity : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k)
  /-- At the exact leaves and scalars the series of the entries of the expression of the
  component `k` has the value `B.scale ^ 2` times the value of the table `p k`. -/
  eval : ∀ (k : Fin 3) (β θ : ℝ), laurentEval (decide (k = 0)) (2 * L + 2 * K + 1)
    (RowExpr.coeff (opLeafLen L K) (solveLeaves B A lam β) (solveScalars B.scale β) (e k)) θ =
      B.scale ^ 2 * (p k).eval β θ

/-- **The entries of a family of expressions at the exact leaves are `B.scale ^ 2` times the
Laurent rows of its tables.** For a family `e` that computes the tables `p` of the stored odd
field `B` (`SolveRowTables`), every `β`, every component `k` and every slot
`q < 2 (2L + 2K + 1) + 1`: the entry `q` of `e k` at the leaves `solveLeaves B A lam β` and the
scalars `solveScalars B.scale β` is `B.scale ^ 2` times the entry `q` of the Laurent row on the
window `2L + 2K + 1` of the table `p k` at `β`. It is
`coeff_eq_mul_velocityLaurentRow_of_isSeries` at the three facts of the record. -/
theorem SolveRowTables.coeff_eq {B : Eigenpair.CandidateCoefficients M L}
    {A : SpectralProfile.CandidateCoefficients N K} {lam : ℝ} {e : ℕ → RowExpr ℕ ℕ}
    {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (h : SolveRowTables B A lam e p) (β : ℝ) (k : Fin 3)
    {q : ℕ} (hq : q < 2 * (2 * L + 2 * K + 1) + 1) :
    RowExpr.coeff (opLeafLen L K) (solveLeaves B A lam β) (solveScalars B.scale β) (e k) q =
      B.scale ^ 2 * velocityLaurentRow p β (2 * L + 2 * K + 1) k q :=
  coeff_eq_mul_velocityLaurentRow_of_isSeries
    (h.isSeries (solveLeafShapes_solveLeaves B A lam β) k) (solveScalars B.scale β) h.parity
    (fun θ ↦ h.eval k β θ) hq

/-- **The expressions of the adjoint residual compute its tables at `lam + 1/2`.** For every
stored odd field `B`, every profile `A`, every number `lam` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`: the family `adjointExprOf K` has the record
`SolveRowTables` with the tables `B.adjointResidualTrig A (lam + 1 / 2)` of the weighted
adjoint residual `L_A^* v - (lam + 1/2) v`. The number of the tables is `lam + 1/2`: the leaves
hold the eigenvalue term with `lam`, and the drift of the adjoint adds `v / 2`. Nothing is
assumed about the scale. The value of the series is `laurentEval_coeff_adjointExprOf` with
`adjointValue_solveLeaves`. -/
theorem solveRowTables_adjointExprOf (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) :
    SolveRowTables B A lam (adjointExprOf K)
      (fun k ↦ (B.adjointResidualTrig A (lam + 1 / 2) k : TrigPoly2 Nβ Nθ ℝ)) where
  isSeries h k := h.isSeries_adjointExprOf k
  parity k := B.adjointResidualTrig_parityAtθ_zero A h₁ h₂ (lam + 1 / 2) k
  eval k β θ :=
    (laurentEval_coeff_adjointExprOf (solveLeafShapes_solveLeaves B A lam β) B.scale β θ k).trans
      (adjointValue_solveLeaves B A lam h₁ h₂ k β θ)

/-- **The expressions of the Stokes residual compute its tables**: under the hypotheses of
`solveRowTables_adjointExprOf`, the family `stokesExprOf K` has the record `SolveRowTables`
with the tables `B.stokesResidualTrig A lam` of the weighted Stokes residual
`Δv - ∇q - lam v`. The value of the series is `laurentEval_coeff_stokesExprOf` with
`stokesValue_solveLeaves`. -/
theorem solveRowTables_stokesExprOf (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) :
    SolveRowTables B A lam (stokesExprOf K)
      (fun k ↦ (B.stokesResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) where
  isSeries h k := h.isSeries_stokesExprOf k
  parity k := B.stokesResidualTrig_parityAtθ_zero A h₁ h₂ lam k
  eval k β θ :=
    (laurentEval_coeff_stokesExprOf (solveLeafShapes_solveLeaves B A lam β) B.scale β θ k).trans
      (stokesValue_solveLeaves B A lam h₁ h₂ k β θ)

/-- **The expressions of the Laplacian compute its tables**: under the hypotheses of
`solveRowTables_adjointExprOf`, the family `laplaceExprOf K` has the record `SolveRowTables`
with the tables `B.laplacianTrig A` of the weighted Laplacian `Δv`, for every number `lam` of
the leaves: the expressions read no leaf that holds it. The value of the series is
`laurentEval_coeff_laplaceExprOf` with `laplaceValue_solveLeaves`. -/
theorem solveRowTables_laplaceExprOf (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) :
    SolveRowTables B A lam (laplaceExprOf K)
      (fun k ↦ (B.laplacianTrig A k : TrigPoly2 Nβ Nθ ℝ)) where
  isSeries h k := h.isSeries_laplaceExprOf k
  parity k := B.laplacianTrig_parityAtθ_zero A h₁ h₂ k
  eval k β θ :=
    (laurentEval_coeff_laplaceExprOf (solveLeafShapes_solveLeaves B A lam β) B.scale β θ k).trans
      (laplaceValue_solveLeaves B A lam h₁ h₂ k β θ)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
