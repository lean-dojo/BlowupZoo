/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVelFamily
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowExprSeries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The series of the three velocity row expressions at any leaves

## Motivation

The row program of a residual evaluates three row expressions, `velExpr0`, `velExpr1` and
`velExpr2`, at 27 leaves that are coefficient rows of trigonometric series in `θ`. To compare
its rows with the rows of a table one needs the function of `θ` that the entries of each
expression stand for. What is the value at `θ` of the series of these entries, for any leaves,
in terms of the values of the series of the leaves?

## The idea

Every leaf is the row of a cosine series or of a sine series (`leafIsCos`) on a window
(`leafWindow`): `2L` for the series of the field and the rows that the expressions subtract,
`2K` for the series of the profile, `1` for the row of `2 cos θ`. The expressions widen leaves,
multiply two or three of them and add the results, so each of them is derived by the rules of
`RowExpr.IsSeries`: the radial expression as a cosine series, the polar and the azimuthal one
as sine series, all on the window `2L + 2K + 1`. The general statement about derived
expressions then gives the shape of the entries and the value of their series: the expression
evaluated at the numbers `u i`, the values at `θ` of the series of the leaves, with the sign
`-1` at every product of two sine series. Written out, the values are the polynomials
`exprValue0`, `exprValue1`, `exprValue2` in the 27 numbers `u i`, the scale `s`, `sin β` and
`cos β`. Four products of the radial expression are products of two sine series; together with
the scalar `-1` of the expression this gives their signs.

## Main results

All for every `L`, `K`, all leaves with the shapes `LeafShapes`, all `s`, `β`, `θ` (scope:
all).

* `leafIsCos`, `leafWindow`, `leafValue`, `LeafShapes`: the kinds and the windows of the 27
  leaves, the values of their series, and the shapes that the statements assume.
* `exprValue0`, `exprValue1`, `exprValue2`, `exprValue`: the three polynomials.
* `LeafShapes.isSeries_velExpr0`, `LeafShapes.isSeries_velExpr1`,
  `LeafShapes.isSeries_velExpr2`, `LeafShapes.isSeries_velExprOf`: the three expressions are
  derived series on the window `2L + 2K + 1`.
* `laurentEval_coeff_velExprOf`: at the scalars `opScalars s β` the series of the entries of
  the expression of the component `k` at `θ` is the polynomial `exprValue` at the values
  `leafValue L K ρ θ`.
* `laurentShape_coeff_velExprOf` (all scalars): the entries of the radial expression are a
  symmetric row, those of the other two antisymmetric rows.

## Relations

`RowExpr.IsSeries`, `RowExpr.IsSeries.laurentEval_coeff`, `RowExpr.IsSeries.laurentShape_coeff`,
`RowExpr.seriesValue` (`Exact/OddPrograms/RowExprSeries.lean`); `velExpr0`, `velExpr1`,
`velExpr2`, `prodE`, `prodCosE`, `widenE`, `opLeafLen` (`Exact/InverseResidual/OperatorExprs.lean`);
`opScalars`, `four_mul_add_one` (`Exact/InverseResidual/OperatorRowsNear.lean`); `velExprOf`
(`Exact/InverseResidual/OperatorVelFamily.lean`). Level 8 assembles the same products for its
own rows in `Determinant.eval_velocityResidualTrig_zero` and its two companions
(`Determinant/ResidualLaurent.lean`). The even family's `coeff_velExpr0` and its two companions
(`Exact/InverseResidual/OperatorRowsNear.lean`) compare the entries at their own leaves with
level 8's rows, entry by entry; they are not consequences of the values here, which determine
the entries only together with the uniqueness of the coefficients of a series. The exact leaves
of a stored odd field are `residualLeaves` (`Exact/OddPrograms/ExactLeaves.lean`).

## What stays open

Which numbers the values `leafValue` are for the leaves of a given field, and that the
polynomial is then the value of a table, is not stated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (LaurentShape)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (opLeafLen opScalars prodE prodCosE
  widenE velExpr0 velExpr1 velExpr2 velExprOf four_mul_add_one)

/-! ### The kinds, the windows and the shapes of the leaves -/

/-- Whether the leaf `i` of the row expressions is the row of a cosine series (`true`) or of a
sine series (`false`). Cosine rows: the radial field-only part and the radial subtracted row
(`0`, `24`), the radial tables and weighted derivatives of the field and of the profile (`3`,
`6`, `13`, `16`), the derivatives in `θ` of the polar and of the azimuthal tables (`10`, `11`,
`20`, `21`), the two swirl quotients (`12`, `22`) and the row of `2 cos θ` (`23`). Sine rows:
the other 14 leaves. Past the leaf `26` the value is not used. -/
def leafIsCos : ℕ → Bool
  | 0 | 3 | 6 | 10 | 11 | 12 | 13 | 16 | 20 | 21 | 22 | 23 | 24 => true
  | 1 | 2 | 4 | 5 | 7 | 8 | 9 | 14 | 15 | 17 | 18 | 19 | 25 | 26 => false
  | _ => true

/-- The window of the leaf `i` for a field with `L` and a profile with `K` angular columns:
`2K` for the series of the profile (`13 ≤ i ≤ 22`), `1` for the row of `2 cos θ` (`i = 23`),
`2L` for the others. The leaf has `2 * leafWindow L K i + 1` slots
(`opLeafLen_eq_leafWindow`). -/
def leafWindow (L K : ℕ) : ℕ → ℕ
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 => 2 * K
  | 23 => 1
  | _ => 2 * L

/-- The value at `θ` of the series of the leaf `i`: the cosine or the sine series, as
`leafIsCos i` says, of the row `ρ i` on the window `leafWindow L K i`. -/
def leafValue (L K : ℕ) (ρ : ℕ → ℕ → ℝ) (θ : ℝ) (i : ℕ) : ℝ :=
  laurentEval (leafIsCos i) (leafWindow L K i) (ρ i) θ

/-- **The shapes of the 27 leaves** of the row expressions, for a field with `L` and a profile
with `K` angular columns: every cosine row is symmetric on its window and every sine row
antisymmetric. One field for each leaf. -/
structure LeafShapes (L K : ℕ) (ρ : ℕ → ℕ → ℝ) : Prop where
  /-- The radial field-only part is a cosine row on the window `2L`. -/
  leaf0 : IsLaurentSymm (2 * L) (ρ 0)
  /-- The polar field-only part is a sine row on the window `2L`. -/
  leaf1 : IsLaurentAnti (2 * L) (ρ 1)
  /-- The azimuthal field-only part is a sine row on the window `2L`. -/
  leaf2 : IsLaurentAnti (2 * L) (ρ 2)
  /-- The radial table of the field is a cosine row on the window `2L`. -/
  leaf3 : IsLaurentSymm (2 * L) (ρ 3)
  /-- The polar table of the field is a sine row on the window `2L`. -/
  leaf4 : IsLaurentAnti (2 * L) (ρ 4)
  /-- The azimuthal table of the field is a sine row on the window `2L`. -/
  leaf5 : IsLaurentAnti (2 * L) (ρ 5)
  /-- The radial weighted derivative of the field is a cosine row on the window `2L`. -/
  leaf6 : IsLaurentSymm (2 * L) (ρ 6)
  /-- The polar weighted derivative of the field is a sine row on the window `2L`. -/
  leaf7 : IsLaurentAnti (2 * L) (ρ 7)
  /-- The azimuthal weighted derivative of the field is a sine row on the window `2L`. -/
  leaf8 : IsLaurentAnti (2 * L) (ρ 8)
  /-- The derivative in `θ` of the radial table of the field is a sine row on the window
  `2L`. -/
  leaf9 : IsLaurentAnti (2 * L) (ρ 9)
  /-- The derivative in `θ` of the polar table of the field is a cosine row on the window
  `2L`. -/
  leaf10 : IsLaurentSymm (2 * L) (ρ 10)
  /-- The derivative in `θ` of the azimuthal table of the field is a cosine row on the window
  `2L`. -/
  leaf11 : IsLaurentSymm (2 * L) (ρ 11)
  /-- The swirl quotient of the field is a cosine row on the window `2L`. -/
  leaf12 : IsLaurentSymm (2 * L) (ρ 12)
  /-- The radial table of the profile is a cosine row on the window `2K`. -/
  leaf13 : IsLaurentSymm (2 * K) (ρ 13)
  /-- The polar table of the profile is a sine row on the window `2K`. -/
  leaf14 : IsLaurentAnti (2 * K) (ρ 14)
  /-- The azimuthal table of the profile is a sine row on the window `2K`. -/
  leaf15 : IsLaurentAnti (2 * K) (ρ 15)
  /-- The radial weighted derivative of the profile is a cosine row on the window `2K`. -/
  leaf16 : IsLaurentSymm (2 * K) (ρ 16)
  /-- The polar weighted derivative of the profile is a sine row on the window `2K`. -/
  leaf17 : IsLaurentAnti (2 * K) (ρ 17)
  /-- The azimuthal weighted derivative of the profile is a sine row on the window `2K`. -/
  leaf18 : IsLaurentAnti (2 * K) (ρ 18)
  /-- The derivative in `θ` of the radial table of the profile is a sine row on the window
  `2K`. -/
  leaf19 : IsLaurentAnti (2 * K) (ρ 19)
  /-- The derivative in `θ` of the polar table of the profile is a cosine row on the window
  `2K`. -/
  leaf20 : IsLaurentSymm (2 * K) (ρ 20)
  /-- The derivative in `θ` of the azimuthal table of the profile is a cosine row on the
  window `2K`. -/
  leaf21 : IsLaurentSymm (2 * K) (ρ 21)
  /-- The swirl quotient of the profile is a cosine row on the window `2K`. -/
  leaf22 : IsLaurentSymm (2 * K) (ρ 22)
  /-- The row of `2 cos θ` is a cosine row on the window `1`. -/
  leaf23 : IsLaurentSymm 1 (ρ 23)
  /-- The radial row that the expression subtracts is a cosine row on the window `2L`. -/
  leaf24 : IsLaurentSymm (2 * L) (ρ 24)
  /-- The polar row that the expression subtracts is a sine row on the window `2L`. -/
  leaf25 : IsLaurentAnti (2 * L) (ρ 25)
  /-- The azimuthal row that the expression subtracts is a sine row on the window `2L`. -/
  leaf26 : IsLaurentAnti (2 * L) (ρ 26)

/-- For the 27 leaves the number of slots of the leaf `i` is that of its window:
`opLeafLen L K i = 2 * leafWindow L K i + 1`. -/
theorem opLeafLen_eq_leafWindow (L K : ℕ) {i : ℕ} (hi : i < 27) :
    opLeafLen L K i = 2 * leafWindow L K i + 1 := by
  -- 27 cases: `4 * L + 1 = 2 * (2 * L) + 1`, `4 * K + 1 = 2 * (2 * K) + 1` or `3 = 2 * 1 + 1`
  interval_cases i <;> first | exact four_mul_add_one L | exact four_mul_add_one K | rfl

variable {L K : ℕ} {ρ : ℕ → ℕ → ℝ}

/-- The shape of the leaf `i`, in one statement for the 27 leaves: the row `ρ i` has the shape
of the kind `leafIsCos i` on the window `leafWindow L K i`. -/
theorem LeafShapes.shape (h : LeafShapes L K ρ) {i : ℕ} (hi : i < 27) :
    LaurentShape (leafIsCos i) (leafWindow L K i) (ρ i) := by
  interval_cases i
  exacts [h.leaf0, h.leaf1, h.leaf2, h.leaf3, h.leaf4, h.leaf5, h.leaf6, h.leaf7, h.leaf8,
    h.leaf9, h.leaf10, h.leaf11, h.leaf12, h.leaf13, h.leaf14, h.leaf15, h.leaf16, h.leaf17,
    h.leaf18, h.leaf19, h.leaf20, h.leaf21, h.leaf22, h.leaf23, h.leaf24, h.leaf25, h.leaf26]

/-! ### The three building blocks as derived series -/

/-- Each of the 27 leaves is a series of its kind on its window. -/
theorem LeafShapes.isSeries_leaf (h : LeafShapes L K ρ) {i : ℕ} (hi : i < 27) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (.leaf i : RowExpr ℕ ℕ)
      (leafIsCos i) (leafWindow L K i) :=
  .leaf i (opLeafLen_eq_leafWindow L K hi) (h.shape hi)

/-- The block `widenE K f` of a leaf `f` on the window `2L` is a series of the kind of the
leaf on the window `2L + 2K + 1`. -/
theorem LeafShapes.isSeries_widenE (h : LeafShapes L K ρ) (f : ℕ) (b : Bool) (hf : f < 27)
    (hw : leafWindow L K f = 2 * L) (hb : leafIsCos f = b) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (widenE K f) b
      (2 * L + 2 * K + 1) :=
  ((h.isSeries_leaf hf).shift (2 * K + 1)).of_eq hb (by omega)

/-- The block `prodE f p` of a leaf `f` on the window `2L` and a leaf `p` on the window `2K`
is a series on the window `2L + 2K + 1`: a cosine series if the two leaves have one kind, a
sine series otherwise. -/
theorem LeafShapes.isSeries_prodE (h : LeafShapes L K ρ) (f p : ℕ) (b : Bool) (hf : f < 27)
    (hp : p < 27) (hwf : leafWindow L K f = 2 * L) (hwp : leafWindow L K p = 2 * K)
    (hb : (leafIsCos f == leafIsCos p) = b) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (prodE f p) b
      (2 * L + 2 * K + 1) :=
  (((h.isSeries_leaf hf).mul (h.isSeries_leaf hp) (opLeafLen_eq_leafWindow L K hf)
    (opLeafLen_eq_leafWindow L K hp)).shift 1).of_eq hb (by omega)

/-- The block `prodCosE f p` of a leaf `f` on the window `2L`, a leaf `p` on the window `2K`
and the leaf `23` is a series on the window `2L + 2K + 1`, of the kind of the product of the
three. -/
theorem LeafShapes.isSeries_prodCosE (h : LeafShapes L K ρ) (f p : ℕ) (b : Bool)
    (hf : f < 27) (hp : p < 27) (hwf : leafWindow L K f = 2 * L)
    (hwp : leafWindow L K p = 2 * K)
    (hb : (leafIsCos f == (leafIsCos p == leafIsCos 23)) = b) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (prodCosE f p) b
      (2 * L + 2 * K + 1) := by
  have h23 : (23 : ℕ) < 27 := by omega
  have e23 : leafWindow L K 23 = 1 := rfl
  have ep := opLeafLen_eq_leafWindow L K hp
  have e3 := opLeafLen_eq_leafWindow L K h23
  have hlen : RowExpr.len (opLeafLen L K) (.mul (.leaf p) (.leaf 23) : RowExpr ℕ ℕ) =
      2 * (leafWindow L K p + leafWindow L K 23) + 1 := by
    change opLeafLen L K p + opLeafLen L K 23 - 1 =
      2 * (leafWindow L K p + leafWindow L K 23) + 1
    omega
  exact ((h.isSeries_leaf hf).mul ((h.isSeries_leaf hp).mul (h.isSeries_leaf h23) ep e3)
    (opLeafLen_eq_leafWindow L K hf) hlen).of_eq hb (by omega)

/-! ### The three expressions as derived series -/

-- In the three derivations below every `rfl` is a closed computation of `leafWindow` or of
-- `leafIsCos` at numerals: `leafWindow L K 6 = 2 * L`, `(leafIsCos 6 == leafIsCos 13) = true`.

/-- **The radial expression is a cosine series on the window `2L + 2K + 1`**, at leaves with
their shapes: every term is a widened cosine row, a product of two cosine rows or a product of
two sine rows. -/
theorem LeafShapes.isSeries_velExpr0 (h : LeafShapes L K ρ) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (velExpr0 K) true
      (2 * L + 2 * K + 1) :=
  (((((((h.isSeries_widenE 0 true (by omega) rfl rfl).add
    ((h.isSeries_prodE 6 13 true (by omega) (by omega) rfl rfl rfl).smul 0)).add
    (((h.isSeries_prodE 9 14 true (by omega) (by omega) rfl rfl rfl).smul 1).smul 2)).add
    (((h.isSeries_prodE 4 14 true (by omega) (by omega) rfl rfl rfl).smul 1).smul 3)).add
    (((h.isSeries_prodE 5 15 true (by omega) (by omega) rfl rfl rfl).smul 1).smul 3)).add
    ((h.isSeries_prodE 3 16 true (by omega) (by omega) rfl rfl rfl).smul 0)).add
    (((h.isSeries_prodE 4 19 true (by omega) (by omega) rfl rfl rfl).smul 1).smul 2)).add
    ((h.isSeries_widenE 24 true (by omega) rfl rfl).smul 2)

/-- **The polar expression is a sine series on the window `2L + 2K + 1`**, at leaves with
their shapes: every term is a widened sine row or a product with one sine row. -/
theorem LeafShapes.isSeries_velExpr1 (h : LeafShapes L K ρ) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (velExpr1 K) false
      (2 * L + 2 * K + 1) :=
  (((((((((h.isSeries_widenE 1 false (by omega) rfl rfl).add
    ((h.isSeries_prodE 7 13 false (by omega) (by omega) rfl rfl rfl).smul 0)).add
    ((h.isSeries_prodE 10 14 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodE 3 14 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    (((h.isSeries_prodCosE 12 15 false (by omega) (by omega) rfl rfl rfl).smul 4).smul 2)).add
    ((h.isSeries_prodE 3 17 false (by omega) (by omega) rfl rfl rfl).smul 0)).add
    ((h.isSeries_prodE 4 20 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodE 4 13 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    (((h.isSeries_prodCosE 5 22 false (by omega) (by omega) rfl rfl rfl).smul 4).smul 2)).add
    ((h.isSeries_widenE 25 false (by omega) rfl rfl).smul 2)

/-- **The azimuthal expression is a sine series on the window `2L + 2K + 1`**, at leaves with
their shapes: every term is a widened sine row or a product with one sine row. -/
theorem LeafShapes.isSeries_velExpr2 (h : LeafShapes L K ρ) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (velExpr2 K) false
      (2 * L + 2 * K + 1) :=
  (((((((((h.isSeries_widenE 2 false (by omega) rfl rfl).add
    ((h.isSeries_prodE 8 13 false (by omega) (by omega) rfl rfl rfl).smul 0)).add
    ((h.isSeries_prodE 11 14 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodE 3 15 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodCosE 4 22 false (by omega) (by omega) rfl rfl rfl).smul 4)).add
    ((h.isSeries_prodE 3 18 false (by omega) (by omega) rfl rfl rfl).smul 0)).add
    ((h.isSeries_prodE 4 21 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodE 5 13 false (by omega) (by omega) rfl rfl rfl).smul 1)).add
    ((h.isSeries_prodCosE 12 14 false (by omega) (by omega) rfl rfl rfl).smul 4)).add
    ((h.isSeries_widenE 26 false (by omega) rfl rfl).smul 2)

/-- **The expression of the component `k` is a series on the window `2L + 2K + 1`**: a cosine
series for the radial component `k = 0`, a sine series for the polar and the azimuthal one. -/
theorem LeafShapes.isSeries_velExprOf (h : LeafShapes L K ρ) (k : Fin 3) :
    RowExpr.IsSeries (opLeafLen L K) (leafWindow L K) leafIsCos ρ (velExprOf K k)
      (decide (k = 0)) (2 * L + 2 * K + 1) := by
  fin_cases k
  · exact h.isSeries_velExpr0
  · exact h.isSeries_velExpr1
  · exact h.isSeries_velExpr2

/-! ### The three polynomials -/

/-- The value of the cosine series of the radial expression `velExpr0 K` from the values `u i`
of the series of the leaves, the scale `s` and `β`. The products `u 9 * u 14`, `u 4 * u 14`,
`u 5 * u 15` and `u 4 * u 19` are products of two sine series. -/
def exprValue0 (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  u 0 + s * Real.sin β * Real.cos β * (u 6 * u 13 + u 3 * u 16) +
    s * Real.cos β * (u 9 * u 14 - 2 * (u 4 * u 14) - 2 * (u 5 * u 15) + u 4 * u 19) - u 24

/-- The value of the sine series of the polar expression `velExpr1 K` from the values `u i` of
the series of the leaves, the scale `s` and `β`. -/
def exprValue1 (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  u 1 + s * Real.sin β * Real.cos β * (u 7 * u 13 + u 3 * u 17) +
    s * Real.cos β * (u 10 * u 14 + u 3 * u 14 + u 4 * u 20 + u 4 * u 13) -
    s * Real.cos β / 2 * (u 12 * (u 15 * u 23) + u 5 * (u 22 * u 23)) - u 25

/-- The value of the sine series of the azimuthal expression `velExpr2 K` from the values
`u i` of the series of the leaves, the scale `s` and `β`. -/
def exprValue2 (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  u 2 + s * Real.sin β * Real.cos β * (u 8 * u 13 + u 3 * u 18) +
    s * Real.cos β * (u 11 * u 14 + u 3 * u 15 + u 4 * u 21 + u 5 * u 13) +
    s * Real.cos β / 2 * (u 4 * (u 22 * u 23) + u 12 * (u 14 * u 23)) - u 26

/-- The value of the series of the expression of the component `k`: `exprValue0` for the
radial component, `exprValue1` for the polar one, `exprValue2` for the azimuthal one. -/
def exprValue (k : Fin 3) (u : ℕ → ℝ) (s β : ℝ) : ℝ :=
  if k = 0 then exprValue0 u s β else if k = 1 then exprValue1 u s β else exprValue2 u s β

-- In the three lemmas below each `change` states what `RowExpr.seriesValue` computes, term by
-- term in the order of the expression, with `laurentSign` evaluated (`-1` for two sine rows,
-- `1` otherwise) and the scalars `opScalars s β` written out.

/-- The radial expression evaluated at numbers `u i` in the place of the leaves, with the sign
`-1` at its four products of two sine series, is `exprValue0` (all `u`, `s`, `β`). -/
theorem seriesValue_velExpr0 (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue leafIsCos u (opScalars s β) (velExpr0 K) = exprValue0 u s β := by
  change u 0 + s * Real.sin β * Real.cos β * (1 * (u 6 * u 13)) +
      -1 * (s * Real.cos β * (-1 * (u 9 * u 14))) +
      2 * (s * Real.cos β * (-1 * (u 4 * u 14))) +
      2 * (s * Real.cos β * (-1 * (u 5 * u 15))) +
      s * Real.sin β * Real.cos β * (1 * (u 3 * u 16)) +
      -1 * (s * Real.cos β * (-1 * (u 4 * u 19))) +
      -1 * u 24 = exprValue0 u s β
  unfold exprValue0
  ring

/-- The polar expression evaluated at numbers `u i` in the place of the leaves is
`exprValue1` (all `u`, `s`, `β`). No product of it has two sine factors. -/
theorem seriesValue_velExpr1 (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue leafIsCos u (opScalars s β) (velExpr1 K) = exprValue1 u s β := by
  change u 1 + s * Real.sin β * Real.cos β * (1 * (u 7 * u 13)) +
      s * Real.cos β * (1 * (u 10 * u 14)) +
      s * Real.cos β * (1 * (u 3 * u 14)) +
      -1 * (s * Real.cos β / 2 * (1 * (u 12 * (1 * (u 15 * u 23))))) +
      s * Real.sin β * Real.cos β * (1 * (u 3 * u 17)) +
      s * Real.cos β * (1 * (u 4 * u 20)) +
      s * Real.cos β * (1 * (u 4 * u 13)) +
      -1 * (s * Real.cos β / 2 * (1 * (u 5 * (1 * (u 22 * u 23))))) +
      -1 * u 25 = exprValue1 u s β
  unfold exprValue1
  ring

/-- The azimuthal expression evaluated at numbers `u i` in the place of the leaves is
`exprValue2` (all `u`, `s`, `β`). No product of it has two sine factors. -/
theorem seriesValue_velExpr2 (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) :
    RowExpr.seriesValue leafIsCos u (opScalars s β) (velExpr2 K) = exprValue2 u s β := by
  change u 2 + s * Real.sin β * Real.cos β * (1 * (u 8 * u 13)) +
      s * Real.cos β * (1 * (u 11 * u 14)) +
      s * Real.cos β * (1 * (u 3 * u 15)) +
      s * Real.cos β / 2 * (1 * (u 4 * (1 * (u 22 * u 23)))) +
      s * Real.sin β * Real.cos β * (1 * (u 3 * u 18)) +
      s * Real.cos β * (1 * (u 4 * u 21)) +
      s * Real.cos β * (1 * (u 5 * u 13)) +
      s * Real.cos β / 2 * (1 * (u 12 * (1 * (u 14 * u 23)))) +
      -1 * u 26 = exprValue2 u s β
  unfold exprValue2
  ring

/-- The expression of the component `k` evaluated at numbers `u i` in the place of the leaves
is `exprValue k` (all `u`, `s`, `β`, `k`). -/
theorem seriesValue_velExprOf (K : ℕ) (u : ℕ → ℝ) (s β : ℝ) (k : Fin 3) :
    RowExpr.seriesValue leafIsCos u (opScalars s β) (velExprOf K k) = exprValue k u s β := by
  fin_cases k
  · exact seriesValue_velExpr0 K u s β
  · exact seriesValue_velExpr1 K u s β
  · exact seriesValue_velExpr2 K u s β

/-! ### The values of the three series -/

/-- **The value of the expression of the component `k`**: the series of the entries of
`velExprOf K k` at the scalars `opScalars s β`, a cosine series for `k = 0` and a sine series
for `k = 1, 2`, has at `θ` the value `exprValue k` of the values of the series of the leaves
(all leaves with their shapes, all `s`, `β`, `θ`, `k`). -/
theorem laurentEval_coeff_velExprOf (h : LeafShapes L K ρ) (s β θ : ℝ) (k : Fin 3) :
    laurentEval (decide (k = 0)) (2 * L + 2 * K + 1)
        (RowExpr.coeff (opLeafLen L K) ρ (opScalars s β) (velExprOf K k)) θ =
      exprValue k (leafValue L K ρ θ) s β :=
  ((h.isSeries_velExprOf k).laurentEval_coeff (opScalars s β) θ).trans
    (seriesValue_velExprOf K (leafValue L K ρ θ) s β k)

/-! ### The shapes of the three rows of entries -/

/-- **The shape of the entries of the expression of the component `k`**, at leaves with their
shapes and for all scalars: symmetric on the window `2L + 2K + 1` for the radial component,
antisymmetric for the polar and the azimuthal one. -/
theorem laurentShape_coeff_velExprOf (h : LeafShapes L K ρ) (ζ : ℕ → ℝ) (k : Fin 3) :
    LaurentShape (decide (k = 0)) (2 * L + 2 * K + 1)
      (RowExpr.coeff (opLeafLen L K) ρ ζ (velExprOf K k)) :=
  (h.isSeries_velExprOf k).laurentShape_coeff ζ

end NavierStokes.Nonuniqueness.Exact.OddPrograms
