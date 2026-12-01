/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.RowExpr

/-!
# The velocity rows of the operator of an even field less a table, as row expressions

## Motivation

The bound (4.77) of arXiv:2509.25116v3 (p. 43) needs, at every row `β` of the mesh, the three
rows of coefficients in `θ` of the velocity tables of `L_Ū φ_j` less a stored table. Level 8
writes them as sums of products of a series of the field and a series of the profile
(`EvenResidual.evResidualRow0`, `evResidualRow1`, `evResidualRow2`). In which form does one
object serve the kernel program, the meaning of its integers and the error bound at once?

## The idea

Each row, times `s² = 22²`, is a row expression (`CAS.Numerics.RowExpr`) over 27 leaves and 5
scalars. The leaves are the series of the field on the window `2L` (`4L + 1` slots), the series
of the profile on the window `2K` (`4K + 1` slots), the row `2 cos θ` (3 slots) and the rows of
the table. The scalars are `s sin β cos β`, `s cos β`, `-1`, `2` and `s cos β / 2`. A product of
a field series and a profile series is `prodE` (level 8's `prodRow`: the convolution moved up by
one slot), a product with `cos θ` times a profile series is `prodCosE` (level 8's `prodCosRow`
of `profCos` or `profCosQ`), and a field row on the window of the result is `widenE` (level 8's
`widenRow`).

The leaves, by index:

* `0, 1, 2`: `s²` times the field-only parts `evFieldF B k β`;
* `3, 4, 5`: the tables `evFieldU B k β`; `6, 7, 8`: the weighted derivatives `evFieldW B k β`;
  `9, 10, 11`: the `θ` derivatives `evFieldDθ B k β`; `12`: the quotient `evFieldQ B β`;
* `13, 14, 15`: `profU A k β`; `16, 17, 18`: `profW A k β`; `19, 20, 21`: `profDθ A k β`;
  `22`: `profQ A β`;
* `23`: twice level 8's `cosRow`, the row `(1, 0, 1)`;
* `24, 25, 26`: `s²` times the rows of the three components of the table.

## Main results

Definitions only (scope: all `L`, `K`).

* `opLeafLen L K`: the number of slots of each leaf.
* `prodE`, `prodCosE`, `widenE`: the three building blocks.
* `velExpr0 K`, `velExpr1 K`, `velExpr2 K`: `s²` times the three velocity rows less the table.

## Relations

`CAS.Numerics.RowExpr` with `pack_eq_zPack`, `cast_coeff`, `abs_coeff_sub_le`
(`Upstream/SymLean/Numerics/RowExpr.lean`). The exact rows are level 8's
`EvenResidual.evResidualRow0`, `evResidualRow1`, `evResidualRow2`
(`NavierStokes/Nonuniqueness/EvenResidual/ResidualLaurent.lean`), general in the profile and in
the field; that the entries of these expressions at the exact leaves are `s²` times those rows
less the table is proved in `Exact/InverseResidual/OperatorRowsNear.lean`. The kernel program
evaluates `RowExpr.pack` of the same expressions (`Exact/InverseResidual/OperatorRowPrograms.lean`).

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics

/-- The number of slots of the leaf `i` for a field with `L` and a profile with `K` angular
columns: `4L + 1` for the field series (`i ≤ 12`) and the table rows (`24 ≤ i`), `4K + 1` for
the profile series (`13 ≤ i ≤ 22`), `3` for the row of `2 cos θ` (`i = 23`). -/
def opLeafLen (L K i : ℕ) : ℕ :=
  cond (Nat.ble i 12) (4 * L + 1) (cond (Nat.ble i 22) (4 * K + 1) (cond (Nat.beq i 23) 3
    (4 * L + 1)))

/-- The product of the field series `f` and the profile series `p` on the window
`2L + 2K + 1`: level 8's `prodRow`. -/
def prodE (f p : ℕ) : RowExpr ℕ ℕ := .shift 1 (.mul (.leaf f) (.leaf p))

/-- The product of the field series `f` and `2 cos θ` times the profile series `p`: twice level
8's `prodCosRow` of `f` and `profCos` or `profCosQ`. -/
def prodCosE (f p : ℕ) : RowExpr ℕ ℕ := .mul (.leaf f) (.mul (.leaf p) (.leaf 23))

/-- The field row `f` on the window `2L + 2K + 1`: level 8's `widenRow`. -/
def widenE (K f : ℕ) : RowExpr ℕ ℕ := .shift (2 * K + 1) (.leaf f)

/-- `s²` times the radial velocity row less the table: with the scalars `0` (`s sin β cos β`),
`1` (`s cos β`), `2` (`-1`), `3` (`2`),
`F₀ + c₀ W₀ U₀ᵖ - c₁ D₀ U₁ᵖ + 2 c₁ U₁ U₁ᵖ + 2 c₁ U₂ U₂ᵖ + c₀ U₀ W₀ᵖ - c₁ U₁ D₀ᵖ - T₀`. -/
def velExpr0 (K : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.add (.add (.add (.add (.add (widenE K 0)
    (.smul 0 (prodE 6 13)))
    (.smul 2 (.smul 1 (prodE 9 14))))
    (.smul 3 (.smul 1 (prodE 4 14))))
    (.smul 3 (.smul 1 (prodE 5 15))))
    (.smul 0 (prodE 3 16)))
    (.smul 2 (.smul 1 (prodE 4 19))))
    (.smul 2 (widenE K 24))

/-- `s²` times the polar velocity row less the table: with the scalar `4` (`s cos β / 2`) on the
products with `2 cos θ`,
`F₁ + c₀ W₁ U₀ᵖ + c₁ D₁ U₁ᵖ + c₁ U₀ U₁ᵖ - c₄ Q (2 cos θ U₂ᵖ) + c₀ U₀ W₁ᵖ + c₁ U₁ D₁ᵖ + c₁ U₁ U₀ᵖ
- c₄ U₂ (2 cos θ Qᵖ) - T₁`. -/
def velExpr1 (K : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (widenE K 1)
    (.smul 0 (prodE 7 13)))
    (.smul 1 (prodE 10 14)))
    (.smul 1 (prodE 3 14)))
    (.smul 2 (.smul 4 (prodCosE 12 15))))
    (.smul 0 (prodE 3 17)))
    (.smul 1 (prodE 4 20)))
    (.smul 1 (prodE 4 13)))
    (.smul 2 (.smul 4 (prodCosE 5 22))))
    (.smul 2 (widenE K 25))

/-- `s²` times the azimuthal velocity row less the table:
`F₂ + c₀ W₂ U₀ᵖ + c₁ D₂ U₁ᵖ + c₁ U₀ U₂ᵖ + c₄ U₁ (2 cos θ Qᵖ) + c₀ U₀ W₂ᵖ + c₁ U₁ D₂ᵖ + c₁ U₂ U₀ᵖ
+ c₄ Q (2 cos θ U₁ᵖ) - T₂`. -/
def velExpr2 (K : ℕ) : RowExpr ℕ ℕ :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (widenE K 2)
    (.smul 0 (prodE 8 13)))
    (.smul 1 (prodE 11 14)))
    (.smul 1 (prodE 3 15)))
    (.smul 4 (prodCosE 4 22)))
    (.smul 0 (prodE 3 18)))
    (.smul 1 (prodE 4 21)))
    (.smul 1 (prodE 5 13)))
    (.smul 4 (prodCosE 12 14)))
    (.smul 2 (widenE K 26))

end NavierStokes.Nonuniqueness.Exact.InverseResidual
