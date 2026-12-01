/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageWeights
public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.BandIndex
public import Upstream.SymLean.Numerics.NatHorner
public import CAS.Numerics.PackedLinearAlgebra

/-!
# The programs of the frequency budgets of a stored odd field

## Motivation

The radial rule of the ball family of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs, for every row in `θ` of the residual table of a stored odd field, how much the
coefficients in `β` add up to in each band of the frequency. The answer is a sum of absolute
values of the stored coefficients with weights. Which natural numbers does the kernel compute
for it, from the data rows of a field?

## The idea

A row is a sum of series, and a series is a list of terms on one family of angular rows. A
term is a coefficient function of `β` of small degree (a code), a source of data rows (`0`
radial, `1` polar, `2` swirl, `3` the stored pressure) and a transform (`0` the value, `1` and
`2` the derivatives, `3` the quotient by `sin β`, `4` the quotient by `cos β`). The source and
the transform fix a family of modes in `β`: each has a degree and a natural weight that bounds
the sum of the absolute values of its coefficients. So the term puts, for every data row `k`,
the mass `norm · weight k · (mass of the row k)` at the exponent `degree k + degree of the
coefficient`, where the mass of a row is the sum over the columns of the absolute value of its
entry times the size of the angular row of the column. In bands of width `Δ` the exponent
goes to its band (`PDE.Analysis.bandIndex`).

The kernel computes the masses of the rows (`rowMass`) once for every pair of a source and a
family of angular rows that a series reads (`massPairs`), and a stored table of them is
checked row by row (`massTable`, `massTableCheck`). From the stored tables (`tableMass`) it
computes the mass of a term in a band (`PDE.Analysis.termMass`), of a list of terms
(`termListMass`, with `8` times the norms as natural numbers) and of the series that the
leaves of a field are made of (`budgetSeries`, `seriesMass`). A stored row of these numbers
is checked slot by slot (`seriesMassCheck`).

This module has definitions only, so that the kernel checks of the masses import no proof.

## Main results

Definitions only (scope: all numbers; `budgetSeries` is one list).

* `laterDegree`, `firstDegree`, `stencilDegree`, `polarDegree`: the degrees of the modes of
  the families of a stored odd field.
* `coefDegree`, `coefNorm8`: the degrees of the coefficient functions and `8` times the bounds
  of their coefficient sums at the scale `22`.
* `sourceCount`, `sourceData`, `sourceWeight`, `sourceDegree`: the data rows of a source, with
  the weights and the degrees of its family under a transform.
* `vecTerms`: the terms of the seventeen exact vectors of a field.
* `rowMass`, `fieldMass`, `massPairs`, `massTable`, `massTableCheck`, `tableMass`: the mass
  of a data row for column sizes, of the rows of a field, the pairs whose masses are stored,
  the table of the masses of the rows, its check, and the masses read from stored tables.
* `termListMass`: the mass of a list of terms in a band, from the mass `PDE.Analysis.termMass`
  of a term (`BandIndex.lean`).
* `budgetSeries`, `seriesMass`, `seriesMassRow`, `seriesMassCheck`: the series of the leaves
  and of the rows of the derivative and of the weighted velocity, their masses, the packed row
  of the masses, and the check of a stored row.

## Relations

The weights are `laterWeight`, `firstWeight`, `polarStageWeight` (`StageWeights.lean`), those
of the kernel checks of the caps; the data rows are `OddFields.stageData`
(`Exact/OddFields/StagePrograms.lean`). That the families are trigonometric sums of these
degrees with these weights is in `ModeBudgets.lean`; that an exact vector is the sum of its
terms and the budget of a series are in `StageBudgets.lean`; the leaves are in
`LeafBudgets.lean`. The coefficient functions `coefFun` and their bounds `coefNorm` are in
`ModeBudgets.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics PDE.Analysis
open NavierStokes.Nonuniqueness.Exact.OddFields (stageData stageCount)

/-! ### The degrees of the modes -/

/-- The degree of the mode `m` of the family of the columns `l ≥ 1`, of the swirl and of the
pressure under the transform `t`: `2m + 2` for the value and the two derivatives (`t < 3`),
`2m + 1` for the two quotients. -/
def laterDegree (t m : ℕ) : ℕ :=
  cond (Nat.blt t 3) (Nat.add (Nat.mul 2 m) 2) (Nat.add (Nat.mul 2 m) 1)

/-- The degree of the mode `m` of the family of column `0` of a field with `M` radial modes
under the transform `t`: `2m + 1` for the value and the two derivatives (`t < 3`), `2M + 2`
for the quotient by `sin β` (`t = 3`), `2m` for the quotient by `cos β`. -/
def firstDegree (M t m : ℕ) : ℕ :=
  cond (Nat.blt t 3) (Nat.add (Nat.mul 2 m) 1)
    (cond (Nat.beq t 3) (Nat.add (Nat.mul 2 M) 2) (Nat.mul 2 m))

/-- The degree of the stencil `w₀ κ_i + wp i κ_(i+1) - wm i κ_(i-1)` of a family with the
degrees `d`: the largest of `d (i+1)`, `d i`, `d (i-1)`. -/
def stencilDegree (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.max (d (Nat.add i 1)) (Nat.max (d i) (d (Nat.sub i 1)))

/-- The degrees of the terms of the polar first stage from the degrees `dE`, `dO` of the two
families: the stencil degrees of `dE` for the terms `k < M` and of `dO`, at the index `k - M`,
after that. -/
def polarDegree (M : ℕ) (dE dO : ℕ → ℕ) : ℕ → ℕ :=
  mergedCoef M (stencilDegree dE) (stencilDegree dO)

/-! ### The coefficient functions -/

/-- The degree of the coefficient function with the code `a`: `0` for the constants (codes
`0`, `13`), `4` for the three node polynomials (`3, 4, 5`), `2` for `22 sin β cos β` and
`-22 sin² β` (`11, 12`), `1` for the multiples of `sin β` and `cos β`. Zero past the code
`14`. -/
def coefDegree (a : ℕ) : ℕ := List.getD [0, 1, 1, 4, 4, 4, 1, 1, 1, 1, 1, 2, 2, 0, 1] a 0

/-- `8` times the bound of the coefficient sum of the coefficient function with the code `a`
at the scale `22`, as a natural number; the code `10` is `484 λ sin β`, and `Λ₈` stands for
`8 · 484 |λ|`. Zero past the code `14`. -/
def coefNorm8 (Λ₈ a : ℕ) : ℕ :=
  List.getD [8, 8, 8, 977, 1956, 3, 16, 4, 64, 8, Λ₈, 88, 176, 176, 8] a 0

/-! ### The sources -/

/-- The number of data rows of the source `c`: the terms of the first stage for the three
sources of the velocity, the `M` pressure rows for `c ≥ 3`. -/
def sourceCount (M c : ℕ) : ℕ := cond (Nat.blt c 3) (stageCount M c) M

/-- The data row `k` of the source `c`: the row of the first stage for the three sources of
the velocity, the pressure row for `c ≥ 3`. -/
def sourceData (w M : ℕ) (rad sw pr : ℕ → ℕ) (c k : ℕ) : ℕ :=
  cond (Nat.blt c 3) (stageData w M rad sw c k) (pr k)

/-- The natural weights of the family of the data rows of the source `c` under the transform
`t`: the merged weights for the radial source, the weights of the polar stage for the polar
source, the weights of the later columns for the swirl and the pressure. -/
def sourceWeight (M c t : ℕ) : ℕ → ℕ :=
  cond (Nat.beq c 0) (mergedCoef M (laterWeight 1 t) (firstWeight M 1 t))
    (cond (Nat.beq c 1) (polarStageWeight M (laterWeight 1 t) (firstWeight M 1 t))
      (laterWeight 1 t))

/-- The degrees of the family of the data rows of the source `c` under the transform `t`. -/
def sourceDegree (M c t : ℕ) : ℕ → ℕ :=
  cond (Nat.beq c 0) (mergedCoef M (laterDegree t) (firstDegree M t))
    (cond (Nat.beq c 1) (polarDegree M (laterDegree t) (firstDegree M t)) (laterDegree t))

/-! ### The terms of the exact vectors -/

/-- The terms of the exact vector `v < 17` of a field, each a triple of the code of a
coefficient function, a source and a transform. The vectors `12, 13, 14` are the eigenvalue
term, `15, 16` the two parts of the pressure gradient. No term past the vector `16`. -/
def vecTerms : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0, 0)]
  | 1 => [(0, 1, 0)]
  | 2 => [(0, 2, 0)]
  | 3 => [(1, 0, 1), (2, 0, 0)]
  | 4 => [(1, 1, 1), (2, 1, 0)]
  | 5 => [(1, 2, 1), (2, 2, 0)]
  | 6 => [(3, 0, 0), (4, 0, 1), (5, 0, 2), (6, 0, 3), (7, 1, 3)]
  | 7 => [(1, 0, 3)]
  | 8 => [(3, 1, 0), (4, 1, 1), (5, 1, 2)]
  | 9 => [(1, 1, 3), (8, 0, 3)]
  | 10 => [(3, 2, 0), (4, 2, 1), (5, 2, 2)]
  | 11 => [(9, 2, 3)]
  | 12 => [(10, 0, 4)]
  | 13 => [(10, 1, 4)]
  | 14 => [(10, 2, 4)]
  | 15 => [(11, 3, 1), (12, 3, 0)]
  | 16 => [(13, 3, 0)]
  | _ => []

/-! ### The masses -/

/-- The mass of a data row `x` of `L` signed slots of width `w` for the column sizes `colw`:
`∑_{l<L} |slot l| · colw l`. -/
def rowMass (w L x : ℕ) (colw : ℕ → ℕ) : ℕ :=
  natSum L fun l ↦ Nat.mul (slotAbs w l x) (colw l)

/-- The pairs of a source and a family of angular rows whose masses a field stores: the radial
and the polar source with the families `0` to `5`, the swirl with `6` to `9`, the stored
pressure with `10` and `12`. Every series of `budgetSeries` reads such pairs only. -/
def massPairs : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
    (1, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 10), (3, 12)]

/-- The mass of the data row `k` of the source `c` of a field with 150 columns for the column
sizes `colw f` of the family `f` of angular rows. -/
def fieldMass (w M : ℕ) (rad sw pr : ℕ → ℕ) (colw : ℕ → ℕ → ℕ) (c f k : ℕ) : ℕ :=
  rowMass w 150 (sourceData w M rad sw pr c k) (colw f)

/-- The masses `m k` of the rows `k < rows`, side by side in slots of width `Wm`, by Horner's
rule from the last row down. -/
def massTable (Wm rows : ℕ) (m : ℕ → ℕ) : ℕ :=
  natHornerDown m (Nat.pow 2 Wm) (Nat.sub rows 1) (Nat.sub rows 1)

/-- The check of a stored table of masses: the mass `m k` of every row `k < rows` is at most
the slot `k` of the table. -/
def massTableCheck (Wm rows : ℕ) (m : ℕ → ℕ) (tab : ℕ) : Bool :=
  natAll rows fun k ↦ Nat.ble (m k) (slot Wm k tab)

/-- The mass of the data row `k` of the source `c` for the family `f` of angular rows, read
from the stored tables `tab c f` with slots of width `Wm`. -/
def tableMass (Wm : ℕ) (tab : ℕ → ℕ → ℕ) (c f k : ℕ) : ℕ := slot Wm k (tab c f)

/-- The mass in the band `b` of a list of terms on the family `f`, with `8` times the norms of
the coefficient functions: the sum over the terms of `coefNorm8` times the mass of the
term. -/
def termListMass (Δ M Λ₈ : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (T : List (ℕ × ℕ × ℕ)) (f b : ℕ) : ℕ :=
  List.foldr (fun τ s ↦ Nat.add (Nat.mul (coefNorm8 Λ₈ τ.1)
    (termMass Δ (sourceCount M τ.2.1) (coefDegree τ.1) (sourceDegree M τ.2.1 τ.2.2)
      (sourceWeight M τ.2.1 τ.2.2) (mass τ.2.1 f) b)) s) 0 T

/-! ### The series of the leaves -/

/-- The series whose masses a field stores, each a list of terms and a family of angular rows.
`0` to `5`: the two series of the field-only leaves `0, 1, 2`; `6` to `15`: the series of the
leaves `3` to `12`; `16`, `17`: the pressure series of the leaves `24`, `25` (the vector `15`
on the family `10`, the vector `16` on the family `12`); `18, 19, 20`: the rows of the
derivative in `β` of the three sources; `21, 22, 23`: the rows of the weighted velocity
`sin β · U / cos β` of the three sources, which the eigenvalue term multiplies by `484 λ`. -/
def budgetSeries : List (List (ℕ × ℕ × ℕ) × ℕ) :=
  [(vecTerms 6, 0), (vecTerms 7, 2), (vecTerms 8, 3), (vecTerms 9, 5), (vecTerms 10, 6),
    (vecTerms 11, 9), (vecTerms 0, 0), (vecTerms 1, 3), (vecTerms 2, 6), (vecTerms 3, 0),
    (vecTerms 4, 3), (vecTerms 5, 6), (vecTerms 0, 1), (vecTerms 1, 4), (vecTerms 2, 7),
    (vecTerms 2, 8), (vecTerms 15, 10), (vecTerms 16, 12),
    ([(0, 0, 1)], 0), ([(0, 1, 1)], 3), ([(0, 2, 1)], 6),
    ([(14, 0, 4)], 0), ([(14, 1, 4)], 3), ([(14, 2, 4)], 6)]

/-- The mass of the series `s` of `budgetSeries` in the band `b`. No series reads the code
`10`, so the number that stands for `λ` is `0`. -/
def seriesMass (Δ M : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (s b : ℕ) : ℕ :=
  termListMass Δ M 0 mass (List.getD budgetSeries s ([], 0)).1
    (List.getD budgetSeries s ([], 0)).2 b

/-- The masses of the `24` series in the bands `b < nb`, side by side in slots of `320` bits:
the slot `nb s + b` holds the mass of the series `s` in the band `b`. -/
def seriesMassRow (Δ nb M : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  packSlots 320 (Nat.mul nb 24) fun i ↦ seriesMass Δ M mass (Nat.div i nb) (Nat.mod i nb)

/-- The check of a stored row of masses: for every series `s < 24` and band `b < nb` the mass
is at most the slot `nb s + b` of the stored row. -/
def seriesMassCheck (Δ nb M : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (lit : ℕ) : Bool :=
  natAll 24 fun s ↦ natAll nb fun b ↦
    Nat.ble (seriesMass Δ M mass s b) (slot 320 (Nat.add (Nat.mul nb s) b) lit)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
