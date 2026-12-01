/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.FactorBounds
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ThetaForms
public import NavierStokes.Nonuniqueness.ExactCert.Residual.DataRows
public import NavierStokes.Nonuniqueness.Profile.ResidualProgram

/-!
# The row program of the residual for sound tables

## Motivation

At the `β` node `j` the residual program must give, for each of the 26 factors of the node formula,
its values at all nodes in `θ` as one packed number. How is that number computed from the tables of
`L` angular modes and `P` panels, and how far is each of its slots from the factor?

## The idea

The parameters of the three-stage sum `CAS.Numerics.factorRow` are selected by the factor index
(`ThetaTables.programSpec`): the `β` coefficients are read from the stored trigonometric words, the
data rows are those of the candidate, and the conversion and node rows are the rows of the tables
`T`. The definition `ThetaTables.programRow` names the first two stages of a factor by the first
factor that has them, so that the kernel forms the 14 different first and the 16 different second
stages once in a row check, and `ThetaTables.programRow_def` states it as `factorRow` on the
parameters of the factor. For sound tables every slot of the result is within `T.rowErr` of the
factor table of the data arrays evaluated with the stored modes in `β` and `θ`. The proof of each
factor puts its table in the form of a triple sum (level 8's `approxEval_*`), reads the angular part
from the tables (`ThetaTables.Sound.form_*`) and applies the error bound of its conversion table
(`ThetaTables.Sound.abs_sub_factorRow_*_le`).

## Main results

All for every `L`, every `P`, sound tables `T`, every number of modes `M < 2^14` with
`(M + 1) (2M + 1)^2 2^63 < 2^98`, every number `N` of `β` panels with its literal, and all data rows
that are `PackedData` (scope: all).

* `ThetaTables.programSpec`, `ThetaTables.programRow`, `ThetaTables.programRow_def`: the program.
* `ThetaTables.programRow_0` to `_25`: the row of each factor as `factorRow`.
* `ThetaTables.Sound.abs_approxEval_sub_programRow_0` to `_25`: the error of each factor.
* `ThetaTables.programRowFast`, `ThetaTables.programRow_eq_programRowFast`: the form that compiled
  code runs.

## Relations

This is the general form of level 8's `residualFactorSpec`, `residualFactorRow`,
`residualFactorRow_def` and `abs_approxEval_sub_residualFactorRow_0` to `_25`
(`Profile/ResidualProgram.lean`), which are the case `L = 150`, `P = 612` with level 8's tables and
the bound `2^-156`. `FactorSpec`, `factorRowConv`, `factorRowNodes`, `factorRow_eq_factorRowNodes`,
`mul_lt_of_succ_mul_lt` and `residualFactorIsQ` are level 8's and hold for every size.
`Residual.FactorTables` collects the 26 bounds.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

variable {L P : ℕ}

/-- The parameters of the factor `t` (in the order of the node formula) at the `β` row `j`, for
the tables `T` with `L` angular modes and `P` panels. -/
def ThetaTables.programSpec (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : FactorSpec :=
  match t with
  | 0 => ⟨M, betaCoefSin N M lit j, radRow, T.wc, L + 1, T.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 1 => ⟨M, betaCoefDCos N M lit j, radRow, T.wc, L + 1, T.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 2 => ⟨M, betaCoefDDSin N M lit j, radRow, T.wc, L + 1, T.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 3 => ⟨M, betaCoefSin N M lit j, radRow, T.wc, L + 1, T.conv, 4 * L,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ T.sin (2 * k)⟩
  | 4 => ⟨M, betaCoefQ N M lit j, radRow, T.wc, L + 1, T.conv, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 5 => ⟨M, betaCoefQ N M lit j, radRow, T.wc, L + 1, T.conv, 4 * L,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ T.sin (2 * k)⟩
  | 6 => ⟨M, betaCoefQ N M lit j, radRow, T.wq, L, T.quot, 4 * L,
      fun _ ↦ 0, fun _ ↦ 1, fun k ↦ T.cos (2 * k + 1)⟩
  | 7 => ⟨M, betaCoefQ N M lit j, radRow, T.wq, L, T.quot, 4 * L,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 8 => ⟨M + 1, betaCoefSin N M lit j, polRow, T.wc, L + 1, T.conv, 4 * L,
      fun k ↦ 2 * k, fun _ ↦ 0, fun k ↦ T.sin (2 * k)⟩
  | 9 => ⟨M + 1, betaCoefDCos N M lit j, polRow, T.wc, L + 1, T.conv, 4 * L,
      fun k ↦ 2 * k, fun _ ↦ 0, fun k ↦ T.sin (2 * k)⟩
  | 10 => ⟨M + 1, betaCoefDDSin N M lit j, polRow, T.wc, L + 1, T.conv, 4 * L,
      fun k ↦ 2 * k, fun _ ↦ 0, fun k ↦ T.sin (2 * k)⟩
  | 11 => ⟨M + 1, betaCoefSin N M lit j, polRow, T.wc, L + 1, T.conv, 4 * L,
      fun k ↦ 4 * k ^ 2, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 12 => ⟨M + 1, betaCoefQ N M lit j, polRow, T.wq, L, T.quot, 4 * L,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 13 => ⟨M + 1, betaCoefQ N M lit j, polRow, T.wq, L, T.quot, 4 * L,
      fun _ ↦ 0, fun k ↦ 2 * k + 1, fun k ↦ T.sin (2 * k + 1)⟩
  | 14 => ⟨M + 1, betaCoefQ N M lit j, polRow, T.wq, L, T.quot, 4 * L,
      fun _ ↦ 0, fun k ↦ (2 * k + 1) ^ 2, fun k ↦ T.cos (2 * k + 1)⟩
  | 15 => ⟨M, betaCoefSin N M lit j, swRow, 240, L, T.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 16 => ⟨M, betaCoefDCos N M lit j, swRow, 240, L, T.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 17 => ⟨M, betaCoefDDSin N M lit j, swRow, 240, L, T.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.sin (2 * k + 1)⟩
  | 18 => ⟨M, betaCoefSin N M lit j, swRow, 240, L, T.ident, 0,
      fun k ↦ 2 * k + 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k + 1)⟩
  | 19 => ⟨M, betaCoefSin N M lit j, swRow, 240, L, T.swirl, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 20 => ⟨M, betaCoefQ N M lit j, swRow, 240, L, T.swirl, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 21 => ⟨M, betaCoefQ N M lit j, swRow, 240, L, T.swirl, 0,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ T.sin (2 * k)⟩
  | 22 => ⟨M, betaCoefQ N M lit j, swRow, 240, L, T.swirl, 0,
      fun _ ↦ 0, fun k ↦ 4 * k ^ 2, fun k ↦ T.cos (2 * k)⟩
  | 23 => ⟨M, betaCoefCos N M lit j, prRow, 240, L, T.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 24 => ⟨M, betaCoefDSinNeg N M lit j, prRow, 240, L, T.ident, 0,
      fun _ ↦ 1, fun _ ↦ 0, fun k ↦ T.cos (2 * k)⟩
  | 25 => ⟨M, betaCoefCos N M lit j, prRow, 240, L, T.ident, 0,
      fun _ ↦ 0, fun k ↦ 2 * k, fun k ↦ T.sin (2 * k)⟩
  | _ => ⟨0, fun _ ↦ 0, fun _ ↦ 0, 0, 0, fun _ ↦ 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The first stage of the factor `t` at the `β` row `j`: its data rows combined with its `β`
coefficients, one packed row of `L` slots of width 224. -/
def ThetaTables.programStage (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  packedRowCombination 224 L (T.programSpec N M lit radRow polRow swRow prRow j t).rows
    (betaBias M) (T.programSpec N M lit radRow polRow swRow prRow j t).coef
    (T.programSpec N M lit radRow polRow swRow prRow j t).data

/-- The second stage of the factor `t` on a first-stage row `H`: the conversion rows of `t`
combined with the slots of `H`. -/
def ThetaTables.programConv (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t H : ℕ) : ℕ :=
  factorRowConv 224 L H (T.programSpec N M lit radRow polRow swRow prRow j t).width
    (T.programSpec N M lit radRow polRow swRow prRow j t).count
    (T.programSpec N M lit radRow polRow swRow prRow j t).conv

/-- The third stage of the factor `t` on a second-stage row `Y`: the shift of `t`, then its node
rows with its integer factors, one packed row of `P + 1` slots of width 352. -/
def ThetaTables.programNodes (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t Y : ℕ) : ℕ :=
  factorRowNodes (T.programSpec N M lit radRow polRow swRow prRow j t).width
    (T.programSpec N M lit radRow polRow swRow prRow j t).count Y
    (T.programSpec N M lit radRow polRow swRow prRow j t).shift 352 (P + 1) T.bias
    (T.programSpec N M lit radRow polRow swRow prRow j t).cp
    (T.programSpec N M lit radRow polRow swRow prRow j t).cn
    (T.programSpec N M lit radRow polRow swRow prRow j t).node

/-- The row of the factor `t` with its first stage read as that of the factor `a` and its second
stage as that of the factor `b` on it. -/
def ThetaTables.programRowVia (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t b a : ℕ) : ℕ :=
  T.programNodes N M lit radRow polRow swRow prRow j t
    (T.programConv N M lit radRow polRow swRow prRow j b
      (T.programStage N M lit radRow polRow swRow prRow j a))

/-- The packed values at the `P + 1` nodes in `θ` of the factor `t` at the `β` row `j`:
`factorRow` on the parameters of the factor (`ThetaTables.programRow_def`). Factors with the
same data rows and `β` coefficients have the same first stage, and those among them with the
same conversion rows have the same second stage. Each case names the two stages by the first
factor that has them, so that the stages which several factors share are the same closed terms:
the kernel caches reductions by term and forms each of them once in a row check, 14 first and
16 second stages for the 26 factors. -/
def ThetaTables.programRow (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  match t with
  | 0 => T.programRowVia N M lit radRow polRow swRow prRow j 0 0 0
  | 1 => T.programRowVia N M lit radRow polRow swRow prRow j 1 1 1
  | 2 => T.programRowVia N M lit radRow polRow swRow prRow j 2 2 2
  | 3 => T.programRowVia N M lit radRow polRow swRow prRow j 3 0 0
  | 4 => T.programRowVia N M lit radRow polRow swRow prRow j 4 4 4
  | 5 => T.programRowVia N M lit radRow polRow swRow prRow j 5 4 4
  | 6 => T.programRowVia N M lit radRow polRow swRow prRow j 6 6 4
  | 7 => T.programRowVia N M lit radRow polRow swRow prRow j 7 6 4
  | 8 => T.programRowVia N M lit radRow polRow swRow prRow j 8 8 8
  | 9 => T.programRowVia N M lit radRow polRow swRow prRow j 9 9 9
  | 10 => T.programRowVia N M lit radRow polRow swRow prRow j 10 10 10
  | 11 => T.programRowVia N M lit radRow polRow swRow prRow j 11 8 8
  | 12 => T.programRowVia N M lit radRow polRow swRow prRow j 12 12 12
  | 13 => T.programRowVia N M lit radRow polRow swRow prRow j 13 12 12
  | 14 => T.programRowVia N M lit radRow polRow swRow prRow j 14 12 12
  | 15 => T.programRowVia N M lit radRow polRow swRow prRow j 15 15 15
  | 16 => T.programRowVia N M lit radRow polRow swRow prRow j 16 16 16
  | 17 => T.programRowVia N M lit radRow polRow swRow prRow j 17 17 17
  | 18 => T.programRowVia N M lit radRow polRow swRow prRow j 18 15 15
  | 19 => T.programRowVia N M lit radRow polRow swRow prRow j 19 19 15
  | 20 => T.programRowVia N M lit radRow polRow swRow prRow j 20 20 20
  | 21 => T.programRowVia N M lit radRow polRow swRow prRow j 21 20 20
  | 22 => T.programRowVia N M lit radRow polRow swRow prRow j 22 20 20
  | 23 => T.programRowVia N M lit radRow polRow swRow prRow j 23 23 23
  | 24 => T.programRowVia N M lit radRow polRow swRow prRow j 24 24 24
  | 25 => T.programRowVia N M lit radRow polRow swRow prRow j 25 23 23
  | _ => T.programRowVia N M lit radRow polRow swRow prRow j t t t

/-- `ThetaTables.programRow` is `factorRow` on the parameters of the factor, for every factor
index: the stages that a case of the definition names are those of the factor itself. -/
theorem ThetaTables.programRow_def (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j t =
      factorRow 224 L (T.programSpec N M lit radRow polRow swRow prRow j t).rows (betaBias M)
        (T.programSpec N M lit radRow polRow swRow prRow j t).coef
        (T.programSpec N M lit radRow polRow swRow prRow j t).data
        (T.programSpec N M lit radRow polRow swRow prRow j t).width
        (T.programSpec N M lit radRow polRow swRow prRow j t).count
        (T.programSpec N M lit radRow polRow swRow prRow j t).conv
        (T.programSpec N M lit radRow polRow swRow prRow j t).shift 352 (P + 1) T.bias
        (T.programSpec N M lit radRow polRow swRow prRow j t).cp
        (T.programSpec N M lit radRow polRow swRow prRow j t).cn
        (T.programSpec N M lit radRow polRow swRow prRow j t).node := by
  unfold ThetaTables.programRow
  split <;> exact (factorRow_eq_factorRowNodes ..).symm

/-- The row of factor 0 is `factorRow` on the radial data rows with the coefficients `betaCoefSin`,
the conversion rows, the integer factors `1` and `0` and the cosine rows of the frequencies `2 * k`.
-/
theorem ThetaTables.programRow_0 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 0 =
      factorRow 224 L M (betaBias M) (betaCoefSin N M lit j) radRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 1 is `factorRow` on the radial data rows with the coefficients `betaCoefDCos`,
the conversion rows, the integer factors `1` and `0` and the cosine rows of the frequencies `2 * k`.
-/
theorem ThetaTables.programRow_1 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 1 =
      factorRow 224 L M (betaBias M) (betaCoefDCos N M lit j) radRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 2 is `factorRow` on the radial data rows with the coefficients
`betaCoefDDSin`, the conversion rows, the integer factors `1` and `0` and the cosine rows of the
frequencies `2 * k`. -/
theorem ThetaTables.programRow_2 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 2 =
      factorRow 224 L M (betaBias M) (betaCoefDDSin N M lit j) radRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 3 is `factorRow` on the radial data rows with the coefficients `betaCoefSin`,
the conversion rows, the integer factors `0` and `2 * k` and the sine rows of the frequencies
`2 * k`. -/
theorem ThetaTables.programRow_3 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 3 =
      factorRow 224 L M (betaBias M) (betaCoefSin N M lit j) radRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ T.sin (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 4 is `factorRow` on the radial data rows with the coefficients `betaCoefQ`,
the conversion rows, the integer factors `1` and `0` and the cosine rows of the frequencies `2 * k`.
-/
theorem ThetaTables.programRow_4 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 4 =
      factorRow 224 L M (betaBias M) (betaCoefQ N M lit j) radRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 5 is `factorRow` on the radial data rows with the coefficients `betaCoefQ`,
the conversion rows, the integer factors `0` and `2 * k` and the sine rows of the frequencies
`2 * k`. -/
theorem ThetaTables.programRow_5 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 5 =
      factorRow 224 L M (betaBias M) (betaCoefQ N M lit j) radRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ T.sin (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 6 is `factorRow` on the radial data rows with the coefficients `betaCoefQ`,
the quotient rows, the integer factors `0` and `1` and the cosine rows of the frequencies
`2 * k + 1`. -/
theorem ThetaTables.programRow_6 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 6 =
      factorRow 224 L M (betaBias M) (betaCoefQ N M lit j) radRow T.wq L
      T.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun _ ↦ 1)
      (fun k ↦ T.cos (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 7 is `factorRow` on the radial data rows with the coefficients `betaCoefQ`,
the quotient rows, the integer factors `2 * k + 1` and `0` and the sine rows of the frequencies
`2 * k + 1`. -/
theorem ThetaTables.programRow_7 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 7 =
      factorRow 224 L M (betaBias M) (betaCoefQ N M lit j) radRow T.wq L
      T.quot (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
      (fun k ↦ T.sin (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 8 is `factorRow` on the polar data rows with the coefficients `betaCoefSin`,
the conversion rows, the integer factors `2 * k` and `0` and the sine rows of the frequencies
`2 * k`. -/
theorem ThetaTables.programRow_8 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 8 =
      factorRow 224 L (M + 1) (betaBias M) (betaCoefSin N M lit j) polRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k) (fun _ ↦ 0)
      (fun k ↦ T.sin (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 9 is `factorRow` on the polar data rows with the coefficients `betaCoefDCos`,
the conversion rows, the integer factors `2 * k` and `0` and the sine rows of the frequencies
`2 * k`. -/
theorem ThetaTables.programRow_9 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 9 =
      factorRow 224 L (M + 1) (betaBias M) (betaCoefDCos N M lit j) polRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k) (fun _ ↦ 0)
      (fun k ↦ T.sin (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 10 is `factorRow` on the polar data rows with the coefficients
`betaCoefDDSin`, the conversion rows, the integer factors `2 * k` and `0` and the sine rows of the
frequencies `2 * k`. -/
theorem ThetaTables.programRow_10 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 10 =
      factorRow 224 L (M + 1) (betaBias M) (betaCoefDDSin N M lit j) polRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 2 * k) (fun _ ↦ 0)
      (fun k ↦ T.sin (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 11 is `factorRow` on the polar data rows with the coefficients `betaCoefSin`,
the conversion rows, the integer factors `4 * k ^ 2` and `0` and the cosine rows of the frequencies
`2 * k`. -/
theorem ThetaTables.programRow_11 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 11 =
      factorRow 224 L (M + 1) (betaBias M) (betaCoefSin N M lit j) polRow T.wc (L + 1)
      T.conv (4 * L) 352 (P + 1) T.bias (fun k ↦ 4 * k ^ 2) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 12 is `factorRow` on the polar data rows with the coefficients `betaCoefQ`,
the quotient rows, the integer factors `1` and `0` and the cosine rows of the frequencies
`2 * k + 1`. -/
theorem ThetaTables.programRow_12 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 12 =
      factorRow 224 L (M + 1) (betaBias M) (betaCoefQ N M lit j) polRow T.wq L
      T.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 13 is `factorRow` on the polar data rows with the coefficients `betaCoefQ`,
the quotient rows, the integer factors `0` and `2 * k + 1` and the sine rows of the frequencies
`2 * k + 1`. -/
theorem ThetaTables.programRow_13 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 13 =
      factorRow 224 L (M + 1) (betaBias M) (betaCoefQ N M lit j) polRow T.wq L
      T.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k + 1)
      (fun k ↦ T.sin (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 14 is `factorRow` on the polar data rows with the coefficients `betaCoefQ`,
the quotient rows, the integer factors `0` and `(2 * k + 1) ^ 2` and the cosine rows of the
frequencies `2 * k + 1`. -/
theorem ThetaTables.programRow_14 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 14 =
      factorRow 224 L (M + 1) (betaBias M) (betaCoefQ N M lit j) polRow T.wq L
      T.quot (4 * L) 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ (2 * k + 1) ^ 2)
      (fun k ↦ T.cos (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 15 is `factorRow` on the swirl data rows with the coefficients `betaCoefSin`,
the identity rows, the integer factors `1` and `0` and the sine rows of the frequencies `2 * k + 1`.
-/
theorem ThetaTables.programRow_15 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 15 =
      factorRow 224 L M (betaBias M) (betaCoefSin N M lit j) swRow 240 L
      T.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.sin (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 16 is `factorRow` on the swirl data rows with the coefficients `betaCoefDCos`,
the identity rows, the integer factors `1` and `0` and the sine rows of the frequencies `2 * k + 1`.
-/
theorem ThetaTables.programRow_16 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 16 =
      factorRow 224 L M (betaBias M) (betaCoefDCos N M lit j) swRow 240 L
      T.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.sin (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 17 is `factorRow` on the swirl data rows with the coefficients
`betaCoefDDSin`, the identity rows, the integer factors `1` and `0` and the sine rows of the
frequencies `2 * k + 1`. -/
theorem ThetaTables.programRow_17 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 17 =
      factorRow 224 L M (betaBias M) (betaCoefDDSin N M lit j) swRow 240 L
      T.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.sin (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 18 is `factorRow` on the swirl data rows with the coefficients `betaCoefSin`,
the identity rows, the integer factors `2 * k + 1` and `0` and the cosine rows of the frequencies
`2 * k + 1`. -/
theorem ThetaTables.programRow_18 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 18 =
      factorRow 224 L M (betaBias M) (betaCoefSin N M lit j) swRow 240 L
      T.ident 0 352 (P + 1) T.bias (fun k ↦ 2 * k + 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k + 1)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 19 is `factorRow` on the swirl data rows with the coefficients `betaCoefSin`,
the swirl rows, the integer factors `1` and `0` and the cosine rows of the frequencies `2 * k`. -/
theorem ThetaTables.programRow_19 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 19 =
      factorRow 224 L M (betaBias M) (betaCoefSin N M lit j) swRow 240 L
      T.swirl 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 20 is `factorRow` on the swirl data rows with the coefficients `betaCoefQ`,
the swirl rows, the integer factors `1` and `0` and the cosine rows of the frequencies `2 * k`. -/
theorem ThetaTables.programRow_20 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 20 =
      factorRow 224 L M (betaBias M) (betaCoefQ N M lit j) swRow 240 L
      T.swirl 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 21 is `factorRow` on the swirl data rows with the coefficients `betaCoefQ`,
the swirl rows, the integer factors `0` and `2 * k` and the sine rows of the frequencies `2 * k`. -/
theorem ThetaTables.programRow_21 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 21 =
      factorRow 224 L M (betaBias M) (betaCoefQ N M lit j) swRow 240 L
      T.swirl 0 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ T.sin (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 22 is `factorRow` on the swirl data rows with the coefficients `betaCoefQ`,
the swirl rows, the integer factors `0` and `4 * k ^ 2` and the cosine rows of the frequencies
`2 * k`. -/
theorem ThetaTables.programRow_22 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 22 =
      factorRow 224 L M (betaBias M) (betaCoefQ N M lit j) swRow 240 L
      T.swirl 0 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 4 * k ^ 2)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 23 is `factorRow` on the pressure data rows with the coefficients
`betaCoefCos`, the identity rows, the integer factors `1` and `0` and the cosine rows of the
frequencies `2 * k`. -/
theorem ThetaTables.programRow_23 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 23 =
      factorRow 224 L M (betaBias M) (betaCoefCos N M lit j) prRow 240 L
      T.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 24 is `factorRow` on the pressure data rows with the coefficients
`betaCoefDSinNeg`, the identity rows, the integer factors `1` and `0` and the cosine rows of the
frequencies `2 * k`. -/
theorem ThetaTables.programRow_24 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 24 =
      factorRow 224 L M (betaBias M) (betaCoefDSinNeg N M lit j) prRow 240 L
      T.ident 0 352 (P + 1) T.bias (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ T.cos (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The row of factor 25 is `factorRow` on the pressure data rows with the coefficients
`betaCoefCos`, the identity rows, the integer factors `0` and `2 * k` and the sine rows of the
frequencies `2 * k`. -/
theorem ThetaTables.programRow_25 (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) :
    T.programRow N M lit radRow polRow swRow prRow j 25 =
      factorRow 224 L M (betaBias M) (betaCoefCos N M lit j) prRow 240 L
      T.ident 0 352 (P + 1) T.bias (fun _ ↦ 0) (fun k ↦ 2 * k)
      (fun k ↦ T.sin (2 * k)) := by
  simp only [ThetaTables.programRow_def, ThetaTables.programSpec]

/-- The factor row `t` with the quotient coefficients read from a given prefix row `Q`. -/
@[noinline] def ThetaTables.programRowOfPrefix (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t Q : ℕ) : ℕ :=
  let s := T.programSpec N M lit radRow polRow swRow prRow j t
  factorRow 224 L s.rows (betaBias M)
    (if residualFactorIsQ t then betaCoefQOfPrefix M Q else s.coef) s.data s.width s.count
    s.conv s.shift 352 (P + 1) T.bias s.cp s.cn s.node

/-- `ThetaTables.programRow` with the prefix row of the quotient coefficients computed once and
passed as a value, for compiled code. -/
def ThetaTables.programRowFast (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j t : ℕ) : ℕ :=
  T.programRowOfPrefix N M lit radRow polRow swRow prRow j t
    (if residualFactorIsQ t then betaQuotientPrefix N M lit j else 0)

/-- Compiled code evaluates `ThetaTables.programRow` as `ThetaTables.programRowFast`; proofs and
kernel checks are unchanged. -/
@[csimp] theorem ThetaTables.programRow_eq_programRowFast :
    @ThetaTables.programRow = @ThetaTables.programRowFast := by
  funext L P T N M lit radRow polRow swRow prRow j t
  rw [ThetaTables.programRow_def]
  unfold ThetaTables.programRowFast ThetaTables.programRowOfPrefix
  split_ifs with h
  · have ht : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 20 ∨ t = 21 ∨
        t = 22 := by simpa [residualFactorIsQ] using h
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

variable {T : ThetaTables L P}

/-- The packed row of factor 0 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_0 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(radialTable (dataArray L M radRow)).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 0) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_0]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m _ ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_radial (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialId l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 1 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_1 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((radialTable (dataArray L M radRow)).dβ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 1) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_1]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefDCos_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_dβ_radial (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialId l hn
  simp only at hθ
  have hβ := betaCoefDCos_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefDCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 2 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_2 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((radialTable (dataArray L M radRow)).dβ.dβ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 2) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_2]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefDDSin_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_dβ_dβ_radial (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialId l hn
  simp only at hθ
  have hβ := betaCoefDDSin_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 1) =
    ((betaCoefDDSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 3 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_3 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((radialTable (dataArray L M radRow)).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 3) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_3]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m _ ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  rw [approxEval_dθ_radial (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialDθ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 4 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_4 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(divSinβ (radialTable (dataArray L M radRow))).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 4) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_4]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_divSinβ_radial (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialId l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 5 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_5 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((divSinβ (radialTable (dataArray L M radRow))).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 5) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_5]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  rw [approxEval_dθ_divSinβ_radial (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialDθ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 6 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_6 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(divSinθ (divSinβ (radialTable (dataArray L M radRow))).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 6) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_6]
  refine hT.abs_sub_factorRow_quot_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) hT.one_le_cb)
  rw [approxEval_radialDθDivSinβθ (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 7 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_7 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hrad : PackedData L M radRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((divSinθ (divSinβ (radialTable (dataArray L M radRow))).dθ).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 7) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_7]
  refine hT.abs_sub_factorRow_quot_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hrad.1 hrad.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  rw [approxEval_dθ_radialDθDivSinβθ (dataArray L M radRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_radialDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 8 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_8 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(polarTable (dataArray L (M + 1) polRow)).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 8) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_8]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m _ ↦ natAbs_betaCoefSin_sub_le j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  rw [approxEval_polar (dataArray L (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_polarId l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 9 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_9 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((polarTable (dataArray L (M + 1) polRow)).dβ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 9) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_9]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefDCos_sub_le (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  rw [approxEval_dβ_polar (dataArray L (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_polarId l hn
  simp only at hθ
  have hβ := betaCoefDCos_sub (N := N) (lit := lit) (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefDCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 10 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_10 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((polarTable (dataArray L (M + 1) polRow)).dβ.dβ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 10) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_10]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefDDSin_sub_le (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  rw [approxEval_dβ_dβ_polar (dataArray L (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_polarId l hn
  simp only at hθ
  have hβ := betaCoefDDSin_sub (N := N) (lit := lit) (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 1) =
    ((betaCoefDDSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 11 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_11 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((polarTable (dataArray L (M + 1) polRow)).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 11) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_11]
  refine hT.abs_sub_factorRow_conv_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m _ ↦ natAbs_betaCoefSin_sub_le j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.four_mul_sq_le_cb (by omega)) (Nat.zero_le _))
  rw [approxEval_dθ_polar (dataArray L (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_polarDθ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 12 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_12 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(divSinθ (divSinβ (polarTable (dataArray L (M + 1) polRow)))).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 12) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_12]
  refine hT.abs_sub_factorRow_quot_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_polarDivSinβθ (dataArray L (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_polarQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 13 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_13 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((divSinθ (divSinβ (polarTable (dataArray L (M + 1) polRow)))).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 13) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_13]
  refine hT.abs_sub_factorRow_quot_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  rw [approxEval_dθ_polarDivSinβθ (dataArray L (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_polarDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 14 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_14 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpol : PackedData L (M + 1) polRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((divSinθ (divSinβ (polarTable (dataArray L (M + 1) polRow)))).dθ.dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 14) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_14]
  refine hT.abs_sub_factorRow_quot_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpol.1 hpol.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM (Nat.lt_succ_iff.mp hm) j) hRb
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.sq_le_cb (by omega)))
  rw [approxEval_dθ_dθ_polarDivSinβθ (dataArray L (M + 1) polRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_polarDθDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM (Nat.lt_succ_iff.mp m.isLt) j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 15 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_15 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(swirlTable (dataArray L M swRow)).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 15) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_15]
  refine hT.abs_sub_factorRow_ident_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m _ ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_swirl (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlId l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 16 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_16 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((swirlTable (dataArray L M swRow)).dβ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 16) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_16]
  refine hT.abs_sub_factorRow_ident_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefDCos_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_dβ_swirl (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlId l hn
  simp only at hθ
  have hβ := betaCoefDCos_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefDCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 17 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_17 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((swirlTable (dataArray L M swRow)).dβ.dβ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 17) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_17]
  refine hT.abs_sub_factorRow_ident_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefDDSin_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_dβ_dβ_swirl (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlId l hn
  simp only at hθ
  have hβ := betaCoefDDSin_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (derivModes (betaModesOf N lit j)) 1 (2 * ↑m + 1) =
    ((betaCoefDDSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 18 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_18 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((swirlTable (dataArray L M swRow)).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 18) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_18]
  refine hT.abs_sub_factorRow_ident_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m _ ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (hT.le_cb (by omega)) (Nat.zero_le _))
  rw [approxEval_dθ_swirl (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlDθ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 19 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_19 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(divSinθ (swirlTable (dataArray L M swRow))).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 19) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_19]
  refine hT.abs_sub_factorRow_swirl_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m _ ↦ natAbs_betaCoefSin_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_swirlDivSinθ (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlQ l hn
  simp only at hθ
  have hβ := betaCoefSin_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 1 (2 * ↑m + 1) =
    ((betaCoefSin N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 20 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_20 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(divSinθ (divSinβ (swirlTable (dataArray L M swRow)))).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 20) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_20]
  refine hT.abs_sub_factorRow_swirl_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_swirlDivSinβθ (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 21 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_21 (hT : T.Sound) {N M lit : ℕ}
    (hM : M < 2 ^ 14) (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((divSinθ (divSinβ (swirlTable (dataArray L M swRow)))).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 21) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_21]
  refine hT.abs_sub_factorRow_swirl_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  rw [approxEval_dθ_swirlDivSinβθ (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 22 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_22 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hsw : PackedData L M swRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((divSinθ (divSinβ (swirlTable (dataArray L M swRow)))).dθ.dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 22) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  -- `M ≥ 2 ^ 14` would make the left side of `hRb` at least `2 ^ 107`.
  have hM : M < 2 ^ 14 := by
    by_contra h
    have h1 : 2 ^ 14 ≤ M + 1 := by have := not_lt.1 h; omega
    have h2 : 2 ^ 30 ≤ (2 * M + 1) ^ 2 :=
      calc 2 ^ 30 = (2 ^ 15) ^ 2 := by norm_num
        _ ≤ (2 * M + 1) ^ 2 := Nat.pow_le_pow_left (by have := not_lt.1 h; omega) 2
    have h3 : 2 ^ 14 * (2 ^ 30 * 2 ^ 63) ≤ (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    exact absurd hRb (not_lt.2 (le_trans (by norm_num) h3))
  rw [T.programRow_22]
  refine hT.abs_sub_factorRow_swirl_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hsw.1 hsw.2
    (fun m hm ↦ natAbs_betaCoefQ_sub_le hM hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.four_mul_sq_le_cb (by omega)))
  rw [approxEval_dθ_dθ_swirlDivSinβθ (dataArray L M swRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_swirlDθDθQ l hn
  simp only at hθ
  have hβ := betaCoefQ_sub (N := N) (lit := lit) hM m.isLt.le j
  rw [cast_dataArray, hθ, show divSinModes (betaModesOf N lit j) 1 (2 * ↑m + 1) =
    ((betaCoefQ N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 23 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_23 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |(pressureTable (dataArray L M prRow)).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 23) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_23]
  refine hT.abs_sub_factorRow_ident_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m _ ↦ natAbs_betaCoefCos_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_pressure (dataArray L M prRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_pressureId l hn
  simp only at hθ
  have hβ := betaCoefCos_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 0 (2 * ↑m + 1) =
    ((betaCoefCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 24 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_24 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((pressureTable (dataArray L M prRow)).dβ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 24) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_24]
  refine hT.abs_sub_factorRow_ident_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inl rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m hm ↦ natAbs_betaCoefDSinNeg_sub_le hm.le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k _ ↦ Int.natAbs_coe_sub_coe_le_of_le hT.one_le_cb (Nat.zero_le _))
  rw [approxEval_dβ_pressure (dataArray L M prRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_pressureId l hn
  simp only at hθ
  have hβ := betaCoefDSinNeg_sub (N := N) (lit := lit) m.isLt.le j
  rw [cast_dataArray, hθ, show derivModes (betaModesOf N lit j) 0 (2 * ↑m + 1) =
    ((betaCoefDSinNeg N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

/-- The packed row of factor 25 is within `T.rowErr` of its table with the stored modes, for sound
tables with `L` modes and `P` panels, every `N` and packed data. -/
theorem ThetaTables.Sound.abs_approxEval_sub_programRow_25 (hT : T.Sound) {N M lit : ℕ}
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98)
    {radRow polRow swRow prRow : ℕ → ℕ} (hpr : PackedData L M prRow) (j : ℕ)
    {n : ℕ} (hn : n < P + 1) :
    |((pressureTable (dataArray L M prRow)).dθ).approxEval
        (betaModesOf N lit j) (betaModesOf P T.lit n) -
      (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j 25) : ℝ) /
        2 ^ 244| ≤ T.rowErr := by
  rw [T.programRow_25]
  refine hT.abs_sub_factorRow_ident_le (Rb := (2 * M + 1) ^ 2 * 2 ^ 63) (Or.inr rfl)
    (fun k hk ↦ by omega) _ hn ?_ hpr.1 hpr.2
    (fun m _ ↦ natAbs_betaCoefCos_sub_le j) (mul_lt_of_succ_mul_lt hRb)
    (fun k hk ↦ Int.natAbs_coe_sub_coe_le_of_le (Nat.zero_le _) (hT.le_cb (by omega)))
  rw [approxEval_dθ_pressure (dataArray L M prRow), Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have hθ := hT.form_pressureDθ l hn
  simp only at hθ
  have hβ := betaCoefCos_sub (N := N) (M := M) (lit := lit) (m : ℕ) j
  rw [cast_dataArray, hθ, show betaModesOf N lit j 0 (2 * ↑m + 1) =
    ((betaCoefCos N M lit j m : ℝ) - betaBias M) / 2 ^ 62 by rw [hβ]; field_simp]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Exact.Residual
