/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.StageNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecDefs

/-!
# The stages, vectors and leaves of the November record at a mesh node: names and numbers

## Motivation

The bound (4.77) of arXiv:2509.25116v3 (p. 43) follows from statements about the five integer
rows of the row program at every mesh row of every field (`OpRowsNear`,
`ExactCert/OperatorRows/RowBound.lean`). The program builds the rows in three steps: 23 first
stages, 23 vectors of scalars, 27 leaves. To state how far each of them is from its exact
counterpart one has to name, for the record of the November data, the integers, the exact
values and the numbers. What are they?

## The idea

One definition for each object and each step, by cases over the index, so that every later
statement is about all stages, all vectors or all leaves at once.

* The entries of a first stage are those of `stageEntry` with the coefficient words of its
  family of modes at the node (`opStageRow`); the exact stages are the sums of the data
  against the modes (`opStageExact` for a field, `opProfExact` for the profile).
* The vectors are `OperatorKernel.vecRow` of the stages, the exact vectors `vecExact` and
  `profVecExact` of the exact stages.
* A leaf is a series of a vector on stored angular rows, rounded to the grid `2^-80` or moved
  up by `62` bits (`opLeafRow`).
* The numbers: the summed distance and size of a stage are those of the kernel checks of
  `StageSums.lean` and `StageSumsProfile.lean` at the field with the largest caps, which is the
  first one (`opStageErr`, `opStageSize`); for a vector they are powers of two above the
  numbers that the rules give (`opVecErr`, `opVecSize`); for a leaf the distance is `2^-36` for
  the six leaves that enter a row alone, with a factor `1` or `-1`, `2^-43` for the twenty
  rounded series and `0` for the row of `2 cos θ` (`opLeafEps`), and the size is the cap of the
  kernel check of the row over the grid of the leaf (`opLeafSize`).

The numbers were chosen with a rational model of the chain outside Lean. Nothing here depends
on that model: every inequality between these numbers is proved where it is used.

## Main results

Definitions only (one example: the November data).

* `opStageRow`, `opStageExact`, `opProfExact`, `opStageErr`, `opStageSize`: the 23 first stages.
* `opVecRow`, `opVecExact`, `opProfVecExact`, `opVecErr`, `opVecSize`: the 23 vectors.
* `opFieldSeries`, `opProfLam`, `opProfSeries`, `opLeafRow`, `opLeafEps`, `opLeafSize`: the 27
  leaves.

## Relations

`opKernel` (`Instance.lean`), `OperatorKernel.stagesOf`, `scalarsOf`, `leafList`
(`Exact/InverseResidual/OperatorRowPrograms.lean`), `stageEntry` (`StageSound.lean`),
`OperatorKernel.vecRow`, `vecExact`, `profVecExact` (`OperatorVecDefs.lean`), `opLeafCap`
(`NovemberOperator.lean`), `opLeafScale` (`OperatorRowSpec.lean`). The statements are in
`NodeStages.lean`, `NodeVectors.lean`, `LeafRounded.lean` and `LeafMoved.lean`; `OpLeafNear`
and `opRowsNear_of_leafRecords` (`RowNear.lean`) take `opLeafRow`, `opLeafEps` and
`opLeafSize`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.SpectralProfile (evenAngularEigenvalue betaBias betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.Determinant (profRow sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual (fieldRow evenMode evenModeDeriv evenModeDeriv2
  evenModeQuot pressModeDeriv cosQuotMode)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDSinNegO betaCoefDCO)

/-! ### The first stages -/

/-- **The integer entries of the first stage `s` of the record at the node `a`**: the entries
of `stageEntry` on the rows of its source with the coefficient words of its family of modes,
in the order of `OperatorKernel.stagesOf`. The two stages of the pressure carry the sign of
the operator field. Zero past the 23rd. -/
def opStageRow (a s : ℕ) : ℕ → ℤ :=
  match s with
  | 0 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefSinE opKernel.N opKernel.M opKernel.lit a) opKernel.rad
  | 1 => stageEntry 1 opKernel.w (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.r
      (betaCoefSinE opKernel.N opKernel.M opKernel.lit a) opKernel.pol
  | 2 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefSinE opKernel.N opKernel.M opKernel.lit a) opKernel.sw
  | 3 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefDCosE opKernel.N opKernel.M opKernel.lit a) opKernel.rad
  | 4 => stageEntry 1 opKernel.w (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.r
      (betaCoefDCosE opKernel.N opKernel.M opKernel.lit a) opKernel.pol
  | 5 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefDCosE opKernel.N opKernel.M opKernel.lit a) opKernel.sw
  | 6 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefDDSinE opKernel.N opKernel.M opKernel.lit a) opKernel.rad
  | 7 => stageEntry 1 opKernel.w (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.r
      (betaCoefDDSinE opKernel.N opKernel.M opKernel.lit a) opKernel.pol
  | 8 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefDDSinE opKernel.N opKernel.M opKernel.lit a) opKernel.sw
  | 9 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefQE opKernel.N opKernel.M opKernel.lit a) opKernel.rad
  | 10 => stageEntry 1 opKernel.w (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.r
      (betaCoefQE opKernel.N opKernel.M opKernel.lit a) opKernel.pol
  | 11 => stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
      (betaCoefQE opKernel.N opKernel.M opKernel.lit a) opKernel.sw
  | 12 => fun k ↦ -stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.rp
      (betaCoefDSinNegO opKernel.N opKernel.M opKernel.lit a) opKernel.pr k
  | 13 => fun k ↦ -stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.rp
      (betaCoefDCO opKernel.N opKernel.M opKernel.lit a) opKernel.pr k
  | 14 => stageEntry 484 opKernel.wt (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.rt
      (betaCoefCosT opKernel.N opKernel.M opKernel.lit a) (opKernel.tab 0)
  | 15 => stageEntry 484 opKernel.wt (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.rt
      (betaCoefCosT opKernel.N opKernel.M opKernel.lit a) (opKernel.tab 1)
  | 16 => stageEntry 484 opKernel.wt (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.rt
      (betaCoefCosT opKernel.N opKernel.M opKernel.lit a) (opKernel.tab 2)
  | 17 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rq
      (betaCoefSin opKernel.N opKernel.N₁ opKernel.lit a) opKernel.prad
  | 18 => stageEntry 1 opKernel.v opKernel.N₁ ((2 * opKernel.N₁ + 4) * betaBias opKernel.N₁)
      opKernel.rq (polTransposed (betaCoefSin opKernel.N opKernel.N₁ opKernel.lit a)
        (betaBias opKernel.N₁) opKernel.N₁) opKernel.prad
  | 19 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rs
      (betaCoefSin opKernel.N opKernel.N₁ opKernel.lit a) opKernel.psw
  | 20 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rq
      (betaCoefDCos opKernel.N opKernel.N₁ opKernel.lit a) opKernel.prad
  | 21 => stageEntry 1 opKernel.v opKernel.N₁ ((2 * opKernel.N₁ + 4) * betaBias opKernel.N₁)
      opKernel.rq (polTransposed (betaCoefDCos opKernel.N opKernel.N₁ opKernel.lit a)
        (betaBias opKernel.N₁) opKernel.N₁) opKernel.prad
  | 22 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rs
      (betaCoefDCos opKernel.N opKernel.N₁ opKernel.lit a) opKernel.psw
  | _ => fun _ ↦ 0

/-- **The exact first stage `s < 17` of the field `j` at the angle `β`**, at the 150 columns:
the radial, polar (times `4 μ_l`) and swirl coefficients against the even modes, their first
and second derivatives and their quotients by `sin β` (`0` to `11`); the pressure of the
operator field against the derivative of its modes and against their quotients by `cos β`
(`12`, `13`); `22²` times the three components of the stored table against `cos 2mβ` (`14`
to `16`). Zero from the 17th on. -/
def opStageExact (j : Fin 18) (β : ℝ) (s : ℕ) : Fin 150 → ℝ :=
  match s with
  | 0 => fun l ↦ fieldRow (operatorEven j) 0 evenMode l β
  | 1 => fun l ↦ 4 * evenAngularEigenvalue l * fieldRow (operatorEven j) 1 evenMode l β
  | 2 => fun l ↦ fieldRow (operatorEven j) 2 evenMode l β
  | 3 => fun l ↦ fieldRow (operatorEven j) 0 evenModeDeriv l β
  | 4 => fun l ↦ 4 * evenAngularEigenvalue l * fieldRow (operatorEven j) 1 evenModeDeriv l β
  | 5 => fun l ↦ fieldRow (operatorEven j) 2 evenModeDeriv l β
  | 6 => fun l ↦ fieldRow (operatorEven j) 0 evenModeDeriv2 l β
  | 7 => fun l ↦ 4 * evenAngularEigenvalue l * fieldRow (operatorEven j) 1 evenModeDeriv2 l β
  | 8 => fun l ↦ fieldRow (operatorEven j) 2 evenModeDeriv2 l β
  | 9 => fun l ↦ fieldRow (operatorEven j) 0 evenModeQuot l β
  | 10 => fun l ↦ 4 * evenAngularEigenvalue l * fieldRow (operatorEven j) 1 evenModeQuot l β
  | 11 => fun l ↦ fieldRow (operatorEven j) 2 evenModeQuot l β
  | 12 => fun l ↦ EvenResidual.pressRow (operatorEven j) pressModeDeriv l β
  | 13 => fun l ↦ EvenResidual.pressRow (operatorEven j) cosQuotMode l β
  | 14 => fun l ↦ (operatorEven j).scale ^ 2 * ∑ m : Fin (300 + 1),
      tableCoeffs inverseTableLayout inverseTableRow j 0 m l * Real.cos (2 * m * β)
  | 15 => fun l ↦ (operatorEven j).scale ^ 2 * ∑ m : Fin (300 + 1),
      tableCoeffs inverseTableLayout inverseTableRow j 1 m l * Real.cos (2 * m * β)
  | 16 => fun l ↦ (operatorEven j).scale ^ 2 * ∑ m : Fin (300 + 1),
      tableCoeffs inverseTableLayout inverseTableRow j 2 m l * Real.cos (2 * m * β)
  | _ => fun _ ↦ 0

/-- **The exact first stage `17 ≤ s < 23` of the profile at the angle `β`**, at the 350
columns: the radial, polar (times `-2 μ_l`) and swirl coefficients against the sine modes
(`17, 18, 19`) and their derivatives (`20, 21, 22`). Zero elsewhere. -/
def opProfExact (β : ℝ) (s : ℕ) : Fin 350 → ℝ :=
  match s with
  | 17 => fun l ↦ profRow profile 0 sinMode l β
  | 18 => fun l ↦ -(2 * evenAngularEigenvalue l) * profRow profile 1 sinMode l β
  | 19 => fun l ↦ profRow profile 2 sinMode l β
  | 20 => fun l ↦ profRow profile 0 sinModeDeriv l β
  | 21 => fun l ↦ -(2 * evenAngularEigenvalue l) * profRow profile 1 sinModeDeriv l β
  | 22 => fun l ↦ profRow profile 2 sinModeDeriv l β
  | _ => fun _ ↦ 0

/-- **The summed distance of the first stage `s`** from the exact stage on the grid `2^-80`,
for every field and every node: the cap of the kernel check of its rows and weights at the
first field over `2^165` (fields), `484` times it over `2^102` (tables), over `2^182`
(profile), plus the rounding of the columns; for the profile `2^-72` covers the rounding and
the distance `2^-120` of its stored rows. The exponents are `103 + 62`, `40 + 62` and
`120 + 62`: the grid of the data and the grid `2^-62` of the words of the modes. Zero past the
23rd. -/
def opStageErr (s : ℕ) : ℝ :=
  match s with
  | 0 => 36 / 2 ^ 66 + 150 / 2 ^ 81
  | 1 => 36 / 2 ^ 60 + 150 / 2 ^ 81
  | 2 => 34 / 2 ^ 72 + 150 / 2 ^ 81
  | 3 => 36 / 2 ^ 61 + 150 / 2 ^ 81
  | 4 => 63 / 2 ^ 55 + 150 / 2 ^ 81
  | 5 => 33 / 2 ^ 67 + 150 / 2 ^ 81
  | 6 => 63 / 2 ^ 56 + 150 / 2 ^ 81
  | 7 => 39 / 2 ^ 48 + 150 / 2 ^ 81
  | 8 => 36 / 2 ^ 61 + 150 / 2 ^ 81
  | 9 => 36 / 2 ^ 61 + 150 / 2 ^ 81
  | 10 => 63 / 2 ^ 55 + 150 / 2 ^ 81
  | 11 => 33 / 2 ^ 67 + 150 / 2 ^ 81
  | 12 => 59 / 2 ^ 61 + 150 / 2 ^ 81
  | 13 => 59 / 2 ^ 61 + 150 / 2 ^ 81
  | 14 => 484 * (42 / 2 ^ 69) + 150 / 2 ^ 81
  | 15 => 484 * (37 / 2 ^ 70) + 150 / 2 ^ 81
  | 16 => 484 * (52 / 2 ^ 73) + 150 / 2 ^ 81
  | 17 => 41 / 2 ^ 60 + 1 / 2 ^ 72
  | 18 => 39 / 2 ^ 56 + 1 / 2 ^ 72
  | 19 => 52 / 2 ^ 63 + 1 / 2 ^ 72
  | 20 => 63 / 2 ^ 57 + 1 / 2 ^ 72
  | 21 => 36 / 2 ^ 51 + 1 / 2 ^ 72
  | 22 => 56 / 2 ^ 61 + 1 / 2 ^ 72
  | _ => 0

/-- **The summed size of the exact first stage `s`**, for every field and every node: the cap
of the kernel check at the first field over `2^103` (fields), `484` times it over `2^40`
(tables), over `2^120` plus `1` for the distance of the stored rows (profile). Zero past the
23rd. -/
def opStageSize (s : ℕ) : ℝ :=
  match s with
  | 0 => 36 / 2 ^ 4
  | 1 => 36 * 2 ^ 2
  | 2 => 34 / 2 ^ 10
  | 3 => 36 * 2 ^ 1
  | 4 => 63 * 2 ^ 7
  | 5 => 33 / 2 ^ 5
  | 6 => 63 * 2 ^ 6
  | 7 => 39 * 2 ^ 14
  | 8 => 36 * 2 ^ 1
  | 9 => 36 * 2 ^ 1
  | 10 => 63 * 2 ^ 7
  | 11 => 33 / 2 ^ 5
  | 12 => 59 * 2 ^ 1
  | 13 => 59 * 2 ^ 1
  | 14 => 484 * (42 / 2 ^ 7)
  | 15 => 484 * (37 / 2 ^ 8)
  | 16 => 484 * (52 / 2 ^ 11)
  | 17 => 41 * 2 ^ 2 + 1
  | 18 => 39 * 2 ^ 6 + 1
  | 19 => 52 / 2 ^ 1 + 1
  | 20 => 63 * 2 ^ 5 + 1
  | 21 => 36 * 2 ^ 11 + 1
  | 22 => 56 * 2 ^ 1 + 1
  | _ => 0

/-! ### The vectors of scalars -/

/-- The integer entries of the vector `v` of scalars of the record at the node `a`:
`OperatorKernel.vecRow` of the entries of its first stages. -/
def opVecRow (a v : ℕ) : ℕ → ℤ := opKernel.vecRow a (opStageRow a) v

/-- The exact vector `v < 17` of scalars of the field `j` at the angle `β`: `vecExact` of its
exact first stages. -/
def opVecExact (j : Fin 18) (β : ℝ) (v : ℕ) : Fin 150 → ℝ :=
  vecExact (operatorEven j).scale (Real.sin β) (Real.cos β) (opStageExact j β) v

/-- The exact vector `17 ≤ v < 23` of scalars of the profile at the angle `β`: `profVecExact`
of its exact first stages. -/
def opProfVecExact (β : ℝ) (v : ℕ) : Fin 350 → ℝ :=
  profVecExact (Real.sin β) (Real.cos β) (opProfExact β) v

/-- **The summed distance of the vector `v`** from the exact vector on the grid `2^-80`, for
every field and every node: a power of two above `vecErr` of the numbers of the stages. For
`v ≥ 23` the value is `1`; it is not used. -/
def opVecErr (v : ℕ) : ℝ :=
  1 / 2 ^ List.getD [60, 54, 66, 54, 47, 60, 45, 54, 38, 47, 51, 60, 54, 55, 58, 52, 55, 54, 50,
    57, 49, 44, 53] v 0

/-- **The summed size of the exact vector `v`**, for every field and every node: a power of
two above `vecSize` of the sizes of the stages. For `v ≥ 23` the value is `1`; it is not
used. -/
def opVecSize (v : ℕ) : ℝ :=
  2 ^ List.getD [2, 8, 0, 7, 14, 1, 15, 7, 22, 14, 9, 1, 8, 7, 4, 8, 7, 8, 12, 5, 12, 17, 8] v 0

/-! ### The leaves -/

/-- The series of the vector `v` of the field `j` at the node `a` on the stored angular rows
of the family `f` of the fields, before any rounding: at the slot `k` the sum over the 150
columns of the entry of the vector times the entry of the row. -/
def opFieldSeries (a v f j k : ℕ) : ℤ :=
  ∑ c ∈ range 150, opVecRow a v (150 * j + c) * signedSlot 224 k (opKernel.lam f c)

/-- The entry `k` of the stored angular row of the column `c` of the family `f` of the
profile, as a signed integer on the grid `2^-80`. -/
def opProfLam (f c k : ℕ) : ℤ := signedSlot 224 k (opKernel.plam f c)

/-- The series of the vector `v` of the profile at the node `a` on the stored angular rows of
the family `f` of the profile, before any rounding: at the slot `k` the sum over the 350
columns. -/
def opProfSeries (a v f k : ℕ) : ℤ := ∑ c ∈ range 350, opVecRow a v c * opProfLam f c k

/-- **The integer entries of the leaf `l` of the field `j` at the node `a`**, in the order of
`OperatorKernel.leafList`: the field-only leaves `0, 1, 2` (two series, moved up by `62`
bits), the rounded series `3` to `12` of the field and `13` to `22` of the profile, the row
`(1, 0, 1)` of `2 cos θ` (`23`) and the three leaves of the table (`24, 25, 26`, one series
moved up). Zero past the 27th. -/
def opLeafRow (a j l : ℕ) : ℕ → ℤ :=
  match l with
  | 0 => fun k ↦ 2 ^ 62 * (opFieldSeries a 6 0 j k + opFieldSeries a 7 2 j k)
  | 1 => fun k ↦ 2 ^ 62 * (opFieldSeries a 8 3 j k + opFieldSeries a 9 5 j k)
  | 2 => fun k ↦ 2 ^ 62 * (opFieldSeries a 10 6 j k + opFieldSeries a 11 9 j k)
  | 3 => fun k ↦ (opFieldSeries a 0 0 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 4 => fun k ↦ (opFieldSeries a 1 3 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 5 => fun k ↦ (opFieldSeries a 2 6 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 6 => fun k ↦ (opFieldSeries a 3 0 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 7 => fun k ↦ (opFieldSeries a 4 3 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 8 => fun k ↦ (opFieldSeries a 5 6 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 9 => fun k ↦ (opFieldSeries a 0 1 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 10 => fun k ↦ (opFieldSeries a 1 4 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 11 => fun k ↦ (opFieldSeries a 2 7 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 12 => fun k ↦ (opFieldSeries a 2 8 j k + 2 ^ (80 - 1)) / 2 ^ 80
  | 13 => fun k ↦ (opProfSeries a 17 0 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 14 => fun k ↦ (opProfSeries a 18 2 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 15 => fun k ↦ (opProfSeries a 19 4 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 16 => fun k ↦ (opProfSeries a 20 0 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 17 => fun k ↦ (opProfSeries a 21 2 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 18 => fun k ↦ (opProfSeries a 22 4 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 19 => fun k ↦ (opProfSeries a 17 1 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 20 => fun k ↦ (opProfSeries a 18 3 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 21 => fun k ↦ (opProfSeries a 19 5 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 22 => fun k ↦ (opProfSeries a 19 6 k + 2 ^ (80 - 1)) / 2 ^ 80
  | 23 => fun k ↦ if k = 0 ∨ k = 2 then 1 else 0
  | 24 => fun k ↦ 2 ^ 62 * opFieldSeries a 12 10 j k
  | 25 => fun k ↦ 2 ^ 62 * opFieldSeries a 13 11 j k
  | 26 => fun k ↦ 2 ^ 62 * opFieldSeries a 14 6 j k
  | _ => fun _ ↦ 0

/-- **The distance of the leaf `l`** from the exact leaf over its grid, in the sum of
absolute values, for every field and every node: `2^-36` for the field-only leaves `0, 1, 2`
and the leaves `24, 25, 26` of the table, `2^-43` for the rounded series `3` to `22`, and `0`
for the row of `2 cos θ`. Past the 27th the value is `2^-36`; only its sign is used there. -/
def opLeafEps (l : ℕ) : ℝ :=
  if l ≤ 2 then 1 / 2 ^ 36 else if l ≤ 22 then 1 / 2 ^ 43 else if l = 23 then 0 else 1 / 2 ^ 36

/-- **The size of the leaf `l`** over its grid, in the sum of absolute values: the cap
`opLeafCap l` of the kernel check of the row over `2 ^ opLeafScale l`. -/
def opLeafSize (l : ℕ) : ℝ := (opLeafCap l : ℝ) / 2 ^ opLeafScale l

end NavierStokes.Nonuniqueness.Exact.November
