/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowPrograms
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.StageSound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafSpec
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageSlots
public import Upstream.SymLean.Numerics.PackedBlocks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The first stages of the row program of a stored odd field as packed rows

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of the stored odd fields of Hou, Wang and
Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) forms at a node seventeen first stages of the
fields: twelve rounded sums of data rows against numbers of mode families, two stages of the
stored pressure and three stages of the eigenvalue term. The vectors of scalars and the leaves
of the program read them slot by slot. Which packed rows are these stages, entry by entry, and
under which fits?

## The idea

The stage of one field is one `opStage`: the packed row of the rounded sums `stageEntry`, when
the sums fit their slots (`opStage_eq_zPack`). The program forms the stage of every field and
adds them up, the stage of the field `j` moved up by `150 j` slots. Signed rows side by side
are one packed row (`zSum_zUp_eq_zPack`), so the stage of all fields is the packed row whose
entry `150 j + l` is the entry `l` of the stage of the field `j` (`blockEntry`).

The polar stage is minus such a row. The stage `13` is `22` times one. The stage `12` and the
three stages of the eigenvalue term are a row times an integer constant, rounded by `62` bits
in place (`roundedProduct`); this needs the products to fit the slots with the rounding offset.

The statements are for the forms of the program that take the numbers of the two mode families
as arguments (`stageFrom`, `pressFrom`, `eigenFrom`, `stageListFrom`). The stages at a node are
the case of the numbers of the node.

## Main results

* `blockEntry`, `blockEntry_mul_add`, `zSum_zUp_opStage_eq_zPack` (scope: all widths, all
  numbers of fields, all data rows, all numbers): the first stages of several fields side by
  side.
* `roundedProduct` (all integers): the entries of a row times a constant, rounded by `62` bits.
* `RowKernel.stageOfEntry`, `stageOf_eq_zPack` (all records with 150 columns, all sources, all
  numbers): `stageOf` as a packed row.
* `RowKernel.stageFromEntry`, `stageFrom_zero_eq_zPack`, `stageFrom_one_eq_zPack`,
  `stageFrom_two_eq_zPack`, `RowKernel.pressFromEntry`, `pressFrom_eq_zPack`,
  `eigenFrom_zPack` (all records, all numbers of the two families): the stages of the three
  sources, of the pressure and of the eigenvalue term as packed rows.
* `RowKernel.stageRowFrom`, `RowKernel.StageFits`, `stageListFrom_getD_eq_zPack` (all records
  with 150 columns, all nodes, all numbers of the two families under the five transforms): the
  integer entries of the seventeen stages of the fields, the fits they need, and the entries
  `s < 17` of the list of stages as packed rows.
* `fieldStage_zero_eq_zPack`, `fieldStage_one_eq_zPack`, `fieldStage_two_eq_zPack`,
  `stageList_getD_eq_zPack`: the stages of the three sources and the list of stages at the
  numbers of a node.

## Relations

`RowKernel.stageOf`, `stageFrom`, `pressFrom`, `eigenFrom`, `stageListFrom`, `fieldStage`,
`stageList` (`RowPrograms.lean`); `opStage_eq_zPack`, `stageEntry`,
`stageSum` (`Exact/InverseResidual/StageSound.lean`); `OperatorKernel.zRound_mul_zPack`
(`Exact/InverseResidual/OperatorLeafSpec.lean`); `OddFields.stageData`, `stageCount`,
`stageData_lt` (`Exact/OddFields/StageSlots.lean`); SymLean's `zPack_neg`, `zPack_smul` and the
staged `zSum_zUp_eq_zPack` (`Upstream/SymLean/Numerics/PackedBlocks.lean`). The even program
has one row for all fields, so its stages are single `opStage`s
(`OperatorKernel.fieldStage_zero_eq_zPack`, `Exact/InverseResidual/OperatorStageSound.lean`).
The entries `17` to `22` of the list are the stages of the profile of the even program
(`OperatorKernel.profStage_zero_eq_zPack` and its companions). What the entries stand for is in
`StageExact.lean` and `StageNear.lean` of this folder; the fits come from checks of the data
rows in `StageFits.lean`.

## What stays open

The fits are hypotheses here (`RowKernel.StageFits`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)
open NavierStokes.Nonuniqueness.Exact.OddFields (stageData stageCount stageData_lt)

/-! ### First stages of several fields side by side -/

/-- The entry `q` of the first stages of several fields side by side, for the data rows
`data j` of the field `j`, each of `L` slots: the entry `q % L` of the first stage of the field
`q / L`. -/
def blockEntry (w L rows α r : ℕ) (coef : ℕ → ℕ) (data : ℕ → ℕ → ℕ) (q : ℕ) : ℤ :=
  stageEntry 1 w rows α r coef (data (q / L)) (q % L)

/-- The entry `L j + l`, `l < L`, of the first stages side by side is the entry `l` of the
first stage of the field `j`, for all widths, data rows and numbers. -/
theorem blockEntry_mul_add {w L rows α r : ℕ} {coef : ℕ → ℕ} {data : ℕ → ℕ → ℕ} (j : ℕ)
    {l : ℕ} (hl : l < L) :
    blockEntry w L rows α r coef data (L * j + l) = stageEntry 1 w rows α r coef (data j) l := by
  rw [blockEntry, Nat.mul_add_div (by omega : L > 0), Nat.div_eq_of_lt hl, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hl]

/-- **The first stages of several fields side by side are one packed row.** For `F` fields with
data rows `data j` below `2^(w L)`, `0 < L`, `r + 1 ≤ w` and sums that fit a slot of width `w`
with the rounding offset: the sum over `j < F` of the first stage of the field `j`, moved up by
`L j` slots, is the packed row of the entries `blockEntry`. For all numbers `coef` and every
bias. -/
theorem zSum_zUp_opStage_eq_zPack {w L F rows α r : ℕ} {coef : ℕ → ℕ} {data : ℕ → ℕ → ℕ}
    (hL : 0 < L) (hr : r + 1 ≤ w) (hdata : ∀ j < F, ∀ m < rows, data j m < 2 ^ (w * L))
    (hfit : ∀ j < F, ∀ l < L,
      |stageSum w rows α coef (data j) l| + 2 ^ (r - 1) < 2 ^ (w - 1)) :
    zSum F (fun j ↦ zUp w (L * j) (opStage w L rows α r coef (data j))) =
      zPack w (F * L) (blockEntry w L rows α r coef data) := by
  have h := zSum_zUp_eq_zPack hL w (F := F) (x := fun j ↦ opStage w L rows α r coef (data j))
    (c := fun j ↦ stageEntry 1 w rows α r coef (data j))
    fun j hj ↦ opStage_eq_zPack hr (hdata j hj) (hfit j hj)
  exact h

/-! ### A row times a constant, rounded -/

/-- The entry `q` of a row `x` of integers times an integer `C`, rounded from `2 ^ 62` to `1`:
the entries of `zRound w n 62 (C * zPack w n x)` when the products fit the slots. -/
def roundedProduct (C : ℤ) (x : ℕ → ℤ) (q : ℕ) : ℤ := (C * x q + 2 ^ (62 - 1)) / 2 ^ 62

namespace RowKernel

variable (K : RowKernel)

/-! ### The stage of a source of all fields -/

/-- The entry `q` of `K.stageOf c off coef`: the entry `q % L` of the first stage of the source
`c` of the field `q / L`, with `L = K.base.L` the number of columns of a field. -/
def stageOfEntry (c off : ℕ) (coef : ℕ → ℕ) : ℕ → ℤ :=
  blockEntry K.base.w K.base.L (stageCount K.base.M c) off K.base.r coef
    fun j ↦ stageData K.base.w K.base.M (K.rad j) (K.sw j) c

/-- The entry `L j + l`, `l < L`, of `K.stageOf c off coef` is the entry `l` of the first stage
of the source `c` of the field `j`, for every record. -/
theorem stageOfEntry_mul_add (c off : ℕ) (coef : ℕ → ℕ) (j : ℕ) {l : ℕ} (hl : l < K.base.L) :
    K.stageOfEntry c off coef (K.base.L * j + l) =
      stageEntry 1 K.base.w (stageCount K.base.M c) off K.base.r coef
        (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) l :=
  blockEntry_mul_add j hl

/-- **The stage of a source of all fields is a packed row.** For a record with 150 columns,
`K.base.r + 1 ≤ K.base.w`, radial and swirl rows below `2^(w · 150)` and sums of every field
that fit a slot with the rounding offset: `K.stageOf c off coef` is the packed row over
`K.base.nF` slots of the entries `K.stageOfEntry c off coef`. For every source `c`, every bias
and all numbers. -/
theorem stageOf_eq_zPack {c off : ℕ} {coef : ℕ → ℕ} (hL : K.base.L = 150)
    (hr : K.base.r + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M c) off coef
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) l| + 2 ^ (K.base.r - 1) <
        2 ^ (K.base.w - 1)) :
    K.stageOf c off coef = zPack K.base.w K.base.nF (K.stageOfEntry c off coef) := by
  have hL0 : 0 < K.base.L := by omega
  have hdata : ∀ j < K.base.F, ∀ m < stageCount K.base.M c,
      stageData K.base.w K.base.M (K.rad j) (K.sw j) c m < 2 ^ (K.base.w * K.base.L) :=
    fun j hj m hm ↦ by
      rw [hL]
      exact stageData_lt (hrad j hj) (hsw j hj) hm
  have hfit' : ∀ j < K.base.F, ∀ l < K.base.L,
      |stageSum K.base.w (stageCount K.base.M c) off coef
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) l| + 2 ^ (K.base.r - 1) <
        2 ^ (K.base.w - 1) := fun j hj l hl ↦ hfit j hj l (by omega)
  exact zSum_zUp_opStage_eq_zPack
    (data := fun j ↦ stageData K.base.w K.base.M (K.rad j) (K.sw j) c) hL0 hr hdata hfit'

/-! ### The stages of the three sources from the numbers of the two families -/

/-- The radial stage is the stage of the radial rows against the merged numbers. -/
theorem stageFrom_zero (cE cO : ℕ → ℕ) :
    K.stageFrom 0 cE cO = K.stageOf 0 (betaBiasE K.base.M) (mergedCoef K.base.M cE cO) := rfl

/-- The polar stage is minus the stage of the radial rows against the numbers `polarCoef` of
the transposed divergence stencil, at the bias `polarBias`. -/
theorem stageFrom_one (cE cO : ℕ → ℕ) :
    K.stageFrom 1 cE cO = -K.stageOf 1 (polarBias K.base.M) (polarCoef K.base.M cE cO) := rfl

/-- The swirl stage is the stage of the swirl rows against the numbers of the family of the
columns `l ≥ 1`. -/
theorem stageFrom_two (cE cO : ℕ → ℕ) :
    K.stageFrom 2 cE cO = K.stageOf 2 (betaBiasE K.base.M) cE := rfl

/-- The entries of `K.stageFrom c cE cO` for the three sources: the entries of the stage of
the radial rows against the merged numbers (`c = 0`), minus the entries of the stage of the
radial rows against `polarCoef` (`c = 1`), the entries of the stage of the swirl rows against
`cE` (every other `c`; the program has `c = 2`). -/
def stageFromEntry (c : ℕ) (cE cO : ℕ → ℕ) : ℕ → ℤ :=
  match c with
  | 0 => K.stageOfEntry 0 (betaBiasE K.base.M) (mergedCoef K.base.M cE cO)
  | 1 => fun q ↦ -K.stageOfEntry 1 (polarBias K.base.M) (polarCoef K.base.M cE cO) q
  | _ => K.stageOfEntry 2 (betaBiasE K.base.M) cE

/-- **The radial stage of all fields is a packed row**, under the fits of the sums of the
radial data rows against the merged numbers, for all numbers `cE`, `cO`. -/
theorem stageFrom_zero_eq_zPack {cE cO : ℕ → ℕ} (hL : K.base.L = 150)
    (hr : K.base.r + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 0) (betaBiasE K.base.M)
          (mergedCoef K.base.M cE cO) (stageData K.base.w K.base.M (K.rad j) (K.sw j) 0) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1)) :
    K.stageFrom 0 cE cO = zPack K.base.w K.base.nF (K.stageFromEntry 0 cE cO) := by
  rw [stageFrom_zero]
  exact K.stageOf_eq_zPack hL hr hrad hsw hfit

/-- **The polar stage of all fields is a packed row**: minus the entries of the stage of the
radial rows against `polarCoef`, under the fits of these sums, for all numbers `cE`, `cO`. -/
theorem stageFrom_one_eq_zPack {cE cO : ℕ → ℕ} (hL : K.base.L = 150)
    (hr : K.base.r + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 1) (polarBias K.base.M)
          (polarCoef K.base.M cE cO) (stageData K.base.w K.base.M (K.rad j) (K.sw j) 1) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1)) :
    K.stageFrom 1 cE cO = zPack K.base.w K.base.nF (K.stageFromEntry 1 cE cO) := by
  rw [stageFrom_one, K.stageOf_eq_zPack hL hr hrad hsw hfit]
  exact zPack_neg _ _ _

/-- **The swirl stage of all fields is a packed row**, under the fits of the sums of the swirl
rows against the numbers `cE`. -/
theorem stageFrom_two_eq_zPack {cE : ℕ → ℕ} (cO : ℕ → ℕ) (hL : K.base.L = 150)
    (hr : K.base.r + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 2) (betaBiasE K.base.M) cE
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 2) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1)) :
    K.stageFrom 2 cE cO = zPack K.base.w K.base.nF (K.stageFromEntry 2 cE cO) := by
  rw [stageFrom_two]
  exact K.stageOf_eq_zPack hL hr hrad hsw hfit

/-! ### The stage of the pressure, and the stage of the eigenvalue term -/

/-- The entry `q` of `K.pressFrom cE`: the entry `q % L` of the first stage of the pressure
rows of the field `q / L` against the numbers `cE`. -/
def pressFromEntry (cE : ℕ → ℕ) : ℕ → ℤ :=
  blockEntry K.base.w K.base.L K.base.M (betaBiasE K.base.M) K.base.rp cE K.pr

/-- The entry `L j + l`, `l < L`, of `K.pressFrom cE` is the entry `l` of the first stage of
the pressure rows of the field `j`, for every record. -/
theorem pressFromEntry_mul_add (cE : ℕ → ℕ) (j : ℕ) {l : ℕ} (hl : l < K.base.L) :
    K.pressFromEntry cE (K.base.L * j + l) =
      stageEntry 1 K.base.w K.base.M (betaBiasE K.base.M) K.base.rp cE (K.pr j) l :=
  blockEntry_mul_add j hl

/-- **The stage of the pressure of all fields is a packed row.** For `K.base.rp + 1 ≤ K.base.w`,
pressure rows below `2^(w L)` and sums of every field that fit a slot with the rounding offset:
`K.pressFrom cE` is the packed row of the entries `K.pressFromEntry cE`. For every record with
`0 < K.base.L` and all numbers `cE`. -/
theorem pressFrom_eq_zPack {cE : ℕ → ℕ} (hL : 0 < K.base.L) (hrp : K.base.rp + 1 ≤ K.base.w)
    (hpr : ∀ j < K.base.F, ∀ m < K.base.M, K.pr j m < 2 ^ (K.base.w * K.base.L))
    (hfit : ∀ j < K.base.F, ∀ l < K.base.L,
      |stageSum K.base.w K.base.M (betaBiasE K.base.M) cE (K.pr j) l| + 2 ^ (K.base.rp - 1) <
        2 ^ (K.base.w - 1)) :
    K.pressFrom cE = zPack K.base.w K.base.nF (K.pressFromEntry cE) :=
  zSum_zUp_opStage_eq_zPack (data := K.pr) hL hrp hpr hfit

/-- **The stage of the eigenvalue term at a packed row.** For `62 + 1 ≤ K.base.w` and products
`eigenConst a * x q` that fit a slot with the rounding offset: `K.eigenFrom a` of the packed
row of `x` is the packed row of the products rounded by `62` bits. For every record, node and
row of integers. -/
theorem eigenFrom_zPack (a : ℕ) {x : ℕ → ℤ} (hw : 62 + 1 ≤ K.base.w)
    (hfit : ∀ q < K.base.nF, |K.eigenConst a * x q| + 2 ^ (62 - 1) < 2 ^ (K.base.w - 1)) :
    K.eigenFrom a (zPack K.base.w K.base.nF x) =
      zPack K.base.w K.base.nF (roundedProduct (K.eigenConst a) x) :=
  OperatorKernel.zRound_mul_zPack (K.eigenConst a) hw hfit

/-! ### The seventeen stages of the fields -/

/-- **The integer entries of the seventeen first stages of the fields** at the node `a`, from
the numbers `cE t`, `cO t` of the two families under the five transforms `t`: the stages of the
three sources for `t < 4` (`s = 3 t + c`), `22 cos β` times the stage of the derivative of the
pressure, rounded (`12`), `22` times the stage of the pressure (`13`), and the node constant of
the eigenvalue term times the stages of the quotient by `cos β`, rounded (`14, 15, 16`). Zero
past the 17th. -/
def stageRowFrom (a : ℕ) (cE cO : ℕ → ℕ → ℕ) (s : ℕ) : ℕ → ℤ :=
  match s with
  | 0 => K.stageFromEntry 0 (cE 0) (cO 0)
  | 1 => K.stageFromEntry 1 (cE 0) (cO 0)
  | 2 => K.stageFromEntry 2 (cE 0) (cO 0)
  | 3 => K.stageFromEntry 0 (cE 1) (cO 1)
  | 4 => K.stageFromEntry 1 (cE 1) (cO 1)
  | 5 => K.stageFromEntry 2 (cE 1) (cO 1)
  | 6 => K.stageFromEntry 0 (cE 2) (cO 2)
  | 7 => K.stageFromEntry 1 (cE 2) (cO 2)
  | 8 => K.stageFromEntry 2 (cE 2) (cO 2)
  | 9 => K.stageFromEntry 0 (cE 3) (cO 3)
  | 10 => K.stageFromEntry 1 (cE 3) (cO 3)
  | 11 => K.stageFromEntry 2 (cE 3) (cO 3)
  | 12 => roundedProduct (22 * K.base.cosB a) (K.pressFromEntry (cE 1))
  | 13 => fun q ↦ 22 * K.pressFromEntry (cE 0) q
  | 14 => roundedProduct (K.eigenConst a) (K.stageFromEntry 0 (cE 4) (cO 4))
  | 15 => roundedProduct (K.eigenConst a) (K.stageFromEntry 1 (cE 4) (cO 4))
  | 16 => roundedProduct (K.eigenConst a) (K.stageFromEntry 2 (cE 4) (cO 4))
  | _ => fun _ ↦ 0

/-- **The fits of the seventeen first stages of the fields** at the node `a` with the numbers
`cE t`, `cO t`. The sums of the stages of the three sources under the five transforms and of
the two stages of the pressure fit a slot of width `K.base.w` with the rounding offset, for
every field and column. The products of the node constant of the eigenvalue term with the
entries of the stages of the quotient by `cos β`, and of `22 cos β` with the entries of the
stage of the derivative of the pressure, fit a slot with the rounding offset of `62` bits. -/
structure StageFits (a : ℕ) (cE cO : ℕ → ℕ → ℕ) : Prop where
  /-- The sums of the radial stages. -/
  rad : ∀ t < 5, ∀ j < K.base.F, ∀ l < 150,
    |stageSum K.base.w (stageCount K.base.M 0) (betaBiasE K.base.M)
        (mergedCoef K.base.M (cE t) (cO t))
        (stageData K.base.w K.base.M (K.rad j) (K.sw j) 0) l| + 2 ^ (K.base.r - 1) <
      2 ^ (K.base.w - 1)
  /-- The sums of the polar stages. -/
  pol : ∀ t < 5, ∀ j < K.base.F, ∀ l < 150,
    |stageSum K.base.w (stageCount K.base.M 1) (polarBias K.base.M)
        (polarCoef K.base.M (cE t) (cO t))
        (stageData K.base.w K.base.M (K.rad j) (K.sw j) 1) l| + 2 ^ (K.base.r - 1) <
      2 ^ (K.base.w - 1)
  /-- The sums of the swirl stages. -/
  sw : ∀ t < 5, ∀ j < K.base.F, ∀ l < 150,
    |stageSum K.base.w (stageCount K.base.M 2) (betaBiasE K.base.M) (cE t)
        (stageData K.base.w K.base.M (K.rad j) (K.sw j) 2) l| + 2 ^ (K.base.r - 1) <
      2 ^ (K.base.w - 1)
  /-- The sums of the two stages of the pressure. -/
  press : ∀ t < 2, ∀ j < K.base.F, ∀ l < 150,
    |stageSum K.base.w K.base.M (betaBiasE K.base.M) (cE t) (K.pr j) l| +
      2 ^ (K.base.rp - 1) < 2 ^ (K.base.w - 1)
  /-- The products of the stages of the eigenvalue term. -/
  eigen : ∀ c < 3, ∀ q < K.base.nF,
    |K.eigenConst a * K.stageFromEntry c (cE 4) (cO 4) q| + 2 ^ (62 - 1) < 2 ^ (K.base.w - 1)
  /-- The products of the stage `12`. -/
  cosPress : ∀ q < K.base.nF,
    |22 * K.base.cosB a * K.pressFromEntry (cE 1) q| + 2 ^ (62 - 1) < 2 ^ (K.base.w - 1)

/-- **The seventeen first stages of the fields as packed rows.** For a record with 150
columns, `K.base.r + 1 ≤ K.base.w`, `K.base.rp + 1 ≤ K.base.w`, `62 + 1 ≤ K.base.w`, data rows
below `2^(w · 150)` and the fits `StageFits`: the entry `s < 17` of `K.stageListFrom a cE cO`
is the packed row over `K.base.nF` slots of the integers `K.stageRowFrom a cE cO s`. For every
node `a` and all numbers `cE t`, `cO t`. -/
theorem stageListFrom_getD_eq_zPack {a : ℕ} {cE cO : ℕ → ℕ → ℕ} (hL : K.base.L = 150)
    (hr : K.base.r + 1 ≤ K.base.w) (hrp : K.base.rp + 1 ≤ K.base.w) (hw : 62 + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hpr : ∀ j < K.base.F, ∀ m < K.base.M, K.pr j m < 2 ^ (K.base.w * 150))
    (hfit : K.StageFits a cE cO) {s : ℕ} (hs : s < 17) :
    (K.stageListFrom a cE cO).getD s 0 =
      zPack K.base.w K.base.nF (K.stageRowFrom a cE cO s) := by
  have h0 : ∀ t < 5, K.stageFrom 0 (cE t) (cO t) =
      zPack K.base.w K.base.nF (K.stageFromEntry 0 (cE t) (cO t)) := fun t ht ↦
    K.stageFrom_zero_eq_zPack hL hr hrad hsw (hfit.rad t ht)
  have h1 : ∀ t < 5, K.stageFrom 1 (cE t) (cO t) =
      zPack K.base.w K.base.nF (K.stageFromEntry 1 (cE t) (cO t)) := fun t ht ↦
    K.stageFrom_one_eq_zPack hL hr hrad hsw (hfit.pol t ht)
  have h2 : ∀ t < 5, K.stageFrom 2 (cE t) (cO t) =
      zPack K.base.w K.base.nF (K.stageFromEntry 2 (cE t) (cO t)) := fun t ht ↦
    K.stageFrom_two_eq_zPack (cO t) hL hr hrad hsw (hfit.sw t ht)
  have hp : ∀ t < 2, K.pressFrom (cE t) =
      zPack K.base.w K.base.nF (K.pressFromEntry (cE t)) := fun t ht ↦
    K.pressFrom_eq_zPack (by omega) hrp
      (fun j hj m hm ↦ by
        rw [hL]
        exact hpr j hj m hm)
      fun j hj l hl ↦ hfit.press t ht j hj l (by omega)
  interval_cases s
  · exact h0 0 (by norm_num)
  · exact h1 0 (by norm_num)
  · exact h2 0 (by norm_num)
  · exact h0 1 (by norm_num)
  · exact h1 1 (by norm_num)
  · exact h2 1 (by norm_num)
  · exact h0 2 (by norm_num)
  · exact h1 2 (by norm_num)
  · exact h2 2 (by norm_num)
  · exact h0 3 (by norm_num)
  · exact h1 3 (by norm_num)
  · exact h2 3 (by norm_num)
  · change zRound K.base.w K.base.nF 62
      (Int.mul (22 * K.base.cosB a) (K.pressFrom (cE 1))) = _
    rw [hp 1 (by norm_num)]
    exact OperatorKernel.zRound_mul_zPack (22 * K.base.cosB a) hw hfit.cosPress
  · change 22 * K.pressFrom (cE 0) = _
    rw [hp 0 (by norm_num)]
    exact zPack_smul _ _ _ _
  · change K.eigenFrom a (K.stageFrom 0 (cE 4) (cO 4)) = _
    rw [h0 4 (by norm_num)]
    exact K.eigenFrom_zPack a hw (hfit.eigen 0 (by norm_num))
  · change K.eigenFrom a (K.stageFrom 1 (cE 4) (cO 4)) = _
    rw [h1 4 (by norm_num)]
    exact K.eigenFrom_zPack a hw (hfit.eigen 1 (by norm_num))
  · change K.eigenFrom a (K.stageFrom 2 (cE 4) (cO 4)) = _
    rw [h2 4 (by norm_num)]
    exact K.eigenFrom_zPack a hw (hfit.eigen 2 (by norm_num))

/-! ### The stages at a node -/

/-- The radial stage at the node `a` under the transform `t` as a packed row:
`stageFrom_zero_eq_zPack` at the numbers of the node. -/
theorem fieldStage_zero_eq_zPack (a t : ℕ) (hL : K.base.L = 150) (hr : K.base.r + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 0) (betaBiasE K.base.M)
          (mergedCoef K.base.M (K.laterCoef a t) (K.firstCoef a t))
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 0) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1)) :
    K.fieldStage a 0 t =
      zPack K.base.w K.base.nF (K.stageFromEntry 0 (K.laterCoef a t) (K.firstCoef a t)) :=
  K.stageFrom_zero_eq_zPack hL hr hrad hsw hfit

/-- The polar stage at the node `a` under the transform `t` as a packed row:
`stageFrom_one_eq_zPack` at the numbers of the node. -/
theorem fieldStage_one_eq_zPack (a t : ℕ) (hL : K.base.L = 150) (hr : K.base.r + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 1) (polarBias K.base.M)
          (polarCoef K.base.M (K.laterCoef a t) (K.firstCoef a t))
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 1) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1)) :
    K.fieldStage a 1 t =
      zPack K.base.w K.base.nF (K.stageFromEntry 1 (K.laterCoef a t) (K.firstCoef a t)) :=
  K.stageFrom_one_eq_zPack hL hr hrad hsw hfit

/-- The swirl stage at the node `a` under the transform `t` as a packed row:
`stageFrom_two_eq_zPack` at the numbers of the node. -/
theorem fieldStage_two_eq_zPack (a t : ℕ) (hL : K.base.L = 150) (hr : K.base.r + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 2) (betaBiasE K.base.M) (K.laterCoef a t)
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 2) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1)) :
    K.fieldStage a 2 t =
      zPack K.base.w K.base.nF (K.stageFromEntry 2 (K.laterCoef a t) (K.firstCoef a t)) :=
  K.stageFrom_two_eq_zPack (K.firstCoef a t) hL hr hrad hsw hfit

/-- **The seventeen first stages of the fields at a node as packed rows**:
`stageListFrom_getD_eq_zPack` at the numbers `laterCoef a`, `firstCoef a` of the node. -/
theorem stageList_getD_eq_zPack {a : ℕ} (hL : K.base.L = 150) (hr : K.base.r + 1 ≤ K.base.w)
    (hrp : K.base.rp + 1 ≤ K.base.w) (hw : 62 + 1 ≤ K.base.w)
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hpr : ∀ j < K.base.F, ∀ m < K.base.M, K.pr j m < 2 ^ (K.base.w * 150))
    (hfit : K.StageFits a (K.laterCoef a) (K.firstCoef a)) {s : ℕ} (hs : s < 17) :
    (K.stageList a).getD s 0 =
      zPack K.base.w K.base.nF (K.stageRowFrom a (K.laterCoef a) (K.firstCoef a) s) :=
  K.stageListFrom_getD_eq_zPack hL hr hrp hw hrad hsw hpr hfit hs

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
