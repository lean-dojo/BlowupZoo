/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVelFamily
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.NumberMonotone
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularNear
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataCaps
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCaps
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataCaps
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.Records
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.NodeVectors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The numbers of the rows of the residual for the three families of the November data

## Motivation

The soundness theorem of the row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd
field of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) takes four facts
about numbers for the record of a field (`RowKernel.residualRowsNear`,
`Exact/OddPrograms/ProgramSound.lean`): a distance `ε₁ i` of each of the 27 leaves, a size
`S i` of each leaf, a bound `E'` of the error of a row and a bound `2 ^ g'` of an entry of a
row. The November data have three families of fields: the eigenfunction, the 25 odd inverse
fields and the trial. Which numbers have the four facts for all three, and how near to the
exact rows do they put the rows of the program?

## The idea

One example: the three families of the November data, at the stored eigenvalue. No node
enters: the numbers depend on the caps of the weighted sums of the data, on the sizes of the
stored angular rows and on the caps of the leaves.

The families differ in the caps of their data and in the grid of the data only. So the
numbers are evaluated once, at common caps: on the grid `2^-127`, the largest cap of the three
families at each index (`commonVelocityCap`, `commonPressureCap`). The numbers of a family are
at most the numbers of the common caps, because every formula is monotone in the caps
(`NumberMonotone.lean`). The evaluation has four layers, and every step is an inequality
between explicit rational numbers.

* Sizes. The size of a leaf is the cap that the check of a node tests, over the grid of the
  leaf: a power of two (`residualLeafSize`). With these sizes an entry of a row is at most
  `2^249`, which fits a slot of `640` bits.
* Stages. The seventeen stages of a field have the numbers `stageErr`, `stageSize` of the
  caps, with the distance `0` and the size `1/8` of the eigenvalue. At the common caps they
  are at most the numerals `commonStageErr s`, `commonStageSize s`. The six stages of the
  profile have the numbers of the even family.
* Vectors and leaves. The vectors of a field have the numerals `commonVecErr v`,
  `commonVecSize v`, the vectors of the profile the numbers of the even family, and each leaf
  the numeral `commonLeafErr i`.
* Rows. `RowExpr.err1` of the three expressions at these distances and sizes is at most
  `484 · 14 · 10⁻¹³`.

What this gives for a row of the program is a statement of the modules of the records, not of
this one: at a node whose kernel check passes, the rows of a field of the three families are
within `14 · 10⁻¹³` of the rows of the residual table, in the sum of absolute values.

The largest of the three errors is that of the polar row, about `6.1 · 10⁻¹⁰` before the
division by `22²`. Its largest term is a product of the scalar `22`, the size `2^8` of a leaf
of the field, which is the cap of the check, and the distance `33 / 2^49` of a leaf of the
profile, which comes from the numbers of the even family (computed outside Lean in exact
rational arithmetic; not a statement of this module).

## Main results

One example (the three families of the November data; every node, since no node enters).

* `commonVelocityCap`, `commonPressureCap`, `eigenCap_le_common`, `cap_le_common`,
  `auxiliaryCap_le_common`: the common caps, and the caps of the three families below them.
* `residualLeafSize`, `residualLeafCap_div_le`, `RowKernel.cap_div_le_of_base_eq`: the sizes of
  the 27 leaves, for every record with the base `residualBase`.
* `size_velExprOf_residualLeafSize_le`, `RowKernel.entry_bits_lt_of_base_eq`,
  `RowKernel.nX_mul_two_pow_lt_of_base_eq`: an entry of a row is at most `2^249`, and `2^249`
  fits the slots of every record with the base `residualBase`.
* `commonStageErr`, `commonStageSize`, `stageErr_le_commonStageErr`,
  `stageSize_le_commonStageSize`: the numbers of the seventeen stages at the common caps.
* `commonVecErr`, `commonVecSize`, `vecErr_commonStage_le`, `vecSize_commonStage_le`: the
  numbers of the seventeen vectors of a field.
* `commonLeafErr`, `leafErr_le_commonLeafErr_of_stages`, `leafErr_le_commonLeafErr`: the
  distances of the 27 leaves; the second statement is for all numbers of the stages below the
  numerals, the third for every grid `D ≤ 127` and all caps below the common caps.
* `err1_velExprOf_commonLeafErr_le`: the error of each of the three rows is at most
  `484 · 14 · 10⁻¹³`.

## Relations

Used: `stageErr_le_stageErr`, `stageSize_le_stageSize`, `natCast_div_two_pow_le`,
`InverseResidual.vecErr_le_vecErr`, `InverseResidual.vecSize_le_vecSize`,
`seriesBound_le_seriesBound` (`Exact/OddPrograms/NumberMonotone.lean`); `stageErr`, `stageSize`
(`StageNear.lean`); `vecErr`, `vecSize` (`Exact/InverseResidual/OperatorVecDefs.lean`);
`leafErr`, `seriesBound` and the six unfoldings `leafErr_of_moved_two` to `leafErr_of_le`
(`LeafNear.lean`); `leafVec`, `leafFam`, `leafVec₂`, `leafFam₂` (`LeafRows.lean`);
`err1_velExpr0`, `err1_velExpr1`, `err1_velExpr2`, `opScalarSize`
(`Exact/InverseResidual/OperatorRowNear.lean`), `opScalarErr` (`OperatorLeafNear.lean`),
`velExprOf` (`OperatorVelFamily.lean`); `eigenVelocityCap`, `eigenPressureCap`
(`EigenDataCaps.lean`), `velocityCap`, `pressureCap` (`DataCaps.lean`), `auxiliaryVelocityCap`,
`auxiliaryPressureCap` (`AuxiliaryDataCaps.lean`), `residualLeafCap`, `residualBase`
(`Records.lean`), `oddLamScale` (`AngularNear.lean`); of the even family
`November.opStageErr`, `opStageSize`, `opVecErr`, `opVecSize`
(`ExactCert/OperatorRows/NodeDefs.lean`), `November.vecErr_opStage_le`, `vecSize_opStage_le`
(`ExactCert/OperatorRows/NodeVectors.lean`), `November.opLamPScale`
(`ExactCert/OperatorRows/AngularNear.lean`). The even family evaluates its own numbers in
`ExactCert/OperatorRows/NodeVectors.lean` and `EvenResidualBound.lean`.

Users: the modules of the records. `leafErr_le_commonLeafErr`,
`RowKernel.cap_div_le_of_base_eq`, `err1_velExprOf_commonLeafErr_le`,
`RowKernel.entry_bits_lt_of_base_eq`, `RowKernel.nX_mul_two_pow_lt_of_base_eq` and
`size_velExprOf_residualLeafSize_le` are the hypotheses `hε`, `hSle`, `hE`, `hg'`, `hfit` and
`hSx` of `RowKernel.residualRowsNear` for a record of the three families, with
`ε₁ = commonLeafErr`, `S = residualLeafSize`, `E' = 484 * (14 / 10 ^ 13)` and `g' = 249`.

## What stays open

The kernel check of a node is not in this module. The numbers are upper bounds and are not
sharp: they are those of the common caps, the sizes of the leaves are the caps of the check,
and the vectors of the profile carry the powers of two of the even family.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The common caps of the three families -/

/-- **The common caps of the weighted sums of the velocity data of the three families**, on
the grid `2^-127`, for the source `c < 3` (radial, polar, swirl) under the transform `t < 5`:
the largest of `eigenVelocityCap c t`, `velocityCap c t * 2^16` and
`auxiliaryVelocityCap c t * 2^16`. The factor `2^16` moves a cap of data on the grid `2^-111`
to the grid `2^-127`. The largest is the cap of the inverse fields, except at `c = 0`, `t = 3`,
where it is the cap of the trial. Zero for the other indices. -/
def commonVelocityCap (c t : ℕ) : ℕ :=
  match c, t with
  | 0, 0 => 61 * 2 ^ 125
  | 0, 1 => 39 * 2 ^ 130
  | 0, 2 => 49 * 2 ^ 135
  | 0, 3 => 39 * 2 ^ 132
  | 0, 4 => 39 * 2 ^ 130
  | 1, 0 => 44 * 2 ^ 131
  | 1, 1 => 52 * 2 ^ 136
  | 1, 2 => 54 * 2 ^ 142
  | 1, 3 => 34 * 2 ^ 137
  | 1, 4 => 52 * 2 ^ 136
  | 2, 0 => 46 * 2 ^ 122
  | 2, 1 => 35 * 2 ^ 126
  | 2, 2 => 38 * 2 ^ 131
  | 2, 3 => 35 * 2 ^ 126
  | 2, 4 => 35 * 2 ^ 126
  | _, _ => 0

/-- **The common caps of the weighted sums of the pressure rows of the three families**, on
the grid `2^-127`, with the weights of the value (`t = 0`) and of the derivative (`t = 1`):
the largest of `eigenPressureCap t`, `pressureCap t * 2^16` and
`auxiliaryPressureCap t * 2^16`, which is the cap of the inverse fields. Zero for the other
indices. -/
def commonPressureCap (t : ℕ) : ℕ :=
  match t with
  | 0 => 58 * 2 ^ 126
  | 1 => 38 * 2 ^ 131
  | _ => 0

/-- The caps of the eigenfunction, whose data are on the grid `2^-127`, are at most the common
caps: 17 comparisons of natural numbers, checked by the kernel. -/
theorem eigenCap_le_common :
    (∀ c < 3, ∀ t < 5, eigenVelocityCap c t * 2 ^ (127 - 127) ≤ commonVelocityCap c t) ∧
      ∀ t < 2, eigenPressureCap t * 2 ^ (127 - 127) ≤ commonPressureCap t :=
  ⟨by cega, by cega⟩

/-- The caps of the 25 odd inverse fields, whose data are on the grid `2^-111`, moved to the
grid `2^-127`, are at most the common caps: 17 comparisons of natural numbers, checked by the
kernel. -/
theorem cap_le_common :
    (∀ c < 3, ∀ t < 5, velocityCap c t * 2 ^ (127 - 111) ≤ commonVelocityCap c t) ∧
      ∀ t < 2, pressureCap t * 2 ^ (127 - 111) ≤ commonPressureCap t :=
  ⟨by cega, by cega⟩

/-- The caps of the trial, whose data are on the grid `2^-111`, moved to the grid `2^-127`,
are at most the common caps: 17 comparisons of natural numbers, checked by the kernel. -/
theorem auxiliaryCap_le_common :
    (∀ c < 3, ∀ t < 5, auxiliaryVelocityCap c t * 2 ^ (127 - 111) ≤ commonVelocityCap c t) ∧
      ∀ t < 2, auxiliaryPressureCap t * 2 ^ (127 - 111) ≤ commonPressureCap t :=
  ⟨by cega, by cega⟩

/-! ### The sizes of the leaves and of the entries of a row -/

/-- **The sizes of the 27 leaves of the records of the November data**, in the sum of absolute
values over the grid of the leaf: the cap `residualLeafCap i` over `2 ^ opLeafScale i`, a
power of two. From the 27th index on the value is `1`; it is not used. The three families of
records share the caps, so they share these sizes. -/
def residualLeafSize (i : ℕ) : ℝ :=
  2 ^ List.getD [20, 19, 14, 8, 7, 3, 12, 12, 7, 12, 11, 6, 3, 8, 8, 8, 11, 11, 11, 12, 12, 12,
    8, 2, 18, 18, 8] i 0

/-- The cap of a leaf index from `27` on is `1`, two to the default of the list. -/
theorem residualLeafCap_of_le {i : ℕ} (h : 27 ≤ i) : residualLeafCap i = 1 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- The size of a leaf index from `27` on is `1`, two to the default of the list. -/
theorem residualLeafSize_of_le {i : ℕ} (h : 27 ≤ i) : residualLeafSize i = 1 := by
  rw [← Nat.sub_add_cancel h]
  exact pow_zero 2

/-- **The caps of the leaves over their grids are at most the sizes**: for every index `i`,
`residualLeafCap i / 2 ^ opLeafScale i ≤ residualLeafSize i`, with equality for `i < 27`. The
caps are those of the records of the three families of the November data. -/
theorem residualLeafCap_div_le (i : ℕ) :
    (residualLeafCap i : ℝ) / 2 ^ opLeafScale i ≤ residualLeafSize i := by
  rcases Nat.lt_or_ge i 27 with h | h
  · interval_cases i <;> norm_num [residualLeafCap, opLeafScale, residualLeafSize]
  · rw [residualLeafCap_of_le h, residualLeafSize_of_le h, Nat.cast_one]
    exact div_le_self zero_le_one (one_le_pow₀ one_le_two)

/-- **The crude bound of the entries of the three rows**: `2^222` times `RowExpr.size` of each
of the three row expressions at the sizes `residualLeafSize` is at most `2^249` (the largest
is the radial one, about `2^248.1`, computed outside Lean; the statement has the bound
only). An inequality between rational numbers; the hypothesis `hSx` of
`RowKernel.residualRowsNear` with `g' = 249`. -/
theorem size_velExprOf_residualLeafSize_le (k : Fin 3) :
    2 ^ 222 * RowExpr.size residualLeafSize opScalarSize (velExprOf 350 k) ≤ (2 : ℝ) ^ 249 := by
  fin_cases k
  · change 2 ^ 222 * RowExpr.size residualLeafSize opScalarSize (velExpr0 350) ≤ _
    simp only [velExpr0, prodE, widenE, RowExpr.size]
    norm_num [residualLeafSize, opScalarSize]
  · change 2 ^ 222 * RowExpr.size residualLeafSize opScalarSize (velExpr1 350) ≤ _
    simp only [velExpr1, prodE, prodCosE, widenE, RowExpr.size]
    norm_num [residualLeafSize, opScalarSize]
  · change 2 ^ 222 * RowExpr.size residualLeafSize opScalarSize (velExpr2 350) ≤ _
    simp only [velExpr2, prodE, prodCosE, widenE, RowExpr.size]
    norm_num [residualLeafSize, opScalarSize]

namespace RowKernel

variable {K : RowKernel} {N lit F r : ℕ}

/-- **The caps of the leaves of a record over their grids are at most the sizes**
`residualLeafSize`, for every record whose base is `residualBase N lit F r`: the hypothesis
`hSle` of `RowKernel.residualRowsNear`. -/
theorem cap_div_le_of_base_eq (hK : K.base = residualBase N lit F r) (i : ℕ) :
    (K.base.cap i : ℝ) / 2 ^ opLeafScale i ≤ residualLeafSize i := by
  rw [hK, show (residualBase N lit F r).cap i = residualLeafCap i from rfl]
  exact residualLeafCap_div_le i

/-- **The bound `2^249` of an entry of a row leaves a sign bit in a slot of the rows**, for
every record whose base is `residualBase N lit F r`: `249 + 1 < 640`, the hypothesis `hg'` of
`RowKernel.residualRowsNear`. -/
theorem entry_bits_lt_of_base_eq (hK : K.base = residualBase N lit F r) :
    249 + 1 < K.base.W := by
  rw [hK, show (residualBase N lit F r).W = 640 from rfl]
  norm_num

-- The fit of the entries of a row compares `2003 · 2^249` with `2^640`, above the default
-- limit `256` up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- **A row with entries of absolute value at most `2^249` fits its slots**, for every record
whose base is `residualBase N lit F r`: `2003 · 2^249 < 2^640 - 1`, the hypothesis `hfit` of
`RowKernel.residualRowsNear`. -/
theorem nX_mul_two_pow_lt_of_base_eq (hK : K.base = residualBase N lit F r) :
    K.base.nX * 2 ^ 249 < 2 ^ K.base.W - 1 := by
  rw [hK]
  unfold OperatorKernel.nX
  rw [show (residualBase N lit F r).L = 150 from rfl,
    show (residualBase N lit F r).K = 350 from rfl,
    show (residualBase N lit F r).W = 640 from rfl]
  norm_num

end RowKernel

/-! ### The numbers of the seventeen stages at the common caps -/

/-- **The summed distance of the stage `s < 17` at the common caps** from the exact stage on
the grid `2^-80`, for every node. For `s < 12` it is the common cap of the stage over `2^189`,
plus the rounding of the 150 columns: the exponents are `127 + 62`, the grid of the data and
the grid of the words of the modes. For `12 ≤ s` it is a multiple of `2^-62` above the number
of the rule of the stage (`stageErr`). Zero from the 17th index on. -/
def commonStageErr (s : ℕ) : ℝ :=
  match s with
  | 0 => 61 / 2 ^ 64 + 150 / 2 ^ 81
  | 1 => 44 / 2 ^ 58 + 150 / 2 ^ 81
  | 2 => 46 / 2 ^ 67 + 150 / 2 ^ 81
  | 3 => 39 / 2 ^ 59 + 150 / 2 ^ 81
  | 4 => 52 / 2 ^ 53 + 150 / 2 ^ 81
  | 5 => 35 / 2 ^ 63 + 150 / 2 ^ 81
  | 6 => 49 / 2 ^ 54 + 150 / 2 ^ 81
  | 7 => 54 / 2 ^ 47 + 150 / 2 ^ 81
  | 8 => 38 / 2 ^ 58 + 150 / 2 ^ 81
  | 9 => 39 / 2 ^ 57 + 150 / 2 ^ 81
  | 10 => 34 / 2 ^ 52 + 150 / 2 ^ 81
  | 11 => 35 / 2 ^ 63 + 150 / 2 ^ 81
  | 12 => 26753 / 2 ^ 62
  | 13 => 639 / 2 ^ 62
  | 14 => 37909 / 2 ^ 62
  | 15 => 3234817 / 2 ^ 62
  | 16 => 2127 / 2 ^ 62
  | _ => 0

/-- **The summed size of the exact stage `s < 17` at the common caps**, for every node: the
common cap of the stage over `2^127`, times `22` for the two stages of the pressure and times
`121/2`, the bound of `22² |λ|`, for the three stages of the eigenvalue term. Zero from the
17th index on. -/
def commonStageSize (s : ℕ) : ℝ :=
  match s with
  | 0 => 61 / 2 ^ 2
  | 1 => 44 * 2 ^ 4
  | 2 => 46 / 2 ^ 5
  | 3 => 39 * 2 ^ 3
  | 4 => 52 * 2 ^ 9
  | 5 => 35 / 2 ^ 1
  | 6 => 49 * 2 ^ 8
  | 7 => 54 * 2 ^ 15
  | 8 => 38 * 2 ^ 4
  | 9 => 39 * 2 ^ 5
  | 10 => 34 * 2 ^ 10
  | 11 => 35 / 2 ^ 1
  | 12 => 22 * (38 * 2 ^ 4)
  | 13 => 22 * (58 / 2 ^ 1)
  | 14 => 121 / 2 * (39 * 2 ^ 3)
  | 15 => 121 / 2 * (52 * 2 ^ 9)
  | 16 => 121 / 2 * (35 / 2 ^ 1)
  | _ => 0

/-- **The summed distances of the stages at the common caps are at most their numerals.** For
the caps `commonVelocityCap`, `commonPressureCap` on the grid `2^-127`, stages on the grid
`2^-80`, the distance `0` and the bound `1/8` of the eigenvalue: `stageErr … s ≤
commonStageErr s` for every stage `s < 17`, with equality for `s < 12`. Each case is an
inequality between explicit rational numbers. -/
theorem stageErr_le_commonStageErr {s : ℕ} (hs : s < 17) :
    stageErr 80 150 (484 * (0 * (1 + 1 / 2 ^ 62) + 1 / 8 / 2 ^ 62) + 1 / 2 ^ 63)
        (484 * (1 / 8))
        (fun c t ↦ (commonVelocityCap c t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1))
        (fun c t ↦ (commonVelocityCap c t : ℝ) / 2 ^ 127)
        (fun t ↦ (commonPressureCap t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1))
        (fun t ↦ (commonPressureCap t : ℝ) / 2 ^ 127) s ≤ commonStageErr s := by
  interval_cases s <;> simp only [stageErr] <;>
    norm_num [commonVelocityCap, commonPressureCap, commonStageErr]

/-- **The summed sizes of the exact stages at the common caps are at most their numerals**:
`stageSize … s ≤ commonStageSize s` for every stage `s < 17`, with equality. -/
theorem stageSize_le_commonStageSize {s : ℕ} (hs : s < 17) :
    stageSize (484 * (1 / 8)) (fun c t ↦ (commonVelocityCap c t : ℝ) / 2 ^ 127)
        (fun t ↦ (commonPressureCap t : ℝ) / 2 ^ 127) s ≤ commonStageSize s := by
  interval_cases s <;> simp only [stageSize] <;>
    norm_num [commonVelocityCap, commonPressureCap, commonStageSize]

/-! ### The numbers of the seventeen vectors of a field -/

/-- **The summed distance of the vector `v < 17` of a field at the common caps** from the
exact vector on the grid `2^-80`, for every node: a number with a mantissa of six bits above
`vecErr` of the numbers of the stages. Zero from the 17th index on; the six vectors of the
profile have the numbers `November.opVecErr` of the even family. -/
def commonVecErr (v : ℕ) : ℝ :=
  match v with
  | 0 => 62 / 2 ^ 64
  | 1 => 45 / 2 ^ 58
  | 2 => 47 / 2 ^ 67
  | 3 => 41 / 2 ^ 58
  | 4 => 54 / 2 ^ 52
  | 5 => 38 / 2 ^ 62
  | 6 => 44 / 2 ^ 49
  | 7 => 40 / 2 ^ 56
  | 8 => 60 / 2 ^ 43
  | 9 => 44 / 2 ^ 51
  | 10 => 35 / 2 ^ 53
  | 11 => 36 / 2 ^ 62
  | 12 => 38 / 2 ^ 52
  | 13 => 50 / 2 ^ 46
  | 14 => 34 / 2 ^ 56
  | 15 => 42 / 2 ^ 52
  | 16 => 40 / 2 ^ 58
  | _ => 0

/-- **The summed size of the exact vector `v < 17` of a field at the common caps**, for every
node: a power of two above `vecSize` of the sizes of the stages. For `v ≥ 17` the value is
`1`; it is not used. -/
def commonVecSize (v : ℕ) : ℝ :=
  2 ^ List.getD [4, 10, 1, 9, 15, 5, 17, 11, 24, 16, 13, 5, 15, 21, 11, 14, 10] v 0

/-- **The summed distance of every vector of a field is at most its numeral**: for `v < 17`,
the number `vecErr` that the rules give on the grid `2^-80` over 150 columns from the numbers
`commonStageErr`, `commonStageSize` of the stages is at most `commonVecErr v`. Each case is an
inequality between explicit rational numbers. -/
theorem vecErr_commonStage_le {v : ℕ} (hv : v < 17) :
    vecErr 80 150 commonStageErr commonStageSize v ≤ commonVecErr v := by
  interval_cases v <;> simp only [vecErr, commonStageErr, commonStageSize] <;>
    norm_num [commonVecErr]

/-- **The summed size of every exact vector of a field is at most its numeral**: for `v < 17`,
the number `vecSize` of the sizes `commonStageSize` of the stages is at most
`commonVecSize v`. Each case is an inequality between explicit rational numbers. -/
theorem vecSize_commonStage_le {v : ℕ} (hv : v < 17) :
    vecSize commonStageSize v ≤ commonVecSize v := by
  interval_cases v <;> simp only [vecSize, commonStageSize] <;> norm_num [commonVecSize]

/-! ### The distances of the 27 leaves -/

/-- **The distance of the leaf `i` at the common caps** from the exact leaf over its grid, in
the sum of absolute values, for every node: a number with a mantissa of six bits above the
bound of the kind of the leaf. For the leaves of the field (`i ≤ 12` and `24 ≤ i ≤ 26`) it is
above the bound with the sizes of the stored rows doubled, so that it holds if a cap of these
rows is raised by one bit. Zero for the row of `2 cos θ` (`i = 23`) and from the 27th index
on. -/
def commonLeafErr (i : ℕ) : ℝ :=
  match i with
  | 0 => 41 / 2 ^ 38
  | 1 => 36 / 2 ^ 41
  | 2 => 37 / 2 ^ 43
  | 3 => 63 / 2 ^ 62
  | 4 => 46 / 2 ^ 57
  | 5 => 48 / 2 ^ 66
  | 6 => 42 / 2 ^ 56
  | 7 => 55 / 2 ^ 51
  | 8 => 39 / 2 ^ 61
  | 9 => 63 / 2 ^ 55
  | 10 => 46 / 2 ^ 57
  | 11 => 48 / 2 ^ 57
  | 12 => 48 / 2 ^ 57
  | 13 => 33 / 2 ^ 58
  | 14 => 33 / 2 ^ 55
  | 15 => 33 / 2 ^ 61
  | 16 => 33 / 2 ^ 53
  | 17 => 33 / 2 ^ 49
  | 18 => 33 / 2 ^ 57
  | 19 => 33 / 2 ^ 50
  | 20 => 33 / 2 ^ 55
  | 21 => 33 / 2 ^ 52
  | 22 => 33 / 2 ^ 52
  | 23 => 0
  | 24 => 60 / 2 ^ 50
  | 25 => 56 / 2 ^ 45
  | 26 => 35 / 2 ^ 55
  | _ => 0

/-- The distance of a leaf index from `27` on is `0`, the last case of the definition. -/
theorem commonLeafErr_of_le {i : ℕ} (h : 27 ≤ i) : commonLeafErr i = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- **The distances of the 27 leaves, for all numbers of the stages below the numerals.** Let
`E s`, `Ξ s` be numbers of the 23 first stages with `E s ≤ commonStageErr s` and
`Ξ s ≤ commonStageSize s` for the stages `s < 17` of the field, and `E s ≤ November.opStageErr s`
and `Ξ s ≤ November.opStageSize s` for the stages `17 ≤ s` of the profile. Then, on the grid
`2^-80`, with 150 columns of the field and 350 of the profile, the sizes `oddLamScale` and
`November.opLamPScale` of the stored angular rows and the distance `2^-81` of their entries,
`leafErr … i ≤ commonLeafErr i` for every index `i`. The vectors of the field pass through
`commonVecErr`, `commonVecSize`, those of the profile through the numbers of the even family;
what is left for each leaf is an inequality between explicit rational numbers. -/
theorem leafErr_le_commonLeafErr_of_stages {E Ξ : ℕ → ℝ}
    (hE : ∀ s < 17, E s ≤ commonStageErr s) (hΞ : ∀ s < 17, Ξ s ≤ commonStageSize s)
    (hEP : ∀ s, 17 ≤ s → E s ≤ November.opStageErr s)
    (hΞP : ∀ s, 17 ≤ s → Ξ s ≤ November.opStageSize s) (i : ℕ) :
    leafErr 80 150 350 E Ξ oddLamScale (fun _ ↦ 1 / 2 ^ 81) November.opLamPScale
        (fun _ ↦ 1 / 2 ^ 81) i ≤ commonLeafErr i := by
  have hη : (0 : ℝ) ≤ 1 / 2 ^ 81 := by positivity
  have hP : ∀ f, (0 : ℤ) ≤ November.opLamPScale f := fun f ↦ by
    unfold November.opLamPScale
    positivity
  -- the vectors of the field
  have hvE : ∀ v < 17, vecErr 80 150 E Ξ v ≤ commonVecErr v := fun v hv ↦
    (vecErr_le_vecErr (by omega) (fun s h ↦ hE s (h.mpr hv)) fun s h ↦ hΞ s (h.mpr hv)).trans
      (vecErr_commonStage_le hv)
  have hvS : ∀ v < 17, vecSize Ξ v ≤ commonVecSize v := fun v hv ↦
    (vecSize_le_vecSize (by omega) fun s h ↦ hΞ s (h.mpr hv)).trans (vecSize_commonStage_le hv)
  -- the vectors of the profile
  have hs17 : ∀ {s v : ℕ}, 17 ≤ v → (s < 17 ↔ v < 17) → 17 ≤ s := fun h17 h ↦
    Nat.le_of_not_lt fun hs ↦ absurd (h.mp hs) (Nat.not_lt.mpr h17)
  have hpE : ∀ v, 17 ≤ v → v < 23 → vecErr 80 350 E Ξ v ≤ November.opVecErr v :=
    fun v h17 hv ↦ (vecErr_le_vecErr hv (fun s h ↦ hEP s (hs17 h17 h))
      fun s h ↦ hΞP s (hs17 h17 h)).trans (November.vecErr_opStage_le (Or.inr rfl) hv)
  have hpS : ∀ v, 17 ≤ v → v < 23 → vecSize Ξ v ≤ November.opVecSize v :=
    fun v h17 hv ↦ (vecSize_le_vecSize hv fun s h ↦ hΞP s (hs17 h17 h)).trans
      (November.vecSize_opStage_le hv)
  by_cases h27 : 27 ≤ i
  · -- past the 27th: zero on both sides
    exact (le_of_eq (leafErr_of_le h27)).trans (le_of_eq (commonLeafErr_of_le h27).symm)
  by_cases hA : i ≤ 2 ∨ i = 24 ∨ i = 25
  · -- two series of the field
    obtain ⟨hv₁, -, hv₂, -⟩ := leafVec_lt_of_moved hA
    have h₁ := seriesBound_le_seriesBound (n := 4 * 150 + 1) (oddLamScale_nonneg (leafFam i))
      hη (hvE _ hv₁) (hvS _ hv₁)
    have h₂ := seriesBound_le_seriesBound (n := 4 * 150 + 1) (oddLamScale_nonneg (leafFam₂ i))
      hη (hvE _ hv₂) (hvS _ hv₂)
    rw [leafErr_of_moved_two hA]
    refine (add_le_add h₁ h₂).trans ?_
    rcases hA with h | rfl | rfl
    · interval_cases i <;>
        norm_num [seriesBound, leafVec, leafFam, leafVec₂, leafFam₂, commonVecErr,
          commonVecSize, oddLamScale, oddLamCapExponent, commonLeafErr]
    · norm_num [seriesBound, leafVec, leafFam, leafVec₂, leafFam₂, commonVecErr, commonVecSize,
        oddLamScale, oddLamCapExponent, commonLeafErr]
    · norm_num [seriesBound, leafVec, leafFam, leafVec₂, leafFam₂, commonVecErr, commonVecSize,
        oddLamScale, oddLamCapExponent, commonLeafErr]
  by_cases h12 : i ≤ 12
  · -- one series of the field, rounded
    have h3 : 3 ≤ i := by omega
    obtain ⟨hv, -⟩ := leafVec_lt_of_rounded h3 h12
    have h₁ := seriesBound_le_seriesBound (n := 4 * 150 + 1) (oddLamScale_nonneg (leafFam i))
      hη (hvE _ hv) (hvS _ hv)
    rw [leafErr_of_rounded_field h3 h12]
    refine (add_le_add h₁ le_rfl).trans ?_
    interval_cases i <;>
      norm_num [seriesBound, leafVec, leafFam, commonVecErr, commonVecSize, oddLamScale,
        oddLamCapExponent, commonLeafErr]
  by_cases h22 : i ≤ 22
  · -- one series of the profile, rounded
    have h13 : 13 ≤ i := by omega
    obtain ⟨h17, hv, -⟩ := leafVec_of_profile h13 h22
    have h₁ := seriesBound_le_seriesBound (n := 4 * 350 + 1) (hP (leafFam i)) hη
      (hpE _ h17 hv) (hpS _ h17 hv)
    rw [leafErr_of_rounded_profile h13 h22]
    refine (add_le_add h₁ le_rfl).trans ?_
    interval_cases i <;>
      norm_num [seriesBound, leafVec, leafFam, November.opVecErr, November.opVecSize,
        November.opLamPScale, commonLeafErr]
  by_cases h23 : i = 23
  · -- the row of `2 cos θ`
    subst h23
    exact (le_of_eq leafErr_twentyThree).trans (by norm_num [commonLeafErr])
  -- one series of the field, moved up
  have h26 : i = 26 := by omega
  subst h26
  have h₁ := seriesBound_le_seriesBound (n := 4 * 150 + 1) (oddLamScale_nonneg 6) hη
    (hvE 14 (by norm_num)) (hvS 14 (by norm_num))
  rw [leafErr_twentySix]
  refine h₁.trans ?_
  norm_num [seriesBound, commonVecErr, commonVecSize, oddLamScale, oddLamCapExponent,
    commonLeafErr]

/-- **The distances of the 27 leaves of a field of the three families.** For data on a grid
`2^-D`, `D ≤ 127`, with caps `capV c t`, `capP t` of the weighted sums that, moved to the grid
`2^-127`, are at most the common caps (`hV`, `hP`); the stage numbers of these caps with the
distance `0` and the bound `1/8` of the eigenvalue; the stage numbers `November.opStageErr`,
`November.opStageSize` of the profile; the sizes `oddLamScale`, `November.opLamPScale` of the
stored angular rows and the distance `2^-81` of their entries: `leafErr … i ≤ commonLeafErr i`
for every index `i`. This is the hypothesis `hε` of `RowKernel.residualRowsNear` with
`ε₁ = commonLeafErr`; the caps of the eigenfunction (`D = 127`), of the inverse fields and of
the trial (`D = 111`) satisfy `hV`, `hP` by `eigenCap_le_common`, `cap_le_common` and
`auxiliaryCap_le_common`. No node enters. -/
theorem leafErr_le_commonLeafErr {D : ℕ} (hD : D ≤ 127) {capV : ℕ → ℕ → ℕ} {capP : ℕ → ℕ}
    (hV : ∀ c < 3, ∀ t < 5, capV c t * 2 ^ (127 - D) ≤ commonVelocityCap c t)
    (hP : ∀ t < 2, capP t * 2 ^ (127 - D) ≤ commonPressureCap t) (i : ℕ) :
    leafErr 80 150 350
        (fun s ↦ if s < 17 then
          stageErr 80 150 (484 * (0 * (1 + 1 / 2 ^ 62) + 1 / 8 / 2 ^ 62) + 1 / 2 ^ 63)
            (484 * (1 / 8))
            (fun c t ↦ (capV c t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1))
            (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
            (fun t ↦ (capP t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1))
            (fun t ↦ (capP t : ℝ) / 2 ^ D) s
          else November.opStageErr s)
        (fun s ↦ if s < 17 then
          stageSize (484 * (1 / 8)) (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
            (fun t ↦ (capP t : ℝ) / 2 ^ D) s
          else November.opStageSize s)
        oddLamScale (fun _ ↦ 1 / 2 ^ 81) November.opLamPScale (fun _ ↦ 1 / 2 ^ 81) i ≤
      commonLeafErr i := by
  -- the numbers of the sources and of the pressure are at most those of the common caps
  have hEF : ∀ c < 3, ∀ t < 5,
      (capV c t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1) ≤
        (commonVelocityCap c t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1) :=
    fun c hc t ht ↦ add_le_add (natCast_div_two_pow_le hD (hV c hc t ht) 62) le_rfl
  have hΞF : ∀ c < 3, ∀ t < 5,
      (capV c t : ℝ) / 2 ^ D ≤ (commonVelocityCap c t : ℝ) / 2 ^ 127 :=
    fun c hc t ht ↦ natCast_div_two_pow_le hD (hV c hc t ht) 0
  have hEP : ∀ t < 2,
      (capP t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1) ≤
        (commonPressureCap t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1) :=
    fun t ht ↦ add_le_add (natCast_div_two_pow_le hD (hP t ht) 62) le_rfl
  have hΞP : ∀ t < 2, (capP t : ℝ) / 2 ^ D ≤ (commonPressureCap t : ℝ) / 2 ^ 127 :=
    fun t ht ↦ natCast_div_two_pow_le hD (hP t ht) 0
  have hδ : (0 : ℝ) ≤ 484 * (0 * (1 + 1 / 2 ^ 62) + 1 / 8 / 2 ^ 62) + 1 / 2 ^ 63 := by
    norm_num
  have hγ : (0 : ℝ) ≤ 484 * (1 / 8) := by norm_num
  refine leafErr_le_commonLeafErr_of_stages ?_ ?_ ?_ ?_ i
  · -- a stage of the field: from the family to the common caps, then the numeral
    intro s hs
    refine (le_of_eq (ite_eq_left hs)).trans (le_trans ?_ (stageErr_le_commonStageErr hs))
    exact stageErr_le_stageErr hδ hγ hEF hΞF hEP hΞP s
  · intro s hs
    refine (le_of_eq (ite_eq_left hs)).trans (le_trans ?_ (stageSize_le_commonStageSize hs))
    exact stageSize_le_stageSize hγ hΞF hΞP s
  · exact fun s hs ↦ le_of_eq (ite_eq_right (Nat.not_lt.mpr hs))
  · exact fun s hs ↦ le_of_eq (ite_eq_right (Nat.not_lt.mpr hs))

/-! ### The error of a row -/

/-- **The error of the three rows at the common caps**: `RowExpr.err1` of each of the three
row expressions at the distances `commonLeafErr` and the sizes `residualLeafSize` of the leaves
is at most `484 · 14 · 10⁻¹³`. The three values are about `4.2 · 10⁻¹⁰`, `6.1 · 10⁻¹⁰` and
`1.2 · 10⁻¹⁰` (computed outside Lean from the formula of `RowExpr.err1` in exact rational
arithmetic; the statement has the bound only). An inequality between rational numbers; the
hypothesis `hE` of
`RowKernel.residualRowsNear` with `E' = 484 * (14 / 10 ^ 13)`, for which the distance
`E' / 22²` of its conclusion is `14 · 10⁻¹³`. No node enters. -/
theorem err1_velExprOf_commonLeafErr_le (k : Fin 3) :
    RowExpr.err1 commonLeafErr residualLeafSize opScalarErr opScalarSize (velExprOf 350 k) ≤
      484 * (14 / 10 ^ 13) := by
  fin_cases k
  · change RowExpr.err1 commonLeafErr residualLeafSize opScalarErr opScalarSize
      (velExpr0 350) ≤ _
    rw [err1_velExpr0]
    simp only [opSmulErr, opProdErr]
    norm_num [commonLeafErr, residualLeafSize, opScalarErr, opScalarSize]
  · change RowExpr.err1 commonLeafErr residualLeafSize opScalarErr opScalarSize
      (velExpr1 350) ≤ _
    rw [err1_velExpr1]
    simp only [opSmulErr, opProdErr, opProdCosErr]
    norm_num [commonLeafErr, residualLeafSize, opScalarErr, opScalarSize]
  · change RowExpr.err1 commonLeafErr residualLeafSize opScalarErr opScalarSize
      (velExpr2 350) ≤ _
    rw [err1_velExpr2]
    simp only [opSmulErr, opProdErr, opProdCosErr]
    norm_num [commonLeafErr, residualLeafSize, opScalarErr, opScalarSize]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
