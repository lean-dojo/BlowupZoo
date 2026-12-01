/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsSound
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageFits
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowExact
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowPrograms
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rows of the weighted velocity of a stored odd field are near the rows of its tables

## Motivation

A pairing of a residual with a stored odd field `v`, as the pairing behind the number `λ̄` and
the pairings of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43), takes at a node `β`
three packed integers with the proposition `VelocityRowsNear` for the tables
`B.weightedVelocityTrig`: the rows in `θ` of the weighted velocity
`sin β / cos² β ⟨frame, v⟩`, with a parity, a cap and a distance. When do the three integers
`RowKernel.weightedVelocityRow a j k` of the program have it?

## The idea

The row of the component `c` is a rounded series, as a value leaf of the residual program: the
vector `weightedStage a c`, the word of `sin β` times the first stage of the quotient by
`cos β` of the source, rounded, on the stored angular rows of the family `velocityFamily c`.
Five facts give the proposition.

* If the stage is a packed row of integers and the products with the word of `sin β` fit, the
  vector is the packed row of the rounded products. Under the sizes `LeafSlots` the row is then
  the packed row of the integers `weightedVelocityEntry`, by the statement of the even program
  for a rounded leaf.
* The stored rows of a family sit on the slots of one parity, so the entries of the row do.
* The check of the node bounds the entries of the vector by its guard width and the sum of the
  absolute values of the row by the cap `capY` of the record.
* The vector is near `sin β` times the exact stage (`ColsNear.roundMul`), and the stored rows
  are near the exact rows (`AngularNear`). So the entries over their grid are near the series
  `massRow B c β`, in the sum of absolute values, with the bound of a rounded leaf.
* The rows `massRow B c β` are the Laurent rows of the tables
  (`massRow_eq_velocityLaurentRow`).

Past its last slot a stored row reads its bias, so the integers `weightedVelocityEntry` are not
zero there. The proposition asks for integers that vanish off the slots of the parity at every
index. It is formed with the entries cut at the length of the row
(`PackedRowNear.of_zPack_of_lt`).

## Main results

For every record `K : RowKernel` (scope: all records, all nodes, all fields of the record).

* `velocityFamily_lt`, `velocitySlotParity`: the family of a component is one of the thirteen
  families of the fields; the parity of the occupied slots of the row of the component `k`,
  odd for the radial and the polar component and even for the azimuthal one.
* `massRow_eq_rowCombination_sourceStage` (all stored odd fields, `c < 3`, all `β`): the exact
  row as the series of `sin β` times the exact stage on the exact rows of the family.
* `RowKernel.weightedStage_eq_zPack`, `colsNear_weightedStage`: the vector of a component as a
  packed row of rounded products, and its record against `sin β` times the exact stage.
* `RowKernel.weightedVelocityEntry`, `leafU_series_velocityFamily_eq_zPack`,
  `weightedVelocityRow_eq_zPack`, `weightedVelocityEntry_parity`: the integer entries of a row;
  the rounded series of every packed row on the stored rows of a component as their packed row
  (all records with `LeafSlots`, all fields, components and packed rows), with the row of the
  weighted velocity as the case of the vector of the component; the parity of the occupied
  slots.
* `RowKernel.weightedVelocityCheck_spec`, `abs_weightedStage_entry_le`,
  `abs_weightedVelocityEntry_le`, `sum_abs_weightedVelocityEntry_le`: what a passed check says,
  the bound `2 ^ (gS (12 + c) - 1)` of the entries of the vector, and the cap `capY` of the sum
  of the absolute values of the entries of the row.
* `weightedVelocityErr`, `RowKernel.sum_abs_weightedVelocityEntry_sub_le`,
  `sum_abs_weightedVelocityEntry_sub_le_of_stage`: the distance of the entries over their grid
  from `massRow B c β`, in the sum over the slots, from the record of the series and from the
  record of the stage with the record `AngularNear` of the stored rows.
* `RowKernel.weightedVelocityRowsNear_of_stage` (scope: all records, all stored odd fields
  with the angular size of the record, all `β` with node words, all nodes that pass the check,
  all fields of the record; from the three stages of the quotient by `cos β` as packed rows
  with their distances from the exact stages): `VelocityRowsNear` for the three rows.
* `RowKernel.weightedVelocityRowsNear` (scope: all records with 150 angular columns and rows
  on the grid `2^-80`, all stored odd fields held by the data rows of the field `j`, all `β`
  with node words and the mode records of the quotient by `cos β`, all nodes that pass the
  check): `VelocityRowsNear` on the grid `2^-80`, with the caps of the weighted sums of the
  data in the distance.

## Relations

`RowKernel.weightedStage`, `weightedVelocityRow`, `weightedVelocityCheck`, `velocityFamily`
(`VelocityRowPrograms.lean`); `VelocityRowsNear`, `velocityLaurentRow` (`RowsNear.lean`);
`massRow_eq_velocityLaurentRow` (`VelocityRowExact.lean`); `massRow` (`ExactLeaves.lean`),
`massRow_one_eq_scaled`, `familyLaurent` (`VectorNear.lean`); `sourceStage`,
`ColsNear.roundMul`, `RowKernel.colsNear_sourceStage` (`StageNear.lean`);
`RowKernel.colsNear_sourceStage_of_check`, `abs_stageFromEntry_le` (`StageFits.lean`);
`RowKernel.fieldStage_zero_eq_zPack`, `_one_`, `_two_`, `roundedProduct` (`StageRows.lean`);
`OperatorKernel.fieldSum`, `LeafSlots` (`LeafRows.lean`); `seriesBound`,
`RowKernel.AngularNear` (`LeafNear.lean`); `fieldFamilyParity` (`RowParity.lean`);
`RowKernel.mul_add_lt_nF` (`RowsSound.lean`); `OperatorKernel.leafU_seriesOf_zPack`,
`zRound_mul_zPack`, `abs_round_series_le` (`Exact/InverseResidual/OperatorLeafSpec.lean`),
`zFits_round_of_abs`, `abs_add_half_lt`, `abs_nodeWords_le` (`OperatorVecSpec.lean`),
`parity_of_round_sum_mul_ne_zero` (`AngularRowParity.lean`),
`sum_abs_round_div_sub_le_of_stored`, `SeriesNear` (`OperatorLeafNear.lean`),
`SeriesNear.of_colsNear` (`OperatorVecSums.lean`); SymLean's `abs_le_of_zGuard`,
`natAll_spec`, and the staged `PackedRowNear`, `PackedRowNear.of_zPack_of_lt`,
`sum_abs_le_of_zAbsSum_zPack_le` (`Upstream/SymLean/Numerics/PackedRowNear.lean`,
`RowExprSize.lean`). The leaves `3`, `4`, `5`
of the residual program are the same rounded series with the stages of the values in the
place of the weighted stage (`RowKernel.leafRow_of_rounded_field`).

## What stays open

No record is shown to satisfy the hypotheses in this module, and the distance is not
evaluated. The mode records of the node, the fits of the three stages, and the sizes,
parities and distances of the stored angular rows are hypotheses.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_mul_le_of_abs_le)
open NavierStokes.Nonuniqueness.Determinant (NodeWords)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows stageData stageCount)

/-! ### The families, the parities and the exact rows -/

/-- The angular family of a component of a velocity is one of the thirteen families of stored
angular rows of the fields, for every index `c`. -/
theorem velocityFamily_lt (c : ℕ) : velocityFamily c < 13 := by
  have h : ∀ b₀ b₁ : Bool, cond b₀ (0 : ℕ) (cond b₁ 3 6) < 13 := by decide
  exact h (Nat.beq c 0) (Nat.beq c 1)

/-- The parity of the occupied slots of the row of the component `k` of the weighted velocity
of an odd field, on the window `2L`: the parity of the stored angular rows of the family of
the component. -/
def velocitySlotParity (k : Fin 3) : ℕ := fieldFamilyParity (velocityFamily k)

variable {M L : ℕ}

/-- **The exact row of the weighted velocity in the form of the program.** For every stored
odd field `B`, every `β` and every component `c < 3`: `massRow B c β` is the combination of
`sin β` times the exact stage `sourceStage B c .divCos β` of the quotient by `cos β`, as the
program scales it, with the exact rows of the family `velocityFamily c`. For the polar
component the factor `4 μ_l` moves from the rows to the stage (`massRow_one_eq_scaled`); the
other two are the definition. -/
theorem massRow_eq_rowCombination_sourceStage (B : CandidateCoefficients M L) (β : ℝ) {c : ℕ}
    (hc : c < 3) :
    massRow B c β =
      rowCombination (fun l ↦ Real.sin β * sourceStage B c .divCos β l)
        (familyLaurent L (velocityFamily c)) := by
  interval_cases c
  · rfl
  · exact massRow_one_eq_scaled B β
  · rfl

/-- **The bound of the distance of a row of the weighted velocity** from the exact row, over
its grid `2^-p`, in the sum over the `4L + 1` slots: the bound `seriesBound` of the series of a
vector at the summed distance `(Ξ + E) / 2^62 + E + L / 2^(m+1)` and of the summed size `Ξ`,
for a stage on the grid `2^-m` at the summed distance `E` from an exact stage of the summed
size `Ξ`, on stored rows with the numbers `A₁`, `η`, plus the rounding `(4L + 1) / 2^(p+1)`. -/
def weightedVelocityErr (m L p : ℕ) (E Ξ : ℝ) (A₁ : ℤ) (η : ℝ) : ℝ :=
  seriesBound ((Ξ + E) / 2 ^ 62 + E + L * (1 / 2 ^ (m + 1))) Ξ A₁ (4 * L + 1) η +
    ((4 * L + 1 : ℕ) : ℝ) / 2 ^ (p + 1)

namespace RowKernel

variable (K : RowKernel)

/-! ### The vector of scalars of a component -/

/-- **The vector of scalars of a component of the weighted velocity is a packed row.** For
every record, node `a` and component `c`: if the stage `K.fieldStage a c 4` of the quotient by
`cos β` is the packed row of integers `x`, `62 + 1 ≤ K.base.w`, and the products of the word
of `sin β` with the entries fit a slot with the rounding offset, then `K.weightedStage a c` is
the packed row of the products rounded by `62` bits, and these fit the slots. -/
theorem weightedStage_eq_zPack (a c : ℕ) {x : ℕ → ℤ}
    (hx : K.fieldStage a c 4 = zPack K.base.w K.base.nF x) (hw : 62 + 1 ≤ K.base.w)
    (hfit : ∀ q < K.base.nF,
      |K.base.sinB a * x q| + 2 ^ (62 - 1) < 2 ^ (K.base.w - 1)) :
    K.weightedStage a c = zPack K.base.w K.base.nF (roundedProduct (K.base.sinB a) x) ∧
      ZFits K.base.w K.base.nF (roundedProduct (K.base.sinB a) x) := by
  have e : K.weightedStage a c =
      zRound K.base.w K.base.nF 62 (Int.mul (K.base.sinB a) (K.fieldStage a c 4)) := rfl
  rw [e, hx]
  exact ⟨OperatorKernel.zRound_mul_zPack (K.base.sinB a) hw hfit,
    zFits_round_of_abs (W := K.base.w) (n := K.base.nF) (s := 62)
      (c := fun q ↦ K.base.sinB a * x q) hfit⟩

/-- **The record of the vector of scalars of a component.** At a node with node words, let
integers `x` at the slots `idx l` have the record `ColsNear` on the grid `2^-m` with exact
values `X`, the numbers `E` and `Ξ`. Then the products with the word of `sin β`, rounded by
`62` bits, have the record with `sin β · X`, the summed distance
`(Ξ + E) / 2^62 + E + L / 2^(m+1)` and the summed size `Ξ`: `ColsNear.roundMul` for the word of
`sin β`, which is within `1 / 2^62` of `sin β`. For every record, node, number `L` of columns
and slot map. -/
theorem colsNear_weightedStage {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β)) {L m : ℕ}
    {idx : Fin L → ℕ} {x : ℕ → ℤ} {X : Fin L → ℝ} {E Ξ : ℝ}
    (hx : ColsNear m (fun l ↦ x (idx l)) X E Ξ) :
    ColsNear m (fun l ↦ roundedProduct (K.base.sinB a) x (idx l)) (fun l ↦ Real.sin β * X l)
      ((Ξ + E) / 2 ^ 62 + E + L * (1 / 2 ^ (m + 1))) Ξ :=
  (hx.roundMul (abs_word_div_sub_le hw.sin) hw.hs).mono (le_of_eq (by ring))
    (le_of_eq (one_mul Ξ))

/-! ### The row as a packed row, its parity and its size -/

/-- **The integer entries of a row of the weighted velocity**, from the entries `y` of the
vector of scalars of the component `c`: at the slot `k` the series of `y` on the stored rows
of the family `velocityFamily c`, for the field `j`, rounded by `r₂` bits. -/
def weightedVelocityEntry (y : ℕ → ℤ) (j c k : ℕ) : ℤ :=
  (K.base.fieldSum y (velocityFamily c) j k + 2 ^ (K.base.r₂ - 1)) / 2 ^ K.base.r₂

/-- **A rounded series of a packed row on the rows of a component is the packed row of
`weightedVelocityEntry`.** For a record with the sizes `LeafSlots` at bounds `2 ^ gS`, `2 ^ gΛ`,
a field `j < F`, a component `c` and every integer `s` that is the packed row of integers `y`
that fit the slots of the fields, with entries at most `2 ^ gS` on the columns of the field
`j`: the rounded leaf of the series of `s` on the stored rows of the family `velocityFamily c`
is the packed row, in the slots of the rows, of the integers `weightedVelocityEntry y j c` on
`K.base.nA` slots. This is the statement of the even program for a rounded leaf of a field
(`OperatorKernel.leafU_seriesOf_zPack`) with its sizes read from `LeafSlots`. The row of the
weighted velocity (`weightedVelocityRow_eq_zPack`) is its case at the vector of the component;
a derivative leaf of the solve (`derivLeaf_eq_zPack`, `Exact/AuxSolve/SolveRowsSound.lean`) is
the same statement at the stage `3 + c` of the node. -/
theorem leafU_series_velocityFamily_eq_zPack {gS gP gΛ gΛP : ℕ}
    (h : K.base.LeafSlots gS gP gΛ gΛP) {j : ℕ} (c : ℕ) {s : ℤ} {y : ℕ → ℤ}
    (hj : j < K.base.F) (hy : s = zPack K.base.w K.base.nF y)
    (hfits : ZFits K.base.w K.base.nF y)
    (hb : ∀ l < K.base.L, |y (K.base.L * j + l)| ≤ 2 ^ gS) :
    K.base.leafU K.base.nA (K.base.series (velocityFamily c) s j) =
      zPack K.base.W K.base.nA (K.weightedVelocityEntry y j c) := by
  have hL0 : (0 : ℤ) ≤ (K.base.L : ℤ) * (2 ^ gS * 2 ^ gΛ) := by positivity
  have hsize := h.size
  subst hy
  exact K.base.leafU_seriesOf_zPack h.w_pos h.round h.wide h.spreadA hfits hj
    (h.rows _ (velocityFamily_lt c)) hb (h.entries _ (velocityFamily_lt c)) h.fit
    (by linarith)

/-- **A row of the weighted velocity is the packed row of `weightedVelocityEntry`.** For a
record with the sizes `LeafSlots` at bounds `2 ^ gS`, `2 ^ gΛ`, a field `j < F`, a node `a`
and a component `c`: if the vector `K.weightedStage a c` is the packed row of integers `y`
that fit the slots of the fields, with entries at most `2 ^ gS` on the columns of the field
`j`, then `K.weightedVelocityRow a j c` is the packed row, in the slots of the rows, of the
integers `weightedVelocityEntry y j c` on `K.base.nA` slots. The case of
`leafU_series_velocityFamily_eq_zPack` at the vector of the component. -/
theorem weightedVelocityRow_eq_zPack {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP)
    {a j : ℕ} (c : ℕ) {y : ℕ → ℤ} (hj : j < K.base.F)
    (hy : K.weightedStage a c = zPack K.base.w K.base.nF y)
    (hfits : ZFits K.base.w K.base.nF y)
    (hb : ∀ l < K.base.L, |y (K.base.L * j + l)| ≤ 2 ^ gS) :
    K.weightedVelocityRow a j c =
      zPack K.base.W K.base.nA (K.weightedVelocityEntry y j c) :=
  K.leafU_series_velocityFamily_eq_zPack h c hj hy hfits hb

/-- **A nonzero entry of a row of the weighted velocity sits on a slot of the parity of its
family.** For a record with `r₂ ≥ 1` whose stored rows of the fields have nonzero entries only
on the slots of the parities `fieldFamilyParity`, all integers `y`, every field `j`, every
component `c` and every slot `q < K.base.nA`: if the entry `q` of `weightedVelocityEntry y j c`
is not zero, then `q` has the parity `fieldFamilyParity (velocityFamily c)`. -/
theorem weightedVelocityEntry_parity (hr : 1 ≤ K.base.r₂)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    (y : ℕ → ℤ) (j c : ℕ) {q : ℕ} (hq : q < K.base.nA)
    (h : K.weightedVelocityEntry y j c q ≠ 0) :
    q % 2 = fieldFamilyParity (velocityFamily c) := by
  have h' : (∑ l ∈ range K.base.L, y (K.base.L * j + l) *
      signedSlot K.base.W₂ q (K.base.lam (velocityFamily c) l) + 2 ^ (K.base.r₂ - 1)) /
        2 ^ K.base.r₂ ≠ 0 := h
  exact parity_of_round_sum_mul_ne_zero hr
    (fun l hl hne ↦ hlam _ (velocityFamily_lt c) l hl q hq hne) h'

/-- **What a passed check of the weighted velocity rows says**, index by index: the guards of
the three vectors of scalars, and the caps of the three rows of the field `j`. -/
theorem weightedVelocityCheck_spec {a j : ℕ} (h : K.weightedVelocityCheck a j = true) :
    (∀ c < 3, zGuard K.base.w K.base.nF (K.base.gS (12 + c)) (K.weightedStage a c) = true) ∧
      ∀ c < 3, zAbsSum K.base.W K.base.nA (K.weightedVelocityRow a j c) ≤ K.base.capY := by
  unfold weightedVelocityCheck at h
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨fun c hc ↦ natAll_spec h'.1 hc,
    fun c hc ↦ Nat.le_of_ble_eq_true (natAll_spec h'.2 hc)⟩

/-- **The entries of the vector of a component are bounded by its guard.** If the vector
`K.weightedStage a c` is the packed row of integers `y` that fit the slots and passes the guard
of the width `K.base.gS (12 + c)`, every entry of `y` below `K.base.nF` is at most
`2 ^ (K.base.gS (12 + c) - 1)` in absolute value. -/
theorem abs_weightedStage_entry_le {a c : ℕ} {y : ℕ → ℤ}
    (hy : K.weightedStage a c = zPack K.base.w K.base.nF y)
    (hfits : ZFits K.base.w K.base.nF y)
    (hG : zGuard K.base.w K.base.nF (K.base.gS (12 + c)) (K.weightedStage a c) = true)
    {q : ℕ} (hq : q < K.base.nF) : |y q| ≤ 2 ^ (K.base.gS (12 + c) - 1) := by
  rw [hy] at hG
  exact abs_le_of_zGuard hfits hG hq

/-- **Every entry of a row of the weighted velocity is at most `2 ^ (W₂ - 1)`.** For a record
with the sizes `LeafSlots` at bounds `2 ^ gS`, `2 ^ gΛ`, integers `y` at most `2 ^ gS` on the
columns of the field `j`, every component `c` and every slot `q < K.base.nA`: a rounded sum of
`L` products stays below the width of a slot of a series. -/
theorem abs_weightedVelocityEntry_le {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP)
    {y : ℕ → ℤ} {j : ℕ} (c : ℕ) (hb : ∀ l < K.base.L, |y (K.base.L * j + l)| ≤ 2 ^ gS)
    {q : ℕ} (hq : q < K.base.nA) :
    |K.weightedVelocityEntry y j c q| ≤ 2 ^ (K.base.W₂ - 1) := by
  have hL0 : (0 : ℤ) ≤ (K.base.L : ℤ) * (2 ^ gS * 2 ^ gΛ) := by positivity
  have hsize := h.size
  unfold weightedVelocityEntry
  exact abs_round_series_le (L := K.base.L) (r := K.base.r₂) (W := K.base.W₂)
    (x := fun l ↦ y (K.base.L * j + l))
    (y := fun l ↦ signedSlot K.base.W₂ q (K.base.lam (velocityFamily c) l)) hb
    (fun l hl ↦ h.entries _ (velocityFamily_lt c) l hl q hq) (by linarith)

/-- **The sum of the absolute values of the entries of a row is at most the cap of the
check.** For a record with the sizes `LeafSlots`, a row that is the packed row of
`weightedVelocityEntry y j c` for integers `y` at most `2 ^ gS` on the columns of the field
`j`, and a number `g` with `g + 1 < W`, `W₂ ≤ g + 1` and `nA 2 ^ g < 2 ^ W - 1`: if the sum of
absolute values that the check computes on the row is at most `K.base.capY`, the absolute
values of the entries add up to at most `K.base.capY`. -/
theorem sum_abs_weightedVelocityEntry_le {gS gP gΛ gΛP : ℕ}
    (h : K.base.LeafSlots gS gP gΛ gΛP) {a j c : ℕ} {y : ℕ → ℤ}
    (hrow : K.weightedVelocityRow a j c =
      zPack K.base.W K.base.nA (K.weightedVelocityEntry y j c))
    (hb : ∀ l < K.base.L, |y (K.base.L * j + l)| ≤ 2 ^ gS) {g : ℕ} (hg : g + 1 < K.base.W)
    (hWg : K.base.W₂ ≤ g + 1) (hA : K.base.nA * 2 ^ g < 2 ^ K.base.W - 1)
    (hcap : zAbsSum K.base.W K.base.nA (K.weightedVelocityRow a j c) ≤ K.base.capY) :
    ∑ q ∈ range K.base.nA, |K.weightedVelocityEntry y j c q| ≤ (K.base.capY : ℤ) := by
  rw [hrow] at hcap
  exact sum_abs_le_of_zAbsSum_zPack_le hg le_rfl
    (fun q hq ↦ (K.abs_weightedVelocityEntry_le h c hb hq).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) hA hcap

/-! ### The distance from the exact row -/

section Exact

variable (B : CandidateCoefficients M L) {β : ℝ}

/-- **The entries of a row of the weighted velocity are near the exact row.** For a record
with `L` columns and `1 ≤ r₂`, a stored odd field `B`, a component `c < 3`: let the series of
the row have the record `SeriesNear` of its integer scalars `y` on the columns of the field
`j` and of its stored rows, against `sin β` times the exact stage of the quotient by `cos β`
and the exact rows of the family `velocityFamily c`. Then the integers
`weightedVelocityEntry y j c` over the grid `2 ^ p`, `m + b = r₂ + p`, are within
`seriesBound + n / 2 ^ (p + 1)` of `massRow B c β`, in the sum over the `n` slots. This is the
bound of a rounded leaf of the residual program (`sum_abs_leafRow_sub_le_of_rounded_field`)
at another vector. -/
theorem sum_abs_weightedVelocityEntry_sub_le (hL : K.base.L = L) {m b p n : ℕ}
    (hr : 1 ≤ K.base.r₂) (hp : m + b = K.base.r₂ + p) {y : ℕ → ℤ} {j c : ℕ} (hc : c < 3)
    {E Hs η : ℝ} {A₁ : ℤ}
    (h : SeriesNear m b n (fun l ↦ y (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l))
      (fun l ↦ Real.sin β * sourceStage B c .divCos β l)
      (familyLaurent L (velocityFamily c)) E Hs A₁ η) :
    ∑ k ∈ range n, |(K.weightedVelocityEntry y j c k : ℝ) / 2 ^ p - massRow B c β k| ≤
      seriesBound E Hs A₁ n η + n / 2 ^ (p + 1) := by
  subst hL
  rw [massRow_eq_rowCombination_sourceStage B β hc]
  simp only [weightedVelocityEntry, OperatorKernel.fieldSum]
  exact sum_abs_round_div_sub_le_of_stored
    (s := fun l ↦ y (K.base.L * j + l))
    (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l)) hr hp
    h.scal h.size h.rows h.rows_nonneg h.near h.near_nonneg

/-- **The entries of a row of the weighted velocity are near the exact row, from the stage.**
For a record with `L` columns and `1 ≤ r₂`, a stored odd field `B`, a component `c < 3` and a
node `a` with node words of `β`: let integers `x` on the columns of the field `j` have the
record `ColsNear` on the grid `2^-m` with the exact stage `sourceStage B c .divCos β` of the
quotient by `cos β`, the numbers `E` and `Ξ`, and let the stored angular rows have the record
`AngularNear` on the grid `2^-b`, with `m + b = r₂ + p`. Then the integers
`weightedVelocityEntry` of the rounded products of `x` with the word of `sin β`, over `2^p`,
are within `weightedVelocityErr m L p E Ξ (A₁ f) (η f)` of `massRow B c β`, in the sum over
the `4L + 1` slots, for the family `f = velocityFamily c`. -/
theorem sum_abs_weightedVelocityEntry_sub_le_of_stage {Kp : ℕ} (hL : K.base.L = L)
    {a j c : ℕ} (hc : c < 3)
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    {m b p : ℕ} (hr : 1 ≤ K.base.r₂) (hp : m + b = K.base.r₂ + p) {x : ℕ → ℤ} {E Ξ : ℝ}
    (hcols : ColsNear m (fun l : Fin L ↦ x (K.base.L * j + l)) (sourceStage B c .divCos β)
      E Ξ)
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear L Kp b A₁ η P₁ ηP) :
    ∑ q ∈ range (4 * L + 1),
        |(K.weightedVelocityEntry (roundedProduct (K.base.sinB a) x) j c q : ℝ) / 2 ^ p -
          massRow B c β q| ≤
      weightedVelocityErr m L p E Ξ (A₁ (velocityFamily c)) (η (velocityFamily c)) := by
  have hf := velocityFamily_lt c
  have hS : SeriesNear m b (4 * L + 1)
      (fun l ↦ roundedProduct (K.base.sinB a) x (K.base.L * j + l))
      (fun l q ↦ signedSlot K.base.W₂ q (K.base.lam (velocityFamily c) l))
      (fun l ↦ Real.sin β * sourceStage B c .divCos β l)
      (familyLaurent L (velocityFamily c))
      ((Ξ + E) / 2 ^ 62 + E + L * (1 / 2 ^ (m + 1))) Ξ
      (A₁ (velocityFamily c)) (η (velocityFamily c)) :=
    SeriesNear.of_colsNear
      (s := fun l ↦ roundedProduct (K.base.sinB a) x (K.base.L * j + l))
      (Λ := fun l q ↦ signedSlot K.base.W₂ q (K.base.lam (velocityFamily c) l))
      (K.colsNear_weightedStage hw (idx := fun l : Fin L ↦ K.base.L * j + l) (x := x) hcols)
      (hN.rows _ hf) (hN.rows_nonneg _ hf) (hN.near _ hf) (hN.near_nonneg _ hf)
  exact K.sum_abs_weightedVelocityEntry_sub_le B hL hr hp
    (y := roundedProduct (K.base.sinB a) x) hc hS

/-- **The three rows of the weighted velocity of a field at a node are near the rows of its
weighted tables, from the stages.** For a record `K` with the angular size `L` of the fields,
a stored odd field `B` with this size, a node `a` with node words of `β` (`hw`) that passes the
check of the field `j` of the record (`hcheck`), let

* the three stages `K.fieldStage a c 4` of the quotient by `cos β` be packed rows of integers
  `x c` (`hx`) whose products with the word of `sin β` fit their slots (`hw62`, `hfit`);
* the stages of the field `j` over `2^m` be within `E c` of the exact stages
  `sourceStage B c .divCos β` in the sum over the columns, with sizes `Ξ c` (`hcols`);
* the stored angular rows have the sizes `LeafSlots` (`hslots`) for a bound of the entries of
  the vectors that the guard widths give (`hgS`), the parities of the odd family (`hlam`) and
  the distances `AngularNear` from the exact rows on the grid `2^-b`, with
  `m + b = r₂ + p` and `1 ≤ r₂` (`hN`, `hp`, `hr`);
* a number `g` leave room in the slots of the rows (`hg`, `hWg`, `hA`);
* `ε` bound the three numbers `weightedVelocityErr` (`hε`).

Then the three integers `K.weightedVelocityRow a j k` have `VelocityRowsNear` on the window
`2L`, with the scale `2^p`, the parities `velocitySlotParity`, the cap `K.base.capY` and the
distance `ε` from the Laurent rows of the tables `B.weightedVelocityTrig` at `β`. -/
theorem weightedVelocityRowsNear_of_stage {Kp : ℕ} (hL : K.base.L = L) {a j : ℕ}
    (hj : j < K.base.F)
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    {x : ℕ → ℕ → ℤ} (hx : ∀ c < 3, K.fieldStage a c 4 = zPack K.base.w K.base.nF (x c))
    (hw62 : 62 + 1 ≤ K.base.w)
    (hfit : ∀ c < 3, ∀ q < K.base.nF,
      |K.base.sinB a * x c q| + 2 ^ (62 - 1) < 2 ^ (K.base.w - 1))
    {m b p : ℕ} (hr : 1 ≤ K.base.r₂) (hp : m + b = K.base.r₂ + p) {E Ξ : ℕ → ℝ}
    (hcols : ∀ c < 3, ColsNear m (fun l : Fin L ↦ x c (K.base.L * j + l))
      (sourceStage B c .divCos β) (E c) (Ξ c))
    {gS gP gΛ gΛP : ℕ} (hslots : K.base.LeafSlots gS gP gΛ gΛP)
    (hgS : ∀ c < 3, K.base.gS (12 + c) ≤ gS + 1)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear L Kp b A₁ η P₁ ηP)
    {g : ℕ} (hg : g + 1 < K.base.W) (hWg : K.base.W₂ ≤ g + 1)
    (hA : K.base.nA * 2 ^ g < 2 ^ K.base.W - 1)
    (hcheck : K.weightedVelocityCheck a j = true) {ε : ℝ}
    (hε : ∀ c < 3, weightedVelocityErr m L p (E c) (Ξ c) (A₁ (velocityFamily c))
      (η (velocityFamily c)) ≤ ε) :
    VelocityRowsNear K.base.W (2 * K.base.L) (2 ^ p) velocitySlotParity K.base.capY
      (fun k ↦ K.weightedVelocityRow a j k) (fun k ↦ B.weightedVelocityTrig k) β ε := by
  subst hL
  obtain ⟨hguard, hcaps⟩ := K.weightedVelocityCheck_spec hcheck
  have hnA : K.base.nA = 4 * K.base.L + 1 := rfl
  intro k
  have hk : (k : ℕ) < 3 := k.isLt
  -- the vector of the component: a packed row, with the bound of its entries from the guard
  obtain ⟨hy, hyfits⟩ := K.weightedStage_eq_zPack a k (hx k hk) hw62 (hfit k hk)
  have hb : ∀ l < K.base.L,
      |roundedProduct (K.base.sinB a) (x k) (K.base.L * j + l)| ≤ 2 ^ gS := fun l hl ↦
    (K.abs_weightedStage_entry_le hy hyfits (hguard k hk) (K.mul_add_lt_nF hj hl)).trans
      (pow_le_pow_right₀ (by norm_num) (by have := hgS k hk; omega))
  -- the row: a packed row, with the cap of the check
  have hrow := K.weightedVelocityRow_eq_zPack hslots k hj hy hyfits hb
  have hcap := K.sum_abs_weightedVelocityEntry_le hslots hrow hb hg hWg hA (hcaps k hk)
  -- the distance from the exact row, then from the Laurent row of the table
  have hmass := (K.sum_abs_weightedVelocityEntry_sub_le_of_stage B rfl hk hw hr hp
    (x := x k) (hcols k hk) hN).trans (hε k hk)
  rw [← hnA] at hmass
  have hdist : ∑ q ∈ range K.base.nA,
      |(K.weightedVelocityEntry (roundedProduct (K.base.sinB a) (x k)) j k q : ℝ) / 2 ^ p -
        velocityLaurentRow (fun k ↦ B.weightedVelocityTrig k) β (2 * K.base.L) k q| ≤ ε := by
    refine le_of_eq_of_le (sum_congr rfl fun q hq ↦ ?_) hmass
    have hq' : q < 2 * (2 * K.base.L) + 1 := by
      have := mem_range.mp hq
      omega
    rw [massRow_eq_velocityLaurentRow B β k hq']
  have hP : PackedRowNear K.base.W K.base.nA (2 ^ p) (velocitySlotParity k) K.base.capY
      (K.weightedVelocityRow a j k)
      (velocityLaurentRow (fun k ↦ B.weightedVelocityTrig k) β (2 * K.base.L) k) ε := by
    rw [hrow]
    exact PackedRowNear.of_zPack_of_lt
      (fun q hq h ↦ K.weightedVelocityEntry_parity hr hlam _ j k hq h) hcap hdist
  rw [show K.base.nA = 2 * (2 * K.base.L) + 1 by omega] at hP
  exact hP

end Exact

/-! ### The rows of a field of the record at a node -/

/-- **The three rows of the weighted velocity of a field at a node are near the rows of its
weighted tables.** For a record `K` with 150 angular columns and rows on the grid `2^-80`
(`hr₂`); a stored odd field `B` whose velocity coefficients the rows of the field `j` of the
record hold on the grid `2^-D` (`hrows`); an angle `β` with node words at the node `a` (`hw`)
and with the numbers of the two mode families of the quotient by `cos β` at `a` near the
modes, with weights `WE`, `WO` (`hmE`, `hmO`, `hcE`, `hcO`); let

* the radial and the swirl rows of every field of the record fit `150` slots (`hrad`, `hsw`),
  and the shift `r` of the first stages be that of the grids: `r + e = D + 62` for the grid
  `2^-e` of the stages, with `1 ≤ r` (`he`, `hr`);
* the sums of the three stages of the quotient by `cos β` fit their slots, for every field of
  the record (`hfit0`, `hfit1`, `hfit2`: the fields `rad`, `pol`, `sw` of `StageFits` at the
  transform `4`), and the widths leave room for the bound `2^bs` of the entries of a stage
  times the word of `sin β` (`hbs`, `hwb`);
* the weighted sums of the data rows of the field `j` against the weights pass
  `weightedBlockCheck` with the caps `capF c` (`hchF`);
* the stored angular rows have the sizes, parities and distances of
  `residualRowsNear_of_stages` (`hslots`, `hgS`, `hlam`, `hN`, `hW`, `hX`), on the grid
  `2^-bΛ` with `e + bΛ = 160` (`hmb`);
* `ε` bound the three numbers `weightedVelocityErr` at the stage numbers of the caps (`hε`);
* the node pass the check of the weighted velocity rows of the field `j` (`hcheck`).

Then the three integers `K.weightedVelocityRow a j k` have `VelocityRowsNear` on the window
`2L`, with the scale `2^80`, the parities `velocitySlotParity`, the cap `K.base.capY` and the
distance `ε` from the Laurent rows of the tables `B.weightedVelocityTrig` at `β`. -/
theorem weightedVelocityRowsNear {Kp : ℕ} (hL : K.base.L = 150) (hr₂ : K.base.r₂ = 80)
    {B : CandidateCoefficients K.base.M 150} {β : ℝ} {a j : ℕ} (hj : j < K.base.F)
    -- the data rows
    {D d e : ℕ} (hrows : FieldRows B D K.base.w d (K.rad j) (K.sw j))
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hr : 1 ≤ K.base.r) (he : K.base.r + e = D + 62)
    -- the node
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    {WE WO : ℕ → ℕ}
    (hmE : ModesNear (K.base.M + 1) (laterMode .divCos) β (K.laterCoef a 4)
      (betaBiasE K.base.M) WE)
    (hmO : ModesNear (K.base.M + 1) (firstMode K.base.M .divCos) β (K.firstCoef a 4)
      (betaBiasE K.base.M) WO)
    (hcE : ∀ m < K.base.M, K.laterCoef a 4 m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ m < K.base.M, K.firstCoef a 4 m ≤ 2 * betaBiasE K.base.M)
    -- the fits of the three stages of the quotient by `cos β`, and the widths
    (hfit0 : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 0) (betaBiasE K.base.M)
          (mergedCoef K.base.M (K.laterCoef a 4) (K.firstCoef a 4))
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 0) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    (hfit1 : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 1) (polarBias K.base.M)
          (polarCoef K.base.M (K.laterCoef a 4) (K.firstCoef a 4))
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 1) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    (hfit2 : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 2) (betaBiasE K.base.M) (K.laterCoef a 4)
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 2) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    {bs : ℕ} (hbs : K.base.w - 1 = bs + K.base.r) (hwb : bs + 66 ≤ K.base.w)
    -- the caps of the weighted sums of the data of the field
    {capF : ℕ → ℕ → ℕ}
    (hchF : ∀ c < 3, weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
      (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) (K.sourceWeight c WE WO)
      (capF c) = true)
    -- the stored angular rows
    {bΛ : ℕ} (hmb : e + bΛ = 160) {gS gP gΛ gΛP : ℕ}
    (hslots : K.base.LeafSlots gS gP gΛ gΛP) (hgS : ∀ c < 3, K.base.gS (12 + c) ≤ gS + 1)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear 150 Kp bΛ A₁ η P₁ ηP)
    (hW : K.base.W₂ + 62 < K.base.W)
    (hX : K.base.nX * 2 ^ (K.base.W₂ + 61) < 2 ^ K.base.W - 1)
    -- the check and the distance
    (hcheck : K.weightedVelocityCheck a j = true) {ε : ℝ}
    (hε : ∀ c < 3, weightedVelocityErr e 150 80
      ((capF c 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1)) ((capF c 0 : ℝ) / 2 ^ D)
      (A₁ (velocityFamily c)) (η (velocityFamily c)) ≤ ε) :
    VelocityRowsNear K.base.W (2 * K.base.L) (2 ^ 80) velocitySlotParity K.base.capY
      (fun k ↦ K.weightedVelocityRow a j k) (fun k ↦ B.weightedVelocityTrig k) β ε := by
  have hrw : K.base.r + 1 ≤ K.base.w := by omega
  -- the three stages as packed rows
  have hx : ∀ c < 3, K.fieldStage a c 4 =
      zPack K.base.w K.base.nF
        (K.stageFromEntry c (K.laterCoef a 4) (K.firstCoef a 4)) := by
    intro c hc
    interval_cases c
    · exact K.fieldStage_zero_eq_zPack a 4 hL hrw hrad hsw hfit0
    · exact K.fieldStage_one_eq_zPack a 4 hL hrw hrad hsw hfit1
    · exact K.fieldStage_two_eq_zPack a 4 hL hrw hrad hsw hfit2
  -- the products with the word of `sin β`, which is at most `2^63`
  have hfit : ∀ c < 3, ∀ q < K.base.nF,
      |K.base.sinB a * K.stageFromEntry c (K.laterCoef a 4) (K.firstCoef a 4) q| +
        2 ^ (62 - 1) < 2 ^ (K.base.w - 1) := fun c hc q hq ↦
    abs_add_half_lt (s := 62) (g := 63)
      (abs_mul_le_of_abs_le ((abs_nodeWords_le hw).1.trans (by norm_num))
        (K.abs_stageFromEntry_le hL hr hbs hfit0 hfit1 hfit2 hc hq)) (by norm_num)
      (by omega)
  have hnAX : K.base.nA ≤ K.base.nX := by
    have e1 : K.base.nA = 4 * K.base.L + 1 := rfl
    have e2 : K.base.nX = 4 * (K.base.L + K.base.K) + 3 := rfl
    omega
  exact K.weightedVelocityRowsNear_of_stage B hL hj hw
    (x := fun c ↦ K.stageFromEntry c (K.laterCoef a 4) (K.firstCoef a 4)) hx (by omega) hfit
    (m := e) (p := 80) (by omega) (by omega)
    (E := fun c ↦ (capF c 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
    (Ξ := fun c ↦ (capF c 0 : ℝ) / 2 ^ D)
    (fun c hc ↦ K.colsNear_sourceStage_of_check hL hrows hr he hmE hmO hcE hcO hc
      (hchF c hc))
    hslots hgS hlam hN (g := K.base.W₂ + 61) (by omega) (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hnAX) hX) hcheck hε

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
