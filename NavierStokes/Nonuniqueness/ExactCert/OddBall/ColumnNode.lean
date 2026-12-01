/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Programs
public import NavierStokes.Nonuniqueness.Exact.OddBall.FieldNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.OddQRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kernel of a block of residual columns at a node: what the slots of a pair hold

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the pairings on the
ball of radius `32` of the 25 raw residual columns `E_j = Q ψ̄_j + T_j` with each other and with
the fields `Q ψ̄_i`. At a node `r = 32 u / v` the program `blockOut u v s tabs g` runs the node
kernel on 30 fields divided by `2^s`: the 25 columns with stored tables, and five fields
`Q ψ̄_i` without tables. What do the two slots of a pair of its output say about the angular
pairing of the two fields at the radius of the node, when the flag of the output is `1`?

## The idea

The node theorem of the kernel for a list of fields `T + Q ψ` (`wideNodeOut_fields_cs`,
`Exact/OddBall/FieldNode.lean`) asks for facts about three inputs. The rows of the 25 retained
odd eigenfunctions are level 8's and are certified for every node. The entry rows of `Q` are
an argument here: they are taken as near `σ` times the entries of the November `Q`, with
exactly symmetric or antisymmetric coefficients. The
tables are an argument too: the table of the column `a` is taken as near minus `σ` times the
frame components of a field `T_a`, for arbitrary fields `T_a`. The list of a block has two
kinds of entries, so the coefficients, the exact tables and the errors of the 25 columns are
continued by zero to the five entries without tables.

With these inputs the target of the kernel for the entry `k` is `σ √(2π)` times the frame
components of the field `X_k = T_k + Q ψ̄_k` (a column) or `X_k = Q ψ̄_{5 g + k - 25}`: the
operator of `Q` acts on frame components by its matrix, and `2 / √(2/π) = √(2π)`. By Parseval
in the spherical frame the pairing of two targets against `sin θ` is `σ² 2π` times the angular
integral of `⟨X_a, X_b⟩`. The kernel divides nothing by itself: with `σ = 2^(-s)` its pairings
are `4^(-s)` times those of the fields.

## Main results

* `isWideTable_indicator`, `wideTableNear_indicator` (all families of tables of the 25
  columns): the coefficients, exact tables, errors and bounds continued by zero from `25` on
  meet what the node theorem asks of the table of an entry (`IsWideTable`, `WideTableNear`).
* `length_nodeFields`, `nodeFields_getElem_of_lt`, `nodeFields_getElem_of_le` (all `tabs`, `g`):
  the 30 entries of the list of a block.
* `blockMode`, `blockField`, `blockRho` (definitions): the mode field, the field and the
  pointwise error of the rows of an entry.
* `blockOut_eq` (all nodes, scales, tables and blocks): `blockOut` is the kernel `wideNodeOut`
  on the scaled entry rows.
* `blockOut_cs` (one example, the November data; all nodes `0 < u ≤ v`, all scales `s`, all
  blocks `g < 5`, all fields `T`, tables and bounds; the certificate of the scaled entry rows,
  the facts about the tables and the flag are hypotheses): for `a ≤ b < 30` the value of the
  pair is within `RE + √6 (ρ_b √(K_aa + RE) + ρ_a √(K_bb + RE)) + 6 ρ_a ρ_b` of
  `σ² 2π ∫₀^π ⟨X_a, X_b⟩ sin θ dθ`, with `RE = sectorQRE 4`.
* `abs_blockPairValue_le` (the same scope, without the fields): `|K_ab| ≤ 6 · 4² + RE`.
* `blockOut_zero_cs` (the scale `s = 0`; the facts about the tables and the flag are
  hypotheses): the statement of `blockOut_cs` with `σ = 1` and the certified entry rows.

## Relations

`wideNodeOut_fields_cs`, `tableTarget_eq_inner`, `sinForm_tableTarget_eq`, `IsWideTable`,
`WideTableNear` (`Exact/OddBall/FieldNode.lean`): the node theorem for any list of fields
`T + Q ψ` over any sector data, of which `blockOut_cs` is the case of this block;
`abs_widePairValue_le_of_flag`
(`Exact/OddBall/NodeBound.lean`); the programs `blockOut`, `nodeFields`, `storedTable`,
`scaledEntryRows` (`ExactCert/OddBall/Programs.lean`); `oddPsiNodeInputs`,
`abs_fieldTrig_oddPsi_sub_le`, `oddPsiFun_point` (`Exact/Forcing/NovemberFieldRows.lean`);
`entryRowsAt_compensation` (`ExactCert/Forcing/EntryRows.lean`);
`Expansion.inner_frame_operator_sum_frame` (`Exact/Forcing/CrossTarget.lean`); `sectorQRE`
(`Exact/Forcing/SectorQNode.lean`); level 8's `gramMomentZ_eq`, `abs_momentFixed48_le` and
`zeroTable_get`. The certificate of the entry rows at a scale `s ≥ 1` and the corollary
`blockOut_scaled_cs` are in `ExactCert/OddBall/ScaledEntryRows.lean`. The twins
for the even sector and a stored table are `November.inverseBall_node_cs`
(`Exact/InverseResidual/BallNode.lean`), `inverseBallTarget_eq_inner` and
`sinForm_inverseBallTarget_eq` (`Exact/InverseResidual/BallTarget.lean`); the twin for the odd
sector and a block of stored fields is `November.crossBlock_node_cs`
(`Exact/OddFields/BallBlockNode.lean`). `oddPsiData_nFields` is the odd twin of
`November.evenPsiData_nFields`.

## What stays open

The certificate of the entry rows `scaledEntryRows s u v` is a hypothesis of `blockOut_cs`. It
is proved here for the scale `0`, and for `s ≥ 1` in `ExactCert/OddBall/ScaledEntryRows.lean`
from the guard of the unscaled rows. The facts about the tables (`IsWideTable`,
`WideTableNear`, the packed rows of `storedTable`) and the flag are hypotheses here: they are
the statements about `columnTable` and the kernel check of a node.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.November (entryKind oddPsiData nodeEntryRows
  entryRowCoeff entryRowsAt_compensation compensation_isSin oddPsiNodeInputs oddPsiNum
  oddPsiModel abs_fieldTrig_oddPsi_sub_le oddRowError oddRowError_nonneg oddCoeff oddPsiFun
  oddPsiFun_point compensation Q)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The tables of the columns, continued by zero -/

/-- **The rows of the columns, continued by zero.** If the rows `tc a` of the columns `a < 25`
are tables on the window `399`, then so are the rows of every entry `k` of the family that is
`tc k` for `k < 25` and `0` from `25` on. -/
theorem isWideTable_indicator {tc : ℕ → Fin 3 → Bool → ℕ → ℤ}
    (h : ∀ a < 25, IsWideTable (tc a)) (k : ℕ) : IsWideTable ((Set.Iio 25).indicator tc k) := by
  by_cases hk : k < 25
  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hk) tc]
    exact h k hk
  · have hk' : k ∉ Set.Iio 25 := fun h' ↦ hk (Set.mem_Iio.mp h')
    rw [Set.indicator_of_notMem hk' tc]
    exact isWideTable_zero

/-- **The tables of the columns, continued by zero.** If the fields of the rows `tc a` of the
columns `a < 25` are within `εt a` of exact tables `ta a` bounded by `τ a`, then the same holds
for every entry `k` of the four families continued by `0` from `25` on. -/
theorem wideTableNear_indicator {tc : ℕ → Fin 3 → Bool → ℕ → ℤ} {ta : ℕ → Fin 3 → ℝ → ℝ}
    {εt τ : ℕ → ℝ} (h : ∀ a < 25, WideTableNear (tc a) (ta a) (εt a) (τ a)) (k : ℕ) :
    WideTableNear ((Set.Iio 25).indicator tc k) ((Set.Iio 25).indicator ta k)
      ((Set.Iio 25).indicator εt k) ((Set.Iio 25).indicator τ k) := by
  by_cases hk : k < 25
  · have hk' : k ∈ Set.Iio 25 := Set.mem_Iio.mpr hk
    rw [Set.indicator_of_mem hk' tc, Set.indicator_of_mem hk' ta, Set.indicator_of_mem hk' εt,
      Set.indicator_of_mem hk' τ]
    exact h k hk
  · have hk' : k ∉ Set.Iio 25 := fun h' ↦ hk (Set.mem_Iio.mp h')
    rw [Set.indicator_of_notMem hk' tc, Set.indicator_of_notMem hk' ta,
      Set.indicator_of_notMem hk' εt, Set.indicator_of_notMem hk' τ]
    exact wideTableNear_zero

/-! ### The list of the fields of a block -/

/-- The list of the fields of a block has `30` entries. -/
theorem length_nodeFields (tabs : ℕ → ℕ) (g : ℕ) : (nodeFields tabs g).length = 30 := by
  unfold nodeFields
  rw [List.append_eq, List.length_append, List.length_map, List.length_map, List.length_range,
    List.length_range]

/-- The entry `k < 25` of the list of a block, as an optional value: the column `k` with the
stored table of its group. -/
theorem getElem?_nodeFields_of_lt (tabs : ℕ → ℕ) (g : ℕ) {k : ℕ} (hk : k < 25) :
    (nodeFields tabs g)[k]? = some (k, storedTable (tabs (k / 5)) (k % 5)) := by
  unfold nodeFields
  rw [List.append_eq,
    List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hk),
    List.getElem?_map, List.getElem?_range hk, Option.map_some]

/-- The entry `25 ≤ k < 30` of the list of a block, as an optional value: the mode field
`5 g + (k - 25)` with the zero table. -/
theorem getElem?_nodeFields_of_le (tabs : ℕ → ℕ) (g : ℕ) {k : ℕ} (hk : 25 ≤ k) (hk' : k < 30) :
    (nodeFields tabs g)[k]? = some (5 * g + (k - 25), zeroTable) := by
  have h : (nodeFields tabs g)[k]? = some (Nat.add (Nat.mul 5 g) (k - 25), zeroTable) := by
    unfold nodeFields
    rw [List.append_eq,
      List.getElem?_append_right (by rw [List.length_map, List.length_range]; exact hk),
      List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range (show k - 25 < 5 by omega), Option.map_some]
  exact h

/-- **The first `25` entries of the list of a block** are the columns: the entry `k < 25` is
the mode field `k` with the stored table of the column `k`. -/
theorem nodeFields_getElem_of_lt (tabs : ℕ → ℕ) (g : ℕ) {k : ℕ} (hk : k < 25)
    (h : k < (nodeFields tabs g).length) :
    (nodeFields tabs g)[k]'h = (k, storedTable (tabs (k / 5)) (k % 5)) :=
  (List.getElem_eq_iff h).mpr (getElem?_nodeFields_of_lt tabs g hk)

/-- **The last five entries of the list of a block** are the fields without tables: the entry
`k ≥ 25` is the mode field `5 g + (k - 25)` with the zero table. -/
theorem nodeFields_getElem_of_le (tabs : ℕ → ℕ) (g : ℕ) {k : ℕ} (hk : 25 ≤ k)
    (h : k < (nodeFields tabs g).length) :
    (nodeFields tabs g)[k]'h = (5 * g + (k - 25), zeroTable) :=
  (List.getElem_eq_iff h).mpr
    (getElem?_nodeFields_of_le tabs g hk (lt_of_lt_of_eq h (length_nodeFields tabs g)))

/-- **The mode field of the entry `k` of the block `g`**, as an index of the 25 retained odd
eigenfunctions: `k` for a column `k < 25`, and `5 g + (k - 25)` for the entries from `25` on.
The number is reduced modulo `25`, which changes nothing for `g < 5` and `k < 30`. -/
def blockMode (g k : ℕ) : Fin 25 := Fin.ofNat 25 (if k < 25 then k else 5 * g + (k - 25))

/-- The mode field of a column is the column. -/
theorem blockMode_of_lt (g : ℕ) {k : ℕ} (hk : k < 25) : blockMode g k = ⟨k, hk⟩ := by
  unfold blockMode
  rw [ite_eq_left hk]
  exact Fin.ext ((Fin.val_ofNat 25 k).trans (Nat.mod_eq_of_lt hk))

/-- The mode field of the entry `25 + t` of the block `g` is `5 g + t`. -/
theorem blockMode_add {g t : ℕ} (h : 5 * g + t < 25) : blockMode g (25 + t) = ⟨5 * g + t, h⟩ := by
  unfold blockMode
  rw [ite_eq_right (show ¬25 + t < 25 by omega), Nat.add_sub_cancel_left]
  exact Fin.ext ((Fin.val_ofNat 25 _).trans (Nat.mod_eq_of_lt h))

/-- The mode field of an entry `25 ≤ k < 30` of a block `g < 5`, as a number. -/
theorem blockMode_val_of_le {g k : ℕ} (hg : g < 5) (hk : 25 ≤ k) (hk' : k < 30) :
    (blockMode g k : ℕ) = 5 * g + (k - 25) := by
  unfold blockMode
  rw [ite_eq_right (Nat.not_lt.mpr hk)]
  exact (Fin.val_ofNat 25 _).trans (Nat.mod_eq_of_lt (by omega))

/-- **The mode field of every entry of the list of a block** `g < 5` is `blockMode g k`. -/
theorem nodeFields_getElem_fst (tabs : ℕ → ℕ) {g : ℕ} (hg : g < 5) {k : ℕ}
    (h : k < (nodeFields tabs g).length) :
    ((nodeFields tabs g)[k]'h).1 = (blockMode g k : ℕ) := by
  by_cases hk : k < 25
  · exact (congrArg Prod.fst (nodeFields_getElem_of_lt tabs g hk h)).trans
      (congrArg Fin.val (blockMode_of_lt g hk)).symm
  · exact (congrArg Prod.fst (nodeFields_getElem_of_le tabs g (Nat.le_of_not_lt hk) h)).trans
      (blockMode_val_of_le hg (Nat.le_of_not_lt hk)
        (lt_of_lt_of_eq h (length_nodeFields tabs g))).symm

/-- The odd sector data of the November eigenvectors hold `25` fields. The even twin is
`November.evenPsiData_nFields`. -/
theorem oddPsiData_nFields : oddPsiData.nFields = 25 := rfl

/-- Every entry of the list of a block `g < 5` names a mode field of the odd sector data. -/
theorem nodeFields_fst_lt (tabs : ℕ → ℕ) {g : ℕ} (hg : g < 5) :
    ∀ f ∈ nodeFields tabs g, f.1 < oddPsiData.nFields := by
  intro f hf
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  rw [nodeFields_getElem_fst tabs hg hk, oddPsiData_nFields]
  exact (blockMode g k).isLt

/-- **The table rows of every entry of the list of a block.** If the six rows of the stored
table of every column `a < 25` are the packed rows of coefficients `tc a`, then the rows of the
table of the entry `k` are the packed rows of the coefficients continued by zero from `25` on:
the last five entries have the zero table. -/
theorem nodeFields_get_eq {tabs : ℕ → ℕ} {tc : ℕ → Fin 3 → Bool → ℕ → ℤ}
    (hget : ∀ a < 25, ∀ i τ,
      (storedTable (tabs (a / 5)) (a % 5)).get i τ = zPack 128 799 (tc a i τ))
    (g : ℕ) {k : ℕ} (h : k < (nodeFields tabs g).length) (i : Fin 3) (τ : Bool) :
    ((nodeFields tabs g)[k]'h).2.get i τ = zPack 128 799 ((Set.Iio 25).indicator tc k i τ) := by
  by_cases hk : k < 25
  · rw [nodeFields_getElem_of_lt tabs g hk h, Set.indicator_of_mem (Set.mem_Iio.mpr hk) tc]
    exact hget k hk i τ
  · have hk' : k ∉ Set.Iio 25 := fun h' ↦ hk (Set.mem_Iio.mp h')
    rw [nodeFields_getElem_of_le tabs g (Nat.le_of_not_lt hk) h, Set.indicator_of_notMem hk' tc]
    exact (zeroTable_get i τ).trans ((zPack_zero 128 601).trans (zPack_zero 128 799).symm)

/-! ### The program of a block and the rows of its mode fields -/

/-- **The kernel of a block is the node kernel for a list of fields** on the scaled entry rows,
the odd sector data, the node rows of the odd modes reduced modulo `2 ^ (80 · 1260)` and the
list `nodeFields tabs g`, with the caps of the odd family. The program writes the reduction
with `Nat.mod` and `Nat.pow`; the statements about the node rows write `%` and `^`. -/
theorem blockOut_eq (u v s : ℕ) (tabs : ℕ → ℕ) (g : ℕ) :
    blockOut u v s tabs g =
      wideNodeOut entryKind oddPsiData (scaledEntryRows s u v) gramMomentZ
        (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
        (nodeFields tabs g) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58) := by
  have hmod : ∀ x m : ℕ, Nat.mod x (Nat.pow 2 m) = x % 2 ^ m := fun _ _ ↦ rfl
  unfold blockOut
  rw [hmod (oddRadialValueAt 0 u v) (80 * 1260), hmod (oddRadialValueAt 1 u v) (80 * 1260)]

/-- The flag of a block, slot `930` of its output, in the form that the node theorem of the
kernel for a list of fields takes: slot `n (n + 1)` for the length `n` of the list. -/
theorem flag_nodeFields {u v s : ℕ} {tabs : ℕ → ℕ} {g : ℕ}
    (hflag : slot 128 930 (blockOut u v s tabs g) = 1) :
    slot 128 ((nodeFields tabs g).length * ((nodeFields tabs g).length + 1))
      (wideNodeOut entryKind oddPsiData (scaledEntryRows s u v) gramMomentZ
        (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
        (nodeFields tabs g) (2 ^ 57) (12 * 2 ^ 52) (2 ^ 58)) = 1 := by
  rw [length_nodeFields, ← blockOut_eq u v s tabs g]
  exact hflag

/-- **The rows of the mode field of an entry against the eigenfunction.** At a point `u / v` of
`[0, 1]`, for every entry `k` of the list of a block `g < 5`, every direction `I` of the
spherical frame and every polar angle `θ`, the two-sided sum of the coefficients of the row of
its mode field is within `oddRowError` of `1 / √(2/π)` times the frame component `I` of the
eigenfunction `blockMode g k` at radius `32 u / v` and polar angle `θ`. -/
theorem abs_fieldTrig_nodeFields_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (tabs : ℕ → ℕ)
    {g : ℕ} (hg : g < 5) {k : ℕ} (h : k < (nodeFields tabs g).length) (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel oddPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (oddRows.cwOf oddPsiNum 25 25) angA0Of
          angA1Of ((nodeFields tabs g)[k]'h).1) I θ -
        1 / √(2 / π) * oddRows.frame oddCoeff (blockMode g k) (32 * u / v) θ I| ≤
      oddRowError := by
  rw [nodeFields_getElem_fst tabs hg h]
  have h' := abs_fieldTrig_oddPsi_sub_le hv huv (blockMode g k) I θ
  unfold oddPsiModel at h'
  exact h'

/-! ### The fields of a block and the target of the kernel -/

/-- **The field of the entry `k` of the block `g`**, for table fields `T`: the column
`T_k + Q ψ̄_k` for `k < 25`, with the smooth function `oddPsiFun k` of the retained odd
eigenfunction, and the field `Q ψ̄_m` of the mode field `m = blockMode g k` for the entries from
`25` on. -/
def blockField (T : Fin 25 → ℝ^3 → ℝ^3) (g k : ℕ) (y : ℝ^3) : ℝ^3 :=
  (if h : k < 25 then T ⟨k, h⟩ y else 0) + Q y (oddPsiFun (blockMode g k) y)

/-- The field of a column `k < 25` is `T_k + Q ψ̄_k`. -/
theorem blockField_of_lt (T : Fin 25 → ℝ^3 → ℝ^3) (g : ℕ) {k : ℕ} (hk : k < 25) (y : ℝ^3) :
    blockField T g k y = T ⟨k, hk⟩ y + Q y (oddPsiFun ⟨k, hk⟩ y) := by
  unfold blockField
  rw [dite_eq_left hk, blockMode_of_lt g hk]

/-- The field of the entry `25 + t` of the block `g` is `Q ψ̄_{5 g + t}`. -/
theorem blockField_add (T : Fin 25 → ℝ^3 → ℝ^3) {g t : ℕ} (h : 5 * g + t < 25) (y : ℝ^3) :
    blockField T g (25 + t) y = Q y (oddPsiFun ⟨5 * g + t, h⟩ y) := by
  unfold blockField
  rw [dite_eq_right (show ¬25 + t < 25 by omega), zero_add, blockMode_add h]

/-- **The exact table of an entry against the table part of its field.** Let the exact table of
every column `a` be minus `σ` times the frame components of `T a` on the meridian of the node
`r = 32 u / v`. Then at `0 < θ < π` component `i` of the exact table of the entry `k`, continued
by `0` from `25` on, is minus `σ` times component `i` of the table part of `blockField T g k`:
`T k` for a column and `0` for the entries from `25` on. -/
theorem indicator_table_eq_neg_mul_inner {u v : ℕ} {σ : ℝ} {T : Fin 25 → ℝ^3 → ℝ^3}
    {ta : ℕ → Fin 3 → ℝ → ℝ}
    (hfield : ∀ (a : Fin 25) (i : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta a i θ = -σ * ⟪frame θ 0 i, T a (point (32 * u / v) θ 0)⟫)
    (k : ℕ) (i : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    (Set.Iio 25).indicator ta k i θ = -σ * ⟪frame θ 0 i,
      (if h : k < 25 then T ⟨k, h⟩ (point (32 * u / v) θ 0) else 0)⟫ := by
  by_cases hk : k < 25
  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hk) ta, dite_eq_left hk]
    exact hfield ⟨k, hk⟩ i θ hθ
  · have hk' : k ∉ Set.Iio 25 := fun h ↦ hk (Set.mem_Iio.mp h)
    have h0 : (Set.Iio 25).indicator ta k i θ = 0 :=
      congrFun (congrFun (Set.indicator_of_notMem hk' ta) i) θ
    rw [h0, dite_eq_right hk, inner_zero_right, mul_zero]

/-! ### The pointwise error of the rows of an entry -/

/-- **The pointwise error of the rows of the entry `k` of a block**, for entry rows within `εQ`
of the scaled entries: `tableRowErr εQ oddRowError (εt k) 2 12 (τ k)` for a column `k < 25`
with a table within `εt k` of an exact table bounded by `τ k`, and the same with `0` in the
place of both for the entries from `25` on. The caps of the odd family give the constants `2`
and `12`. -/
def blockRho (εQ : ℝ) (εt τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  tableRowErr εQ oddRowError ((Set.Iio 25).indicator εt k) 2 12 ((Set.Iio 25).indicator τ k)

/-- The pointwise error of the rows of a column `k < 25`. -/
theorem blockRho_of_lt (εQ : ℝ) (εt τ : ℕ → ℝ) {k : ℕ} (hk : k < 25) :
    blockRho εQ εt τ k = tableRowErr εQ oddRowError (εt k) 2 12 (τ k) :=
  congrArg₂ (fun e t ↦ tableRowErr εQ oddRowError e 2 12 t)
    (Set.indicator_of_mem (Set.mem_Iio.mpr hk) εt) (Set.indicator_of_mem (Set.mem_Iio.mpr hk) τ)

/-- The pointwise error of the rows of an entry without a table, `k ≥ 25`. For
`εQ = qRowsError` it is `sectorQRho oddRowError 2`, the error of the Gram family of the fields
`Q ψ̄_a` of the odd sector. -/
theorem blockRho_of_le (εQ : ℝ) (εt τ : ℕ → ℝ) {k : ℕ} (hk : 25 ≤ k) :
    blockRho εQ εt τ k = tableRowErr εQ oddRowError 0 2 12 0 := by
  have hk' : k ∉ Set.Iio 25 := fun h ↦ Nat.not_lt.mpr hk (Set.mem_Iio.mp h)
  exact congrArg₂ (fun e t ↦ tableRowErr εQ oddRowError e 2 12 t)
    (Set.indicator_of_notMem hk' εt) (Set.indicator_of_notMem hk' τ)

/-- The pointwise error of the rows of an entry is nonnegative, for nonnegative errors and
bounds. -/
theorem blockRho_nonneg {εQ : ℝ} (hεQ : 0 ≤ εQ) {εt τ : ℕ → ℝ} (hε : ∀ a < 25, 0 ≤ εt a)
    (hτ : ∀ a < 25, 0 ≤ τ a) (k : ℕ) : 0 ≤ blockRho εQ εt τ k := by
  have h2 := oddRowError_nonneg
  have h3 := Real.sqrt_nonneg (2 * π)
  have h4 : 0 ≤ (Set.Iio 25).indicator εt k :=
    Set.indicator_nonneg (fun a ha ↦ hε a (Set.mem_Iio.mp ha)) k
  have h5 : 0 ≤ (Set.Iio 25).indicator τ k :=
    Set.indicator_nonneg (fun a ha ↦ hτ a (Set.mem_Iio.mp ha)) k
  unfold blockRho tableRowErr
  positivity

/-! ### The node -/

/-- **The kernel of a block of residual columns at a node, by Cauchy-Schwarz.** Let
`r = 32 u / v` with `0 < u ≤ v`, let `s` be a scale and `g < 5` a block. Let the entry rows
`scaledEntryRows s u v` be inputs of the node kernel with coefficients `Qc` that are exactly
symmetric or antisymmetric and whose angular sums are within `εQ` of twice `σ` times the entries
of the November `Q` on `[0, π]`. For every column `a < 25` let the rows of its stored table be
the packed rows of a table `tc a` on the window `399`, whose field is within `εt a` of a
continuous exact table `ta a` bounded by `τ a`, and let `ta a` be minus `σ` times the frame
components of a field `T a` on the meridian of the node. If the flag of
`blockOut u v s tabs g` is `1`, then for two entries `a ≤ b < 30` the value `K_ab` of the pair
is within `RE + √6 (ρ_b √(K_aa + RE) + ρ_a √(K_bb + RE)) + 6 ρ_a ρ_b` of
`σ² 2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ`, and `K_aa + RE`, `K_bb + RE` are nonnegative.
Here `X_k = blockField T g k` is the column `T_k + Q ψ̄_k` or the field `Q ψ̄_{5 g + k - 25}`,
`ρ_k = blockRho εQ εt τ k` the pointwise error of the rows of the entry and `RE = sectorQRE 4`
the rounding of the pairings. With `σ = 2^(-s)` the kernel pairs the fields divided by `2^s`.
It is `wideNodeOut_fields_cs` for the list of the block. -/
theorem blockOut_cs {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {s : ℕ} {Qc : Fin 6 → ℕ → ℤ}
    (hin : NodeInputs oddPsiData 1260 (scaledEntryRows s u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      (oddRows.cwOf oddPsiNum 25 25) angA0Of angA1Of Qc momentFixed48)
    (hQ : ∀ e, IsTwoSided 300 (entryKind e) fun x ↦ (Qc e x : ℝ)) {σ εQ : ℝ}
    (hE : ∀ e, ∀ θ ∈ Set.Icc 0 π, |entrySum entryKind Qc e θ -
      2 * (σ * compensation.normalizedEntry e (u * π / (2 * v)) θ)| ≤ εQ)
    {tabs : ℕ → ℕ} {g : ℕ} (hg : g < 5) {T : Fin 25 → ℝ^3 → ℝ^3}
    {tc : ℕ → Fin 3 → Bool → ℕ → ℤ} {ta : ℕ → Fin 3 → ℝ → ℝ} {εt τ : ℕ → ℝ}
    (hget : ∀ a < 25, ∀ i τ',
      (storedTable (tabs (a / 5)) (a % 5)).get i τ' = zPack 128 799 (tc a i τ'))
    (hwide : ∀ a < 25, IsWideTable (tc a))
    (hnear : ∀ a < 25, WideTableNear (tc a) (ta a) (εt a) (τ a))
    (hfield : ∀ (a : Fin 25) (i : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta a i θ = -σ * ⟪frame θ 0 i, T a (point (32 * u / v) θ 0)⟫)
    (hflag : slot 128 930 (blockOut u v s tabs g) = 1) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |tabPairValue 30 (blockOut u v s tabs g) a b -
        σ ^ 2 * (2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField T g a (point (32 * u / v) θ 0),
            blockField T g b (point (32 * u / v) θ 0)⟫ * sin θ)| ≤
      sectorQRE 4 + √6 * (blockRho εQ εt τ b *
          √(tabPairValue 30 (blockOut u v s tabs g) a a + sectorQRE 4) +
        blockRho εQ εt τ a * √(tabPairValue 30 (blockOut u v s tabs g) b b + sectorQRE 4)) +
        6 * blockRho εQ εt τ a * blockRho εQ εt τ b ∧
    0 ≤ tabPairValue 30 (blockOut u v s tabs g) a a + sectorQRE 4 ∧
    0 ≤ tabPairValue 30 (blockOut u v s tabs g) b b + sectorQRE 4 := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hlen := length_nodeFields tabs g
  have hbl : b < (nodeFields tabs g).length := lt_of_lt_of_eq hb hlen.symm
  have h37 : (1 + 3 * 12 : ℝ) = 37 := by norm_num
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hr0 : (32 : ℝ) * u / v ≠ 0 := by positivity
  obtain ⟨h1, h2, h3⟩ := wideNodeOut_fields_cs (fs := nodeFields tabs g)
    (tcOf := (Set.Iio 25).indicator tc) hin hQ hu huv hE (nodeFields_fst_lt tabs hg)
    (fun k hk ↦ nodeFields_get_eq hget g hk) (isWideTable_indicator hwide)
    (flag_nodeFields hflag) (α := 2) (γ := 12) (ω := 4) (by norm_num) (by norm_num)
    (by norm_num) hab hbl (ψa := oddPsiFun (blockMode g a)) (ψb := oddPsiFun (blockMode g b))
    (Ta := fun y ↦ if h : a < 25 then T ⟨a, h⟩ y else 0)
    (Tb := fun y ↦ if h : b < 25 then T ⟨b, h⟩ y else 0)
    (fa := fun θ I ↦ oddRows.frame oddCoeff (blockMode g a) (32 * u / v) θ I)
    (fb := fun θ I ↦ oddRows.frame oddCoeff (blockMode g b) (32 * u / v) θ I)
    (εψ := oddRowError)
    (fun I ↦ oddRows.continuous_frame oddCoeff (blockMode g a) _ I)
    (fun I ↦ oddRows.continuous_frame oddCoeff (blockMode g b) _ I)
    (fun I θ _ ↦ abs_fieldTrig_nodeFields_sub_le hv huv tabs hg _ I θ)
    (fun I θ _ ↦ abs_fieldTrig_nodeFields_sub_le hv huv tabs hg _ I θ)
    (fun θ _ ↦ oddPsiFun_point (blockMode g a) hr0 θ)
    (fun θ _ ↦ oddPsiFun_point (blockMode g b) hr0 θ)
    (wideTableNear_indicator hnear a) (wideTableNear_indicator hnear b)
    (fun i _ hθ ↦ indicator_table_eq_neg_mul_inner hfield a i hθ)
    (fun i _ hθ ↦ indicator_table_eq_neg_mul_inner hfield b i hθ)
  rw [hlen, h37, ← blockOut_eq u v s tabs g] at h1 h2 h3
  unfold blockRho sectorQRE
  exact ⟨h1, h2, h3⟩

/-- **The value of a pair of a block from the cap of the rows.** Let the entry rows
`scaledEntryRows s u v` be inputs of the node kernel with exactly symmetric or antisymmetric
coefficients, and for every column `a < 25` let the rows of its stored table be the packed rows
of a table on the window `399`. If the flag of `blockOut u v s tabs g`, `g < 5`, is `1`, then
for two entries `a ≤ b < 30` the value of the pair is at most `6 · 4² + sectorQRE 4` in
absolute value: the rows of every entry have fields of at most `4`. It is
`abs_widePairValue_le_of_flag`; no field and no exact table enters. -/
theorem abs_blockPairValue_le {u v s : ℕ} {Qc : Fin 6 → ℕ → ℤ}
    (hin : NodeInputs oddPsiData 1260 (scaledEntryRows s u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      (oddRows.cwOf oddPsiNum 25 25) angA0Of angA1Of Qc momentFixed48)
    (hQ : ∀ e, IsTwoSided 300 (entryKind e) fun x ↦ (Qc e x : ℝ))
    {tabs : ℕ → ℕ} {g : ℕ} (hg : g < 5) {tc : ℕ → Fin 3 → Bool → ℕ → ℤ}
    (hget : ∀ a < 25, ∀ i τ',
      (storedTable (tabs (a / 5)) (a % 5)).get i τ' = zPack 128 799 (tc a i τ'))
    (hwide : ∀ a < 25, IsWideTable (tc a))
    (hflag : slot 128 930 (blockOut u v s tabs g) = 1) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |tabPairValue 30 (blockOut u v s tabs g) a b| ≤ 6 * 4 ^ 2 + sectorQRE 4 := by
  have hlen := length_nodeFields tabs g
  have h37 : (1 + 3 * 1 * 12 + 642 * 0 : ℝ) = 37 := by norm_num
  have h := abs_widePairValue_le_of_flag (isSin := entryKind) (fs := nodeFields tabs g)
    (tcOf := (Set.Iio 25).indicator tc) (γ := 12) (ω := 4) (Dp := 1) (Dt := 0) hin
    (fun k _ ↦ abs_momentFixed48_sub_le k) hQ (nodeFields_fst_lt tabs hg)
    (fun k hk ↦ nodeFields_get_eq hget g hk) (fun k ↦ (isWideTable_indicator hwide k).fits)
    (fun k ↦ (isWideTable_indicator hwide k).supp) (flag_nodeFields hflag) (by norm_num)
    (by norm_num) hab (lt_of_lt_of_eq hb hlen.symm)
    (fun I x hx ↦ psiModel_reflect_le oddPsiData _ _ _ _ I hx)
    (fun i τ' x hx ↦ (isWideTable_indicator hwide b).abs_sub_reflect_le i τ' hx)
  rw [hlen, h37, ← blockOut_eq u v s tabs g] at h
  unfold sectorQRE
  exact h

/-! ### The scale `0` -/

/-- At the scale `0` the entry rows of a block are the entry rows of the November `Q`. -/
theorem scaledEntryRows_zero (u v : ℕ) : scaledEntryRows 0 u v = nodeEntryRows u v := by
  unfold scaledEntryRows
  rw [Nat.beq_refl, Bool.cond_true]

/-- **The inputs of the kernel of a block at the scale `0`**, at a node `u / v` with `v > 0`:
the entry rows of the November `Q` with their coefficients `entryRowCoeff u v`, the odd sector
data, level 8's moment row and the reduced node rows of the odd modes. -/
theorem nodeInputs_scaledEntryRows_zero {u v : ℕ} (hv : 0 < v) :
    NodeInputs oddPsiData 1260 (scaledEntryRows 0 u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      (oddRows.cwOf oddPsiNum 25 25) angA0Of angA1Of (entryRowCoeff u v) momentFixed48 := by
  have hER := entryRowsAt_compensation (u := u) (v := v) hv
  rw [scaledEntryRows_zero]
  exact oddPsiNodeInputs (row0 := oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
    (row1 := oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)) hER.q_eq hER.q_fits hER.q_supp gramMomentZ_eq
    abs_momentFixed48_le

/-- The coefficients of the entry rows of the November `Q` at a node `u / v`, `v > 0`, are
symmetric for the cosine entries and antisymmetric for the sine entries, with the kinds
`entryKind` that the node program reads. -/
theorem isTwoSided_entryRowCoeff {u v : ℕ} (hv : 0 < v) (e : Fin 6) :
    IsTwoSided 300 (entryKind e) fun x ↦ (entryRowCoeff u v e x : ℝ) := by
  have h := (entryRowsAt_compensation (u := u) (v := v) hv).twoSided e
  rw [compensation_isSin] at h
  exact h

/-- The angular sums of the entry rows of the November `Q` at a node `u / v`, `v > 0`, are
within `qRowsError` of twice the entries of `compensation`, at every angle. -/
theorem abs_entrySum_entryRowCoeff_sub_le {u v : ℕ} (hv : 0 < v) (e : Fin 6) (θ : ℝ) :
    |entrySum entryKind (entryRowCoeff u v) e θ -
      2 * compensation.normalizedEntry e (u * π / (2 * v)) θ| ≤ qRowsError := by
  have h := (entryRowsAt_compensation (u := u) (v := v) hv).abs_sub_le e θ
  rw [compensation_isSin] at h
  exact h

/-- **The kernel of a block of residual columns at a node, at the scale `0`.** Let
`r = 32 u / v` with `0 < u ≤ v` and let `g < 5` be a block. For every column `a < 25` let the
rows of its stored table be the packed rows of a table `tc a` on the window `399`, whose field
is within `εt a` of a continuous exact table `ta a` bounded by `τ a`, and let `ta a` be minus
the frame components of a field `T a` on the meridian of the node. If the flag of
`blockOut u v 0 tabs g` is `1`, then for two entries `a ≤ b < 30` the value `K_ab` of the pair
is within `RE + √6 (ρ_b √(K_aa + RE) + ρ_a √(K_bb + RE)) + 6 ρ_a ρ_b` of
`2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ`, and `K_aa + RE`, `K_bb + RE` are nonnegative, with
`X_k = blockField T g k`, `ρ_k = blockRho qRowsError εt τ k` and `RE = sectorQRE 4`. It is
`blockOut_cs` at `σ = 1` with the certified entry rows of the November `Q`. -/
theorem blockOut_zero_cs {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {tabs : ℕ → ℕ} {g : ℕ}
    (hg : g < 5) {T : Fin 25 → ℝ^3 → ℝ^3} {tc : ℕ → Fin 3 → Bool → ℕ → ℤ}
    {ta : ℕ → Fin 3 → ℝ → ℝ} {εt τ : ℕ → ℝ}
    (hget : ∀ a < 25, ∀ i τ',
      (storedTable (tabs (a / 5)) (a % 5)).get i τ' = zPack 128 799 (tc a i τ'))
    (hwide : ∀ a < 25, IsWideTable (tc a))
    (hnear : ∀ a < 25, WideTableNear (tc a) (ta a) (εt a) (τ a))
    (hfield : ∀ (a : Fin 25) (i : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta a i θ = -⟪frame θ 0 i, T a (point (32 * u / v) θ 0)⟫)
    (hflag : slot 128 930 (blockOut u v 0 tabs g) = 1) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |tabPairValue 30 (blockOut u v 0 tabs g) a b -
        2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField T g a (point (32 * u / v) θ 0),
            blockField T g b (point (32 * u / v) θ 0)⟫ * sin θ| ≤
      sectorQRE 4 + √6 * (blockRho qRowsError εt τ b *
          √(tabPairValue 30 (blockOut u v 0 tabs g) a a + sectorQRE 4) +
        blockRho qRowsError εt τ a *
          √(tabPairValue 30 (blockOut u v 0 tabs g) b b + sectorQRE 4)) +
        6 * blockRho qRowsError εt τ a * blockRho qRowsError εt τ b ∧
    0 ≤ tabPairValue 30 (blockOut u v 0 tabs g) a a + sectorQRE 4 ∧
    0 ≤ tabPairValue 30 (blockOut u v 0 tabs g) b b + sectorQRE 4 := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have h := blockOut_cs hu huv (nodeInputs_scaledEntryRows_zero hv)
    (isTwoSided_entryRowCoeff hv) (σ := 1) (εQ := qRowsError) (T := T)
    (fun e θ _ ↦ by
      rw [one_mul]
      exact abs_entrySum_entryRowCoeff_sub_le hv e θ)
    hg hget hwide hnear
    (fun c i θ hθ ↦ by
      rw [neg_one_mul]
      exact hfield c i θ hθ)
    hflag hab hb
  rw [one_pow, one_mul] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.OddBall
