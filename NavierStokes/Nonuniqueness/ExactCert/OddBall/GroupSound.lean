/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeCommand
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.InverseRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenVelocityRows
public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeModes
import Upstream.SymLean.Numerics.BiasedRowsConcat
import Mathlib.Tactic.NormNum

/-!
# What a passed check of a group of columns gives at a node of the ball rule

## Motivation

For the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) a node module of the ball
family proves, for each group of five raw residual columns, one Boolean equation
`ballGroupCheck p i g tab = true` about a stored number `tab`. What does this equation say
about the rows that the row programs form at the node, and may the node kernel, which reads
`tab`, be taken to work on the tables of the columns?

## The idea

The check `groupCheck` is a conjunction of four tests, and each part has its own use.

* The check of the row program of the five fields. The words of the node are those of the
  literal `ballWords u v`, which are sound at `β = arctan (16 u / (11 v))`, and the four mode
  families of the profile are near their words there. So the statement for the rows of the
  residual of an odd inverse field at any angle with sound words applies: the three rows of the
  field `5 g + t` are within `14 / 10^13` of the Laurent rows of its residual tables at `β`.
* The check of the weighted velocity of the eigenfunction. In the same way its three rows are
  within `2^-51` of the Laurent rows of the weighted velocity tables at `β`.
* The test of the sums of the fifteen table rows. It is kept as it is: the meaning of the
  table rows needs it.
* The fifteen table rows side by side are the number `tab`. A table row is a packed row of
  `799` slots of width `128`. If its entries fit their slots, the row plus the bias is a
  natural number below `2^(128 · 799)`, so it fills one slot of that width of `tab`, and the
  slot less the bias is the row again. So the table that the node kernel reads from `tab` is
  the table of the column: three rows, and three rows that are zero in both.

The programs have a scale `s`, by which the weight of the node is shifted. The first two parts
do not depend on it.

## Main results

* `groupKernel_eq`, `velocityKernel_eq`, `groupTable_eq`, `groupTables_eq_packSlots`,
  `groupRow_zero`, `groupRow_one`, `groupRow_two` (scope: all words, nodes, scales, groups
  and columns): the programs of a group in the notation of the statements. The records are
  `inverseRowKernel` with the block `5 * g`, `5` and `eigenRowKernel`, the table of a column
  is `columnTable` with the multiplier `multiplierNumerator (5 * g + t)`, the rows side by
  side are a packing, and the three rows of a column are the rows `r0c`, `r1s`, `r2s` of its
  table.
* `groupCheck_spec` (scope: all words, nodes, scales, groups and numbers `tab`): the four
  parts of a passed check.
* `residualRowsNear_of_rowCheck` (scope: the November data; all nodes `r = 32 u / v` with
  `v > 0`, every group `g < 5` and column `t < 5`; conditional on the check of the row
  program at the node): `ResidualRowsNear` for the rows of the field `5 g + t`, with the
  distance `14 / 10^13`.
* `weightedVelocityRowsNear_of_weightedVelocityCheck` (scope: the November data; all nodes
  with `v > 0`; conditional on the check of the weighted velocity at the node):
  `VelocityRowsNear` for the rows of the eigenfunction, with the distance `1 / 2^51`.
* `storedTable_eq_groupTable` (scope: all words, nodes, scales and groups whose fifteen table
  rows are packed rows that fit): if the rows side by side are `tab`, then
  `storedTable tab t = groupTable lit u v s g t` for `t < 5`.
* `sub_zBias_slot_groupTables` (same scope): the slot `3 t + k` of the rows side by side,
  less the bias, is the row `k` of the column `t`.
* `tableRows_eq_mk_of_eq_zero`, `tableRows_get_zero_false`, `tableRows_get_one_true`,
  `tableRows_get_two_true` (scope: all tables): a table with three zero rows is the table of
  its three other rows, and these are three entries of `TableRows.get`.
* `exists_groupRow_eq_zPack` (scope: all words, nodes, scales, groups and columns): the rows
  of a column are packed rows that fit if the six rows `TableRows.get` of its table are.
* `gramNodeV_pos` (scope: every number `P > 0` of panels, every node `i < 32`): the
  denominator of a node is positive.
* `residualRowsNear_of_ballGroupCheck`, `weightedVelocityRowsNear_of_ballGroupCheck`,
  `storedTable_eq_groupTable_of_ballGroupCheck` (scope: every panel `p`, every node `i < 32`
  and every group of the rule with `64` panels; conditional on the check of the node): the
  three statements for the node of the family.

## Relations

`groupCheck`, `groupTables`, `groupRow`, `groupTable`, `storedTable` (`Programs.lean`);
`ballGroupCheck`, `nodeShift` (`NodeCommand.lean`); `columnTable`, `columnSumsOk`,
`tableWeight` (`Exact/OddBall/TableRowPrograms.lean`); `wordsSoundAt_ballWords`
(`Exact/OddBall/NodeWords.lean`), `profileModesAt_ballWords` (`Exact/OddBall/NodeModes.lean`);
`OddPrograms.inverseRowKernel_residualRowsNear_of_wordsSoundAt`
(`ExactCert/OddPrograms/InverseRows.lean`),
`OddPrograms.eigenRowKernel_weightedVelocityRowsNear_of_wordsSoundAt`
(`ExactCert/OddPrograms/EigenVelocityRows.lean`); `natAll_spec`
(`CAS/Numerics/MatrixPositivity.lean`); the staged
`CAS.Numerics.slot_packSlots_toNat_add_zBias_sub_zBias`
(`Upstream/SymLean/Numerics/BiasedRowsConcat.lean`); `Ball.gramNode_spec`
(`Ball/QGram/RadialNodes.lean`); `Ball.TableRows.get` (`Ball/QGram/TableKernel.lean`).

## What stays open

Every statement is conditional on a check: no node is checked in this module, and (4.78) is
not proved here. That the fifteen table rows are packed rows that fit is a hypothesis of
`storedTable_eq_groupTable`; it is part of the meaning of the rows of `columnTable`, which
this module does not import. The third part of the check is not used here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (TableRows gramNodeU gramNodeV gramNode_spec)
open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.OddPrograms (ResidualRowsNear VelocityRowsNear
  velocitySlotParity inverseRowKernel eigenRowKernel
  inverseRowKernel_residualRowsNear_of_wordsSoundAt
  eigenRowKernel_weightedVelocityRowsNear_of_wordsSoundAt)

/-! ### The programs in the notation of the statements -/

/-- The record of the columns `5 g, …, 5 g + 4` at a node with the words `lit` is the record
`inverseRowKernel` of the odd inverse fields `5 g, …, 5 g + 4` with the mesh parameter `351`
and the stored eigenvalue, the start of the block written `5 * g`. By definition. -/
theorem groupKernel_eq (lit g : ℕ) :
    groupKernel lit g = inverseRowKernel 351 lit (-4077108353970909) 55 (5 * g) 5 :=
  rfl

/-- The record of the eigenfunction at a node with the words `lit` is the record
`eigenRowKernel` with the mesh parameter `351` and the stored eigenvalue. By definition. -/
theorem velocityKernel_eq (lit : ℕ) :
    velocityKernel lit = eigenRowKernel 351 lit (-4077108353970909) 55 :=
  rfl

/-- The table of the column `5 g + t` of a group is the table `columnTable` of the field `t` of
the record of the group and of the record of the eigenfunction at the node index `1`, with
the multiplier `multiplierNumerator (5 * g + t)` and the weight of the node shifted by `s`
bits. By definition. -/
theorem groupTable_eq (lit u v s g t : ℕ) :
    groupTable lit u v s g t = columnTable (groupKernel lit g) (velocityKernel lit)
      (multiplierNumerator (5 * g + t)) (Nat.shiftRight (tableWeight u v) s) 1 t :=
  rfl

/-- **The fifteen table rows side by side are a packing.** For all words, nodes, scales and
groups: `groupTables lit u v s g` is the packing, in `15` slots of width `128 · 799`, of the
natural numbers `groupRow lit u v s g (m / 3) (m % 3)` plus the bias of `799` slots of width
`128`. By definition. -/
theorem groupTables_eq_packSlots (lit u v s g : ℕ) :
    groupTables lit u v s g = packSlots (128 * 799) 15 fun m ↦
      Int.toNat (Int.add (groupRow lit u v s g (m / 3) (m % 3)) (zBias 128 799)) :=
  rfl

/-- The row `0` of a column of a group is the cosine row of the radial component of its
table. -/
theorem groupRow_zero (lit u v s g t : ℕ) :
    groupRow lit u v s g t 0 = (groupTable lit u v s g t).r0c := by
  unfold groupRow
  rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]

/-- The row `1` of a column of a group is the sine row of the polar component of its table. -/
theorem groupRow_one (lit u v s g t : ℕ) :
    groupRow lit u v s g t 1 = (groupTable lit u v s g t).r1s := by
  unfold groupRow
  rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false, show Nat.beq 1 1 = true from rfl,
    Bool.cond_true]

/-- The row `2` of a column of a group is the sine row of the azimuthal component of its
table. -/
theorem groupRow_two (lit u v s g t : ℕ) :
    groupRow lit u v s g t 2 = (groupTable lit u v s g t).r2s := by
  unfold groupRow
  rw [show Nat.beq 2 0 = false from rfl, Bool.cond_false, show Nat.beq 2 1 = false from rfl,
    Bool.cond_false]

/-! ### The four parts of the check -/

/-- **The four parts of a passed check of a group.** For all words `lit`, nodes `u / v`,
scales `s`, groups `g` and numbers `tab` with `groupCheck lit u v s g tab = true`: the check
`rowCheck 1` of the row program of the five fields passes; the check
`weightedVelocityCheck 1 0` of the eigenfunction passes; for every column `t < 5` the test
`columnSumsOk` of the sums of its three table rows passes, with the multiplier
`multiplierNumerator (5 * g + t)`, the weight of the node shifted by `s` bits and the caps
`2^60` and `2^10`; and the fifteen table rows side by side are `tab`. -/
theorem groupCheck_spec {lit u v s g tab : ℕ} (h : groupCheck lit u v s g tab = true) :
    (groupKernel lit g).rowCheck 1 = true ∧
      (velocityKernel lit).weightedVelocityCheck 1 0 = true ∧
      (∀ t < 5, columnSumsOk (groupKernel lit g) (velocityKernel lit)
        (multiplierNumerator (5 * g + t)) (Nat.shiftRight (tableWeight u v) s) 1 t (2 ^ 60)
        (2 ^ 10) = true) ∧
      groupTables lit u v s g = tab := by
  unfold groupCheck at h
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  exact ⟨h1, h2, fun t ht ↦ natAll_spec h3 ht, Nat.eq_of_beq_eq_true h4⟩

/-! ### The rows of the row programs at a node -/

/-- The mode records of the profile of the November record read the words of the frequencies
up to `1401`: `2 N₁ + 1 ≤ 1403` for its number `N₁ = 700` of rows. -/
theorem two_mul_opKernel_N₁_add_one_le : 2 * November.opKernel.N₁ + 1 ≤ 1403 := by
  norm_num [show November.opKernel.N₁ = 700 from rfl]

/-- **The rows of the residual of the five fields of a group at a node of the ball rule.** For
all nodes `r = 32 u / v` with `v > 0`, every group `g < 5` and column `t < 5`, if the check
`rowCheck 1` of the record `groupKernel (ballWords u v) g` passes: the three integers
`residualRow 1 t k` of the record, over the scale `22² · 2^222`, are within `14 / 10^13` of
the Laurent rows on the window `1001` of the tables
`(rawInverseOdd ⟨5 g + t, _⟩).rawResidualTrig profile rawEigenvalue k` at
`β = ballBeta u v = arctan (16 u / (11 v))`, in slots of `640` bits and with sums of absolute
values at most `2^245`: the proposition `ResidualRowsNear`, for all degrees `Nβ ≥ 2007`,
`Nθ ≥ 1001` of the table. The check is the only hypothesis about the node: the words of
`ballWords u v` are sound at `β`, and the mode records of the profile hold there. -/
theorem residualRowsNear_of_rowCheck {u v g : ℕ} (hv : 0 < v) (hg : g < 5)
    (h : (groupKernel (ballWords u v) g).rowCheck 1 = true) {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ)
    (h₂ : 1001 ≤ Nθ) {t : ℕ} (ht : t < 5) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245)
      (fun k ↦ (groupKernel (ballWords u v) g).residualRow 1 t k)
      (November.rawInverseOdd ⟨5 * g + t, by omega⟩) November.profile November.rawEigenvalue
      (ballBeta u v) (14 / 10 ^ 13) := by
  rw [groupKernel_eq] at h ⊢
  exact inverseRowKernel_residualRowsNear_of_wordsSoundAt
    (wordsSoundAt_ballWords hv (by norm_num) (by norm_num))
    (profileModesAt_ballWords hv two_mul_opKernel_N₁_add_one_le) h₁ h₂ (by omega) ht h

/-- **The rows of the weighted velocity of the eigenfunction at a node of the ball rule.** For
all nodes `r = 32 u / v` with `v > 0`, if the check `weightedVelocityCheck 1 0` of the record
`velocityKernel (ballWords u v)` passes: the three integers `weightedVelocityRow 1 0 k` of the
record, over `2^80`, are within `1 / 2^51` of the Laurent rows on the window `2 L` of the
weighted velocity tables `rawEigenfunction.weightedVelocityTrig k` at `β = ballBeta u v`, in
slots of the width `W` and with sums of absolute values at most the cap `capY` of the record,
with nonzero entries on the slots of the parities `velocitySlotParity`: the proposition
`VelocityRowsNear`. The record has `W = 640`, `L = 150` and `capY = 2^92`. -/
theorem weightedVelocityRowsNear_of_weightedVelocityCheck {u v : ℕ} (hv : 0 < v)
    (h : (velocityKernel (ballWords u v)).weightedVelocityCheck 1 0 = true) :
    VelocityRowsNear (velocityKernel (ballWords u v)).base.W
      (2 * (velocityKernel (ballWords u v)).base.L) (2 ^ 80) velocitySlotParity
      (velocityKernel (ballWords u v)).base.capY
      (fun k ↦ (velocityKernel (ballWords u v)).weightedVelocityRow 1 0 k)
      (fun k ↦ November.rawEigenfunction.weightedVelocityTrig k) (ballBeta u v)
      (1 / 2 ^ 51) := by
  rw [velocityKernel_eq] at h ⊢
  exact eigenRowKernel_weightedVelocityRowsNear_of_wordsSoundAt
    (wordsSoundAt_ballWords hv (by norm_num) (by norm_num)) h

/-! ### The stored rows are the computed rows -/

/-- **A slot of the fifteen table rows side by side.** For all words, nodes, scales and groups
such that every row `groupRow lit u v s g t k`, `t < 5`, `k < 3`, is a packed row of `799`
slots of width `128` whose entries fit: the slot `3 t + k` of width `128 · 799` of
`groupTables lit u v s g`, as an integer, less the bias of `799` slots is the row `k` of the
column `t`. -/
theorem sub_zBias_slot_groupTables {lit u v s g : ℕ}
    (hrows : ∀ t < 5, ∀ k < 3,
      ∃ c, groupRow lit u v s g t k = zPack 128 799 c ∧ ZFits 128 799 c)
    {t k : ℕ} (ht : t < 5) (hk : k < 3) :
    Int.sub (Int.ofNat (slot (128 * 799) (3 * t + k) (groupTables lit u v s g)))
        (zBias 128 799) =
      groupRow lit u v s g t k := by
  have hm : 3 * t + k < 15 := by omega
  have hdiv : (3 * t + k) / 3 = t := by omega
  have hmod : (3 * t + k) % 3 = k := by omega
  have h : Int.sub (Int.ofNat (slot (128 * 799) (3 * t + k)
      (packSlots (128 * 799) 15 fun m ↦
        Int.toNat (Int.add (groupRow lit u v s g (m / 3) (m % 3)) (zBias 128 799)))))
      (zBias 128 799) = groupRow lit u v s g ((3 * t + k) / 3) ((3 * t + k) % 3) :=
    slot_packSlots_toNat_add_zBias_sub_zBias (W := 128) (n := 799) (F := 15) (by norm_num)
      (fun j hj ↦ hrows (j / 3) (by omega) (j % 3) (by omega)) hm
  rw [hdiv, hmod] at h
  rw [groupTables_eq_packSlots]
  exact h

/-- A table whose rows `r0s`, `r1c` and `r2c` are zero is the table of its rows `r0c`, `r1s`
and `r2s` with three zero rows. -/
theorem tableRows_eq_mk_of_eq_zero (T : TableRows) (h0 : T.r0s = 0) (h1 : T.r1c = 0)
    (h2 : T.r2c = 0) : T = ⟨T.r0c, 0, 0, T.r1s, 0, T.r2s⟩ := by
  have e : T = ⟨T.r0c, T.r0s, T.r1c, T.r1s, T.r2c, T.r2s⟩ := rfl
  rw [h0, h1, h2] at e
  exact e

/-- **The stored rows of a group are the table rows of its columns.** For all words, nodes,
scales and groups: if the fifteen table rows side by side are the number `tab` (the fourth
part of `groupCheck`) and every row `groupRow lit u v s g t k`, `t < 5`, `k < 3`, is a packed
row of `799` slots of width `128` whose entries fit, then for every column `t < 5` the table
`storedTable tab t` that the node kernel reads from `tab` is `groupTable lit u v s g t`: the
three rows of the column, and three rows that are zero in both tables. -/
theorem storedTable_eq_groupTable {lit u v s g tab : ℕ} (htab : groupTables lit u v s g = tab)
    (hrows : ∀ t < 5, ∀ k < 3,
      ∃ c, groupRow lit u v s g t k = zPack 128 799 c ∧ ZFits 128 799 c)
    {t : ℕ} (ht : t < 5) : storedTable tab t = groupTable lit u v s g t := by
  subst htab
  have h0 := sub_zBias_slot_groupTables hrows ht (k := 0) (by norm_num)
  have h1 := sub_zBias_slot_groupTables hrows ht (k := 1) (by norm_num)
  have h2 := sub_zBias_slot_groupTables hrows ht (k := 2) (by norm_num)
  rw [Nat.add_zero, groupRow_zero] at h0
  rw [groupRow_one] at h1
  rw [groupRow_two] at h2
  refine Eq.trans ?_
    (tableRows_eq_mk_of_eq_zero (groupTable lit u v s g t) rfl rfl rfl).symm
  simp only [storedTable, Nat.mul_eq, Nat.add_eq]
  rw [h0, h1, h2]

/-! ### The rows of a column as rows of its table -/

/-- The cosine row of the component `0` of a table is its row `r0c`. -/
theorem tableRows_get_zero_false (T : TableRows) : T.get 0 false = T.r0c :=
  rfl

/-- The sine row of the component `1` of a table is its row `r1s`. -/
theorem tableRows_get_one_true (T : TableRows) : T.get 1 true = T.r1s :=
  rfl

/-- The sine row of the component `2` of a table is its row `r2s`. -/
theorem tableRows_get_two_true (T : TableRows) : T.get 2 true = T.r2s :=
  rfl

/-- **The rows of a column of a group are packed rows that fit if the rows of its table
are.** For all words, nodes, scales, groups `g` and columns `t`: if each of the six rows
`(groupTable lit u v s g t).get i τ` of the table of the column is a packed row of `799` slots
of width `128` whose entries fit, then so is `groupRow lit u v s g t k` for `k < 3`. The row
`0` is the cosine row of the component `0`, and the rows `1`, `2` are the sine rows of the
components `1`, `2`. This is the hypothesis of `storedTable_eq_groupTable` for one column. -/
theorem exists_groupRow_eq_zPack {lit u v s g t : ℕ}
    (hget : ∀ (i : Fin 3) (τ : Bool),
      ∃ c, (groupTable lit u v s g t).get i τ = zPack 128 799 c ∧ ZFits 128 799 c)
    {k : ℕ} (hk : k < 3) :
    ∃ c, groupRow lit u v s g t k = zPack 128 799 c ∧ ZFits 128 799 c := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · obtain ⟨c, hc, hfit⟩ := hget 0 false
    exact ⟨c, ((groupRow_zero lit u v s g t).trans
      (tableRows_get_zero_false (groupTable lit u v s g t)).symm).trans hc, hfit⟩
  · obtain ⟨c, hc, hfit⟩ := hget 1 true
    exact ⟨c, ((groupRow_one lit u v s g t).trans
      (tableRows_get_one_true (groupTable lit u v s g t)).symm).trans hc, hfit⟩
  · obtain ⟨c, hc, hfit⟩ := hget 2 true
    exact ⟨c, ((groupRow_two lit u v s g t).trans
      (tableRows_get_two_true (groupTable lit u v s g t)).symm).trans hc, hfit⟩

/-! ### The node of the family -/

/-- The denominator `gramNodeV P i` of the node `i < 32` of a panel of the rule with `P > 0`
panels is positive. The second part of `Ball.gramNode_spec`, for a node index that is a
natural number. -/
theorem gramNodeV_pos {P : ℕ} (hP : 0 < P) {i : ℕ} (hi : i < 32) : 0 < gramNodeV P i :=
  (gramNode_spec (p := 0) hP ⟨i, hi⟩).2.1

/-- **The rows of the residual of the five fields of a group at a node of the family.** For
every panel `p`, every node `i < 32`, every group `g < 5` and column `t < 5` of the rule with
`64` panels, if the check `ballGroupCheck p i g tab` passes for some number `tab`: the three
rows `residualRow 1 t k` of the record of the group at the words of the node have
`ResidualRowsNear` with the slot width `640`, the scale `22² · 2^222`, the cap `2^245` and the
distance `14 / 10^13` from the Laurent rows of the residual tables of the odd inverse field
`5 g + t` at `β = ballBeta u v`, `u = gramNodeU p i`, `v = gramNodeV 64 i`. This is
`residualRowsNear_of_rowCheck` at the node, with the first part of the check. -/
theorem residualRowsNear_of_ballGroupCheck {p i g tab : ℕ} (hi : i < 32) (hg : g < 5)
    (h : ballGroupCheck p i g tab = true) {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ) (h₂ : 1001 ≤ Nθ)
    {t : ℕ} (ht : t < 5) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245)
      (fun k ↦ (groupKernel (ballWords (gramNodeU p i) (gramNodeV 64 i)) g).residualRow 1 t k)
      (November.rawInverseOdd ⟨5 * g + t, by omega⟩) November.profile November.rawEigenvalue
      (ballBeta (gramNodeU p i) (gramNodeV 64 i)) (14 / 10 ^ 13) := by
  unfold ballGroupCheck at h
  exact residualRowsNear_of_rowCheck (gramNodeV_pos (P := 64) (by norm_num) hi) hg
    (groupCheck_spec h).1 h₁ h₂ ht

/-- **The rows of the weighted velocity of the eigenfunction at a node of the family.** For
every panel `p` and every node `i < 32` of the rule with `64` panels, if the check
`ballGroupCheck p i g tab` passes for some group `g` and number `tab`: the three rows
`weightedVelocityRow 1 0 k` of the record of the eigenfunction at the words of the node have
`VelocityRowsNear` with the scale `2^80`, the parities `velocitySlotParity`, the slot width,
the window and the cap of the record and the distance `1 / 2^51` from the Laurent rows of
`rawEigenfunction.weightedVelocityTrig` at `β = ballBeta u v`, `u = gramNodeU p i`,
`v = gramNodeV 64 i`. This is `weightedVelocityRowsNear_of_weightedVelocityCheck` at the node,
with the second part of the check. -/
theorem weightedVelocityRowsNear_of_ballGroupCheck {p i g tab : ℕ} (hi : i < 32)
    (h : ballGroupCheck p i g tab = true) :
    VelocityRowsNear (velocityKernel (ballWords (gramNodeU p i) (gramNodeV 64 i))).base.W
      (2 * (velocityKernel (ballWords (gramNodeU p i) (gramNodeV 64 i))).base.L) (2 ^ 80)
      velocitySlotParity
      (velocityKernel (ballWords (gramNodeU p i) (gramNodeV 64 i))).base.capY
      (fun k ↦
        (velocityKernel (ballWords (gramNodeU p i) (gramNodeV 64 i))).weightedVelocityRow 1 0 k)
      (fun k ↦ November.rawEigenfunction.weightedVelocityTrig k)
      (ballBeta (gramNodeU p i) (gramNodeV 64 i)) (1 / 2 ^ 51) := by
  unfold ballGroupCheck at h
  exact weightedVelocityRowsNear_of_weightedVelocityCheck
    (gramNodeV_pos (P := 64) (by norm_num) hi) (groupCheck_spec h).2.1

/-- **The stored rows of a group at a node of the family are the table rows of its columns.**
For every panel `p`, node `i` and group `g` of the rule with `64` panels, if the check
`ballGroupCheck p i g tab` passes and every row `groupRow … t k`, `t < 5`, `k < 3`, of the
group at the node, at the scale `nodeShift p` of the panel, is a packed row of `799` slots of
width `128` whose entries fit: for every column `t < 5` the table `storedTable tab t` is the
table `groupTable … t` of the column at the node. This is `storedTable_eq_groupTable` at the
node, with the fourth part of the check. -/
theorem storedTable_eq_groupTable_of_ballGroupCheck {p i g tab : ℕ}
    (h : ballGroupCheck p i g tab = true)
    (hrows : ∀ t < 5, ∀ k < 3, ∃ c,
      groupRow (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i) (gramNodeV 64 i)
        (nodeShift p) g t k = zPack 128 799 c ∧ ZFits 128 799 c)
    {t : ℕ} (ht : t < 5) :
    storedTable tab t =
      groupTable (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i) (gramNodeV 64 i)
        (nodeShift p) g t := by
  unfold ballGroupCheck at h
  exact storedTable_eq_groupTable (groupCheck_spec h).2.2.2 hrows ht

end NavierStokes.Nonuniqueness.Exact.OddBall
