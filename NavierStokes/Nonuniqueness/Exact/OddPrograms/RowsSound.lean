/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafNear
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafSizes
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowParity
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VectorRows

/-!
# The rows of the odd row program are near the rows of the residual table

## Motivation

The rules for (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) take, at a
node `β`, three packed integers with the proposition `ResidualRowsNear`: the rows in `θ` of the
weighted residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field, with a parity, a cap and a
distance. When do the three integers `RowKernel.residualRow a j k` of the row program have it?

## The idea

The three rows are one row expression each, evaluated at the 27 leaves of the field and at
five scalars of the node. Three facts about integers and two about real numbers give the
proposition.

* If every leaf is a packed row of integers, a row is the packed row of the entries of its
  expression at these integers (`residualRow_eq_zPack`).
* If the entries of the leaves sit on the slots of the parities `residualLeafParity`, the
  entries of the row `k` sit on the slots of the parity `residualSlotParity k`.
* The check of the node bounds the sum of the absolute values of the row by the cap of the
  record, once an entry is known to fit a slot (`sizeGuards_spec`).
* If the integer leaves over their grids are within `ε₁ i` of the exact leaves
  `residualLeaves B A lam β` in the sum of absolute values and the scalars within `δ k` of the
  exact scalars, the entries over `2^222` are within `RowExpr.err1` of the entries at the exact
  leaves, in the sum of absolute values.
* The entries at the exact leaves are `B.scale ^ 2` times the Laurent rows of the residual
  table (`coeff_velExprOf_residualLeaves`).

So the rows over `B.scale ^ 2 · 2^222` are within `E / B.scale ^ 2` of the Laurent rows of the
table, for every `E` that bounds `RowExpr.err1` of the three expressions.

The facts about the leaves come from the 23 first stages of the node. If the stages are packed
rows of integers within known distances of the exact stages (the proposition
`RowKernel.StagesNear`), the vectors of scalars are packed rows
(`OperatorKernel.scalarsOf_getD_eq_zPack`), the guards of the check bound their entries, the
leaves are packed rows (`RowKernel.leaf_eq_zPack`) on the slots of their parities
(`RowKernel.leafRow_parity`), near the exact leaves (`RowKernel.sum_abs_leafRow_div_sub_le`),
with sizes at most the caps that the check tests (`RowKernel.sum_abs_leafRow_div_le`), and the
five scalars are near the exact ones for node words (`OperatorKernel.abs_scal_sub_opScalars_le`).

## Main results

* `RowKernel.scalarGuards_spec`, `sizeGuards_spec`, `rowCheck_spec` (all records, all nodes):
  what a passed check of a node says, index by index.
* `RowKernel.residualRow_eq_zPack` (all records, all integer leaves): a row as the packed row
  of the entries of its expression.
* `RowKernel.residualRowsNear_of_leaves` (scope: all records, all stored odd fields of
  positive scale with the angular size of the record, all profiles, all `λ`, all `β`, all
  nodes and fields of the record; from the five facts about the leaves and the scalars):
  `ResidualRowsNear` for the three rows of a field at a node.
* `RowKernel.StagesNear` (a proposition; all records, fields, profiles, numbers `λ`, angles,
  nodes and families of integers): the 23 stages of a field at a node are packed rows of
  bounded integers within given distances of the exact stages. It is what a row program on
  these stages takes of them: `residualRowsNear_of_stages` here; the leaves of the solve of
  (4.87) are made of the same stages (`Exact/AuxSolve/SolveRowsSound.lean`).
* `RowKernel.residualRowsNear_of_stages` (scope: all records with 150 angular columns, one
  slot width for the stages of the fields and rows on the grid `2^-80`, all stored odd fields
  of the scale `22`, all profiles, all `λ`, all `β` with node words, all nodes that pass the
  check and all fields of the record; from `StagesNear` and the sizes, parities and distances
  of the stored angular rows): `ResidualRowsNear` with the distance `E' / 22²`, for every `E'`
  that bounds `RowExpr.err1` at the distances `leafErr` of the leaves.

## Relations

`ResidualRowsNear` (`RowsNear.lean`); `coeff_velExprOf_residualLeaves` (`ExactRows.lean`);
`coeff_velExprOf_parity` (`RowParity.lean`); `RowExpr.sum_abs_cast_coeff_div_sub_le`,
`RowExpr.abs_coeff_le_of_size`, `sum_abs_le_of_zAbsSum_zPack_le`
(`Upstream/SymLean/Numerics/RowExprGrid.lean`, `RowExprSize.lean`); `pack_eq_zPack_of_len_le`,
`scaled_velExprOf`, `scale_velExprOf`, `len_velExprOf_le`, `sum_abs_scaledRow_sub_le` of the
even program (`Exact/InverseResidual/OperatorRowSpec.lean`, `OperatorVelFamily.lean`,
`OperatorRowScaled.lean`). The leaves as packed rows are `RowKernel.leaf_eq_zPack`
(`LeafRows.lean`), their parities `RowKernel.leafRow_parity` (`RowParity.lean`), their
distances `RowKernel.sum_abs_leafRow_div_sub_le` with `leafErr` and `RowKernel.AngularNear`
(`LeafNear.lean`), their sizes `RowKernel.sum_abs_leafRow_div_le` (`LeafSizes.lean`); the
vectors `OperatorKernel.scalarsOf_getD_eq_zPack_of_lt`, `_of_le` (`VectorRows.lean`); the
exact stages `stageReals` (`StageNear.lean`) and `profileStageReals` (`VectorNear.lean`).
`RowKernel.exists_stagesNear_of_checks` (`ProgramSound.lean`) gives `StagesNear` from the
checks of the data rows and the six stages of the profile, and `RowKernel.residualRowsNear`
there is this module's `residualRowsNear_of_stages` after it; the statements for the records
at a node with sound words are `RowKernel.exists_stagesNear_of_wordsSoundAt` and
`RowKernel.residualRowsNear_of_wordsSoundAt` (`ExactCert/OddPrograms/MeshRows.lean`).

## What stays open

In `residualRowsNear_of_stages` the proposition `StagesNear`, the node words, and the sizes,
parities and distances of the stored angular rows are hypotheses. For the stages of a field
`StagesNear` follows from the data rows and the mode words of the node (`StageRows.lean`,
`StageNear.lean`, `StageFits.lean`, put together in `ProgramSound.lean`); the stages of the
profile are those of the even program. No record is shown to satisfy the hypotheses in this
module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (NodeWords)

namespace RowKernel

variable (K : RowKernel)

/-! ### What the check of a node says -/

/-- The guards of the scalars at a node, index by index: the seventeen vectors of the fields
and the six of the profile. -/
theorem scalarGuards_spec {a : ℕ} (h : K.scalarGuards a = true) :
    (∀ i < 17, zGuard K.base.w K.base.nF (K.base.gS i) ((K.scalars a).getD i 0) = true) ∧
      ∀ i < 6, zGuard K.base.v K.base.K (K.base.gS (17 + i))
        ((K.scalars a).getD (17 + i) 0) = true := by
  unfold scalarGuards at h
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨fun i hi ↦ natAll_spec h'.1 hi, fun i hi ↦ natAll_spec h'.2 hi⟩

/-- The caps of the leaves and of the rows of a field at a node, index by index: the sums of
absolute values of the 27 leaves and of the three rows. -/
theorem sizeGuards_spec {a j : ℕ} (h : K.sizeGuards a j = true) :
    (∀ i < 27, zAbsSum K.base.W K.base.nX (K.leaf a j i) ≤ K.base.cap i) ∧
      ∀ k < 3, zAbsSum K.base.W K.base.nX (K.residualRow a j k) ≤ K.base.capX := by
  unfold sizeGuards at h
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨fun i hi ↦ Nat.le_of_ble_eq_true (natAll_spec h'.1 hi),
    fun k hk ↦ Nat.le_of_ble_eq_true (natAll_spec h'.2 hk)⟩

/-- A passed check of a node: the guards of the scalars, and the caps of every field. -/
theorem rowCheck_spec {a : ℕ} (h : K.rowCheck a = true) :
    K.scalarGuards a = true ∧ ∀ j < K.base.F, K.sizeGuards a j = true := by
  unfold rowCheck at h
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨h'.1, fun j hj ↦ natAll_spec h'.2 hj⟩

/-! ### The rows from the leaves -/

/-- **A row of a field is the packed row of the entries of its expression.** If every leaf of
the field `j` at the node `a` is the packed row of the integers `cl i`, the row `k` is the
packed row, on `2 (2L + 2K + 1) + 1` slots, of the entries of `velExprOf K k` at these
integers and at the scalars of the node. For every record with the profile size `K`. -/
theorem residualRow_eq_zPack {L Kp : ℕ} (hK : K.base.K = Kp) {a j : ℕ} {cl : ℕ → ℕ → ℤ}
    (hx : ∀ i, K.leaf a j i = zPack K.base.W (opLeafLen L Kp i) (cl i)) (k : ℕ) :
    K.residualRow a j k = zPack K.base.W (2 * (2 * L + 2 * Kp + 1) + 1)
      (RowExpr.coeff (opLeafLen L Kp) cl (K.base.scal a) (velExprOf Kp k)) := by
  have e : K.residualRow a j k = RowExpr.pack K.base.W (K.leaf a j) (K.base.scal a)
      (velExprOf K.base.K k) := rfl
  rw [e, hK]
  exact pack_eq_zPack_of_len_le (K.base.scal a) hx (velExprOf Kp k) (len_velExprOf_le L Kp k)

/-- **The three rows of a field at a node are near the rows of the residual table, from the
leaves.** For a record `K` with the angular sizes `L` of the fields and `Kp` of the profile, a
stored odd field `B` of positive scale and a profile `A` with these sizes, numbers `λ` and
`β`, a node `a` and a field `j` of the record, let

* every leaf be the packed row of integers `cl i` (`hx`) whose nonzero entries below the
  length of the leaf sit on the slots of the parity `residualLeafParity i` (`hc`);
* the leaves over their grids be within `ε₁ i` of the exact leaves `residualLeaves B A lam β`
  in the sum of absolute values (`hρ`), with sums of absolute values at most `S i` (`hS`);
* the scalars of the node over their grids be within `δ k` of the exact scalars
  `opScalars B.scale β` (`hζ`) and at most `Z k` (`hZ`);
* `E` bound `RowExpr.err1 ε₁ S δ Z` of the three expressions (`hE`);
* an entry of a row be at most `2 ^ g`, by the sizes (`hSx`), and `2 ^ g` fit the slots of the
  rows (`hg`, `hfit`);
* the sizes of the field pass the check of the node (`hcheck`).

Then the three integers `K.residualRow a j k` are, over `B.scale ^ 2 · 2^222`, within
`E / B.scale ^ 2` of the Laurent rows on the window `2L + 2K + 1` of the weighted residual
table `B.rawResidualTrig A lam` at `β`, with the parities `residualSlotParity` and the cap of
the record: the proposition `ResidualRowsNear`. The degrees `Nβ ≥ 2N + 2M + 7`,
`Nθ ≥ 2K + 2L + 1` are those that hold the table. -/
theorem residualRowsNear_of_leaves {M L N Kp Nβ Nθ : ℕ} (hL : K.base.L = L)
    (hK : K.base.K = Kp) (B : Eigenpair.CandidateCoefficients M L)
    (A : SpectralProfile.CandidateCoefficients N Kp) {lam β : ℝ} (hs : 0 < B.scale)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * Kp + 2 * L + 1 ≤ Nθ)
    {a j : ℕ} {cl : ℕ → ℕ → ℤ}
    (hx : ∀ i, K.leaf a j i = zPack K.base.W (opLeafLen L Kp i) (cl i))
    (hc : ∀ i, ∀ q < opLeafLen L Kp i, cl i q ≠ 0 → q % 2 = residualLeafParity i)
    {ε₁ S δ Z : ℕ → ℝ}
    (hρ : ∀ i, ∑ q ∈ range (opLeafLen L Kp i),
      |(cl i q : ℝ) / 2 ^ opLeafScale i - residualLeaves B A lam β i q| ≤ ε₁ i)
    (hS : ∀ i, ∑ q ∈ range (opLeafLen L Kp i), |(cl i q : ℝ) / 2 ^ opLeafScale i| ≤ S i)
    (hζ : ∀ k, |(K.base.scal a k : ℝ) / 2 ^ opScalarScale k - opScalars B.scale β k| ≤ δ k)
    (hZ : ∀ k, |(K.base.scal a k : ℝ) / 2 ^ opScalarScale k| ≤ Z k)
    {E : ℝ} (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S δ Z (velExprOf Kp k) ≤ E)
    {g : ℕ} (hg : g + 1 < K.base.W) (hfit : K.base.nX * 2 ^ g < 2 ^ K.base.W - 1)
    (hSx : ∀ k : Fin 3, 2 ^ 222 * RowExpr.size S Z (velExprOf Kp k) ≤ (2 : ℝ) ^ g)
    (hcheck : K.sizeGuards a j = true) :
    ResidualRowsNear Nβ Nθ K.base.W (B.scale ^ 2 * 2 ^ 222) K.base.capX
      (fun k ↦ K.residualRow a j k) B A lam β (E / B.scale ^ 2) := by
  intro k
  have hn : 2 * (2 * L + 2 * Kp + 1) + 1 = K.base.nX := by
    have e : K.base.nX = 4 * (K.base.L + K.base.K) + 3 := rfl
    rw [e, hL, hK]
    omega
  have hlen := len_velExprOf_le L Kp k
  have he := scaled_velExprOf Kp k
  have hpack := K.residualRow_eq_zPack hK hx k
  have hb : ∀ q < 2 * (2 * L + 2 * Kp + 1) + 1,
      |RowExpr.coeff (opLeafLen L Kp) cl (K.base.scal a) (velExprOf Kp k) q| ≤ 2 ^ g :=
    fun q _ ↦ RowExpr.abs_coeff_le_of_size hS hZ _ he (by
      rw [scale_velExprOf]
      exact_mod_cast hSx k) q
  have hcap := (K.sizeGuards_spec hcheck).2 k k.isLt
  rw [hpack] at hcap
  refine ⟨_, hpack, fun q hq ↦ coeff_velExprOf_parity (K.base.scal a) hc k hq,
    sum_abs_le_of_zAbsSum_zPack_le hg hn.le hb hfit hcap, ?_⟩
  have h := RowExpr.sum_abs_cast_coeff_div_sub_le hρ hS hζ hZ (velExprOf Kp k) he hlen
  rw [scale_velExprOf] at h
  have h' : ∑ q ∈ range (2 * (2 * L + 2 * Kp + 1) + 1),
      |((RowExpr.coeff (opLeafLen L Kp) cl (K.base.scal a) (velExprOf Kp k) q : ℤ) : ℝ) /
          2 ^ 222 -
        B.scale ^ 2 * velocityLaurentRow
          (fun k ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) β
          (2 * L + 2 * Kp + 1) k q| ≤ E := by
    refine le_trans (le_of_eq (sum_congr rfl fun q hq ↦ ?_)) (h.trans (hE k))
    rw [coeff_velExprOf_residualLeaves B A h₁ h₂ lam β k (mem_range.mp hq)]
  exact sum_abs_scaledRow_sub_le (pow_pos hs 2) h'

/-! ### The rows from the stages -/

/-- A slot of the field `j < F` of a vector over all fields is a slot of the vector. -/
theorem mul_add_lt_nF {j l : ℕ} (hj : j < K.base.F) (hl : l < K.base.L) :
    K.base.L * j + l < K.base.nF := by
  have e : K.base.nF = K.base.F * K.base.L := rfl
  rw [e]
  calc K.base.L * j + l < K.base.L * j + K.base.L := Nat.add_lt_add_left hl _
    _ = K.base.L * (j + 1) := (Nat.mul_succ _ _).symm
    _ ≤ K.base.L * K.base.F := Nat.mul_le_mul_left _ hj
    _ = K.base.F * K.base.L := Nat.mul_comm _ _

/-- **The 23 stages of a field at a node are packed rows near the exact stages.** For a record
`K`, a stored odd field `B` with 150 angular columns (of any radial size), a profile `A`,
numbers `λ` and `β`, a node index `a`, a field `j` of the record, a grid `2^-m`, integers
`st s k`, bounds `2 ^ bF`, `2 ^ bT`, `2 ^ bP` and numbers `E s`, `Ξ s`:

* the stages `s < 17` of the node (the twelve of the sources, the two of the pressure and the
  three of the eigenvalue term) are the packed rows of `st s` in the slots of the fields, and
  the stages `17 ≤ s < 23` (the profile) in the slots of the profile;
* the entries are at most `2 ^ bF` for `s < 14`, `2 ^ bT` for `14 ≤ s < 17` and `2 ^ bP` for
  the profile;
* the columns of the field `j` of the stages `s < 17`, over `2^m`, are within `E s` of the
  exact stages `stageReals B lam β s` in the sum over the columns, with the sizes `Ξ s`, and
  the stages of the profile, over `2^m`, within `E s` of `profileStageReals A β s`, with the
  sizes `Ξ s`.

This is what a row program on the stages takes of them: `residualRowsNear_of_stages` here;
the leaves of the solve of (4.87) are made of the same stages
(`Exact/AuxSolve/SolveRowsSound.lean`). For the stages of the program it is proved once, from
the checks of the data rows and the six stages of the profile (`exists_stagesNear_of_checks`,
`ProgramSound.lean`). -/
structure StagesNear {M N Kp : ℕ} (B : Eigenpair.CandidateCoefficients M 150)
    (A : SpectralProfile.CandidateCoefficients N Kp) (lam β : ℝ) (a j m : ℕ)
    (st : ℕ → ℕ → ℤ) (bF bT bP : ℕ) (E Ξ : ℕ → ℝ) : Prop where
  /-- The stages of the fields are packed rows in the slots of the fields. -/
  rows : ∀ s < 17, (K.stageList a).getD s 0 = zPack K.base.w K.base.nF (st s)
  /-- The stages of the profile are packed rows in the slots of the profile. -/
  prows : ∀ s, 17 ≤ s → s < 23 → (K.stageList a).getD s 0 = zPack K.base.v K.base.K (st s)
  /-- The entries of the stages of the sources and of the pressure are at most `2 ^ bF`. -/
  entries_le : ∀ s < 14, ∀ k < K.base.nF, |st s k| ≤ 2 ^ bF
  /-- The entries of the stages of the eigenvalue term are at most `2 ^ bT`. -/
  eigen_le : ∀ s, 14 ≤ s → s < 17 → ∀ k < K.base.nF, |st s k| ≤ 2 ^ bT
  /-- The entries of the stages of the profile are at most `2 ^ bP`. -/
  pentries_le : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.base.K, |st s k| ≤ 2 ^ bP
  /-- The columns of the field `j` are near the exact stages of the field. -/
  near : ∀ s < 17, ColsNear m (fun l : Fin 150 ↦ st s (K.base.L * j + l))
    (stageReals B lam β s) (E s) (Ξ s)
  /-- The stages of the profile are near the exact stages of the profile. -/
  pnear : ∀ s, 17 ≤ s → s < 23 → ColsNear m (fun l : Fin Kp ↦ st s l)
    (profileStageReals A β s) (E s) (Ξ s)

/-- **The three rows of a field at a node are near the rows of the residual table, from the
23 stages.** For a record `K` with 150 angular columns, the profile size `Kp`, one slot width
for all stages of the fields (`hwt`) and rows on the grid `2^-80` (`hr₂`), a stored odd field
`B` of the scale `22` with the radial size of the record, a profile `A`, numbers `λ` and `β`,
a node `a` with node words of `β` (`hw`) that passes its check (`hcheck`), and a field `j` of
the record, let

* the 23 stages of the node be packed rows of integers `st s` near the exact stages on the
  grid `2^-m`, with the distances `E s` and the sizes `Ξ s`: the proposition `StagesNear`
  (`hst`), with bounds `2 ^ bF`, `2 ^ bT`, `2 ^ bP` of the entries that leave room in the slots
  (`hwF`, `hwT`, `hwP`);
* the stored angular rows have the sizes `LeafSlots` (`hslots`) for bounds of the entries of
  the vectors that the guard widths give (`hgS`, `hgP`), the parities of the odd family
  (`hlam`, `hplam`) and the distances `AngularNear` from the exact rows on the grid `2^-b`,
  `m + b = 160` (`hN`, `hmb`);
* `E'` bound `RowExpr.err1` of the three expressions at distances `ε₁ i` of the leaves that
  are at least `leafErr` (`hε`), sizes `S i` that are at least the sizes
  `cap i / 2^(grid of the leaf i)` that the check tests (`hSle`), and the distances and sizes
  `opScalarErr`, `opScalarSize` of the scalars (`hE`);
* an entry of a row be at most `2 ^ g` by these sizes (`hSx`), with `2 ^ g` and the entries of
  the leaves fitting the slots of the rows (`hg`, `hfit`, `hW`, `hX`).

Then the three integers `K.residualRow a j k` have `ResidualRowsNear` with the scale
`22² · 2^222` and the distance `E' / 22²` from the Laurent rows of `B.rawResidualTrig A lam` at
`β`, for all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2Kp + 301` of the table (`h₁`, `h₂`). The
hypotheses `hwt` and `hwT` are about the width `wt`. No value of the odd program depends on
it; it enters through the statement of the vectors
(`OperatorKernel.scalarsOf_getD_eq_zPack`, `VectorRows.lean`), which has the stage widths of
the even program (`OperatorKernel.stageWidth`, `vecWidth`), where the stages `14` to `16` sit
in slots of the width `wt`. -/
theorem residualRowsNear_of_stages {N Kp Nβ Nθ : ℕ} (hL : K.base.L = 150)
    (hK : K.base.K = Kp) (hwt : K.base.wt = K.base.w) (hr₂ : K.base.r₂ = 80)
    (B : Eigenpair.CandidateCoefficients K.base.M 150)
    (A : SpectralProfile.CandidateCoefficients N Kp) {lam β : ℝ} (hB : B.scale = 22)
    (h₁ : 2 * N + 1 + (2 * K.base.M + 3) + 3 ≤ Nβ) (h₂ : 2 * Kp + 2 * 150 + 1 ≤ Nθ)
    {a j : ℕ} (hj : j < K.base.F)
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    {st : ℕ → ℕ → ℤ} {bF bT bP m : ℕ} {E Ξ : ℕ → ℝ}
    (hst : K.StagesNear B A lam β a j m st bF bT bP E Ξ)
    (hwF : bF + 80 ≤ K.base.w) (hwT : bT + 2 ≤ K.base.wt) (hwP : bP + 70 ≤ K.base.v)
    {b : ℕ} (hmb : m + b = 160)
    {gS gP gΛ gΛP : ℕ} (hslots : K.base.LeafSlots gS gP gΛ gΛP)
    (hgS : ∀ v < 17, K.base.gS v ≤ gS + 1)
    (hgP : ∀ v, 17 ≤ v → v < 23 → K.base.gS v ≤ gP + 1)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    (hplam : ∀ f < 7, ∀ l < K.base.K, ∀ k < K.base.nP,
      signedSlot K.base.W₂ k (K.base.plam f l) ≠ 0 → k % 2 = profileFamilyParity f)
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear 150 Kp b A₁ η P₁ ηP)
    (hW : K.base.W₂ + 62 < K.base.W)
    (hX : K.base.nX * 2 ^ (K.base.W₂ + 61) < 2 ^ K.base.W - 1)
    {ε₁ S : ℕ → ℝ} (hε : ∀ i, leafErr m 150 Kp E Ξ A₁ η P₁ ηP i ≤ ε₁ i)
    (hSle : ∀ i, (K.base.cap i : ℝ) / 2 ^ opLeafScale i ≤ S i) {E' : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExprOf Kp k) ≤ E')
    {g : ℕ} (hg : g + 1 < K.base.W) (hfit : K.base.nX * 2 ^ g < 2 ^ K.base.W - 1)
    (hSx : ∀ k : Fin 3, 2 ^ 222 * RowExpr.size S opScalarSize (velExprOf Kp k) ≤
      (2 : ℝ) ^ g)
    (hcheck : K.rowCheck a = true) :
    ResidualRowsNear Nβ Nθ K.base.W (22 ^ 2 * 2 ^ 222) K.base.capX
      (fun k ↦ K.residualRow a j k) B A lam β (E' / 22 ^ 2) := by
  obtain ⟨hstF, hstP, hbF, hbT, hbP, hcF, hcP⟩ := hst
  obtain ⟨hguard, hsizes⟩ := K.rowCheck_spec hcheck
  obtain ⟨hgF, hgPr⟩ := K.scalarGuards_spec hguard
  have hsize := hsizes j hj
  have hst : ∀ s < 23, (K.stageList a).getD s 0 =
      zPack (K.base.stageWidth s) (K.base.vecLen s) (st s) :=
    fun s hs ↦ K.base.getD_eq_zPack_stageWidth hwt hstF hstP hs
  -- the vectors in the slots that the series read
  have hvF : ∀ v < 17, (K.scalars a).getD v 0 =
        zPack K.base.w K.base.nF (K.base.vecRow a st v) ∧
      ZFits K.base.w K.base.nF (K.base.vecRow a st v) := fun v hv ↦
    K.base.scalarsOf_getD_eq_zPack_of_lt hwt hw hst hbF hbT hbP hwF hwT hwP hv
  have hvP : ∀ v, 17 ≤ v → v < 23 → (K.scalars a).getD v 0 =
        zPack K.base.v K.base.K (K.base.vecRow a st v) ∧
      ZFits K.base.v K.base.K (K.base.vecRow a st v) := fun v h17 hv ↦
    K.base.scalarsOf_getD_eq_zPack_of_le hw hst hbF hbT hbP hwF hwT hwP h17 hv
  -- the entries of the vectors, from the guards
  have hxF : ∀ v < 17, ∀ l < K.base.L,
      |K.base.vecRow a st v (K.base.L * j + l)| ≤ 2 ^ gS := fun v hv l hl ↦ by
    have hG := hgF v hv
    rw [(hvF v hv).1] at hG
    exact (abs_le_of_zGuard (hvF v hv).2 hG (K.mul_add_lt_nF hj hl)).trans
      (pow_le_pow_right₀ (by norm_num) (by have := hgS v hv; omega))
  have hxP : ∀ v, 17 ≤ v → v < 23 → ∀ l < K.base.K, |K.base.vecRow a st v l| ≤ 2 ^ gP :=
    fun v h17 hv l hl ↦ by
    have hG := hgPr (v - 17) (by omega)
    rw [show 17 + (v - 17) = v by omega, (hvP v h17 hv).1] at hG
    exact (abs_le_of_zGuard (hvP v h17 hv).2 hG hl).trans
      (pow_le_pow_right₀ (by norm_num) (by have := hgP v h17 hv; omega))
  -- the leaves: packed rows, parities, distances, sizes
  have hx : ∀ i, K.leaf a j i = zPack K.base.W (opLeafLen K.base.L K.base.K i)
      (K.leafRow (K.base.vecRow a st) j i) := fun i ↦
    K.leaf_eq_zPack hslots hj hvF hvP hxF hxP i
  have hc : ∀ i, ∀ q < opLeafLen K.base.L K.base.K i,
      K.leafRow (K.base.vecRow a st) j i q ≠ 0 → q % 2 = residualLeafParity i :=
    fun i q hq h ↦ K.leafRow_parity (by rw [hr₂]; norm_num) hlam hplam _ j hq h
  have hS : ∀ i, ∑ q ∈ range (opLeafLen K.base.L K.base.K i),
      |(K.leafRow (K.base.vecRow a st) j i q : ℝ) / 2 ^ opLeafScale i| ≤ S i := fun i ↦
    (K.sum_abs_leafRow_div_le hslots hW hX hj hvF hvP hxF hxP (K.sizeGuards_spec hsize).1
      i).trans (hSle i)
  rw [hL, hK] at hx hc hS
  have hρ := fun i ↦ (K.sum_abs_leafRow_div_sub_le B A (lam := lam) hw hL hK hB hmb hr₂ hcF
    hcP hN i).trans (hε i)
  have h := K.residualRowsNear_of_leaves hL hK B A (by rw [hB]; norm_num) h₁ h₂ hx hc hρ hS
    (fun k ↦ by rw [hB]; exact K.base.abs_scal_sub_opScalars_le hw k)
    (K.base.abs_scal_div_le hw) hE hg hfit hSx hsize
  rw [hB] at h
  exact h

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
