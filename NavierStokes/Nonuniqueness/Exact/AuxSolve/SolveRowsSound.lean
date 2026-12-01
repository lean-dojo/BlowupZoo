/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolveExactRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowSound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rows of the adjoint, Stokes and Laplacian programs are near the rows of their tables

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) is enclosed through the rows in `θ`, at nodes `β`, of three tables of a stored odd
field: the adjoint residual `L_Ū^* v - λ v`, the Stokes residual `Δv - ∇q - λ v` and the
Laplacian `Δv`. A rule takes three packed integers with the proposition `VelocityRowsNear`: a
parity, a cap and a distance from the Laurent rows of a table. When do the three integers
`RowKernel.adjointRow`, `stokesRow`, `laplaceRow` of `SolvePrograms.lean` have it?

## The idea

A row is one row expression, evaluated at the 32 leaves of the field and at nine scalars of the
node. The argument of the residual program (`RowsSound.lean`) does not depend on the
expression or on the program, so it is stated once, with no record: if the leaves are packed
rows of integers on the slots of their parities, near exact leaves over their grids and with
bounded sums of absolute values; if the scalars are near exact scalars; if every sum of an
expression adds rows of one scale and of one parity; and if the entries of the expression at
the exact leaves are `σ` times the Laurent row of a table, then the packed value of the
expression is a packed row near that Laurent row (`velocityRowsNear_pack`).

For the program of `SolvePrograms.lean` the facts about the leaves and the scalars are one
proposition, `RowKernel.SolveInputsNear`, and the facts about a family of three expressions
one record, `SolveRowExprs`. The first is proved from the 23 first stages of the node, under
the hypotheses of `RowKernel.residualRowsNear_of_stages` and with the proofs of its 27 leaves.
The five new leaves are series of the kinds that the residual program has.

* The leaves `27, 28, 29` are the rounded series of the stages `3, 4, 5`, the derivatives in
  `β`, on the families of the three components: the integers `weightedVelocityEntry` of
  `VelocityRowSound.lean` at another vector. A stage is not a vector of scalars, so the check
  of the scalars does not bound its entries: `RowKernel.derivGuards` does.
* The leaves `30, 31` are the series of the vectors `12, 13` on the families `0, 3`, moved up
  by `62` bits, as the leaf `26` with the vector `14`. The guards of the scalars bound the
  entries of these vectors.
* The four new scalars are exact products of the two node words, so they are within
  `969 / 2^62` and `485 / 2^62` of `22² sin β cos β`, `22² sin² β` and their halves.

The three families of expressions have the record `SolveRowExprs`, and the record
`SolveRowTables` of `SolveExactRows.lean` says that the entries of a family at the exact leaves
are the rows of its tables. So the rows of the program are stated once, for every family with
the two records (`RowKernel.solveRowsNear`): the integers `adjointRow`, `stokesRow`,
`laplaceRow` are the packed values of the three families, by definition. An expression of the
Laplacian is the expression of the Stokes residual without one term, so its bounds of the error
and of the size are at most those of the Stokes residual, for all numbers that are not
negative at that term.

## Main results

General (scope: all).

* `velocityRowsNear_pack`: three packed row expressions over any leaves and scalars are near
  the Laurent rows of three tables. `RowKernel.residualRowsNear_of_leaves` is a case; an
  `example` derives it.
* `abs_mul_wordProduct_div_sub_le`: a multiple of a product of two words of a node, on the
  grid `2^-142`, against the product of the numbers.
* `opLeafLen_of_ge`, `OperatorKernel.vecRow_twelve_add`.
* `solveLeaf_cases` (every natural number `i`): `i ≤ 26`, or `i = 27 + c` with `c < 3`, or
  `i = 30 + c` with `c < 2`, or `i ≥ 32`. These are the ranges on which the 32 leaves branch.

The three families (scope: all `L`, `K`).

* `SolveRowExprs`, `solveRowExprs_adjointExprOf`, `solveRowExprs_stokesExprOf`,
  `solveRowExprs_laplaceExprOf`: every sum adds rows of the scale `222` and of one parity, the
  parity of the component `k` is `residualSlotParity k`, and an expression has at most
  `2 (2L + 2K + 1) + 1` slots.
* `err1_laplaceExprOf_le_err1_stokesExprOf`, `size_laplaceExprOf_le_size_stokesExprOf` (all
  `K`, all `k`, all distances and sizes that are not negative at the leaf `24 + k` and at the
  scalar `2`): `RowExpr.err1` and `RowExpr.size` of an expression of the Laplacian are at most
  those of the expression of the Stokes residual.

For every record `K : RowKernel` (scope: all records, nodes and fields of the record).

* `RowKernel.solveLeafCaps_spec`, `solveLeafCheck_spec`, `derivGuards_spec`: what the checks
  say, index by index.
* `RowKernel.solveLeafRow`, `solveLeaf_eq_zPack`, `solveLeafRow_parity`,
  `sum_abs_solveLeafRow_div_le`, `sum_abs_solveLeafRow_div_sub_le`: the integer entries of the
  32 leaves, the leaves as packed rows, their parities, their sizes from the caps and their
  distances `solveLeafErr` from the exact leaves `solveLeaves`.
* `RowKernel.abs_solveScal_sub_solveScalars_le`, `abs_solveScal_div_le`: the nine scalars
  against `solveScalars 22 β`, with the distances `solveScalarErr` and the sizes
  `solveScalarSize`.
* `RowKernel.SolveInputsNear`, `RowKernel.solveInputsNear_of_stages` (scope: all records with
  150 angular columns and rows on the grid `2^-80`, all stored odd fields of the scale `22`,
  all profiles, all `λ`, all `β` with node words, all nodes that pass `solveLeafCheck` and
  `derivGuards`, all fields of the record; from `RowKernel.StagesNear`, the 23 stages as
  packed rows with their distances from the exact stages).
* `RowKernel.solveRowsNear` (every family with the record `SolveRowExprs` that computes `22²`
  times three tables, the record `SolveRowTables`): `VelocityRowsNear` on the window
  `2L + 2K + 1`, with the scale `22² · 2^222`, the parities `residualSlotParity`, a cap that a
  kernel check of the three rows gives, and the distance `E / 22²` for every `E` that bounds
  `RowExpr.err1` of the three expressions. The rows `RowKernel.adjointRow`, `stokesRow`,
  `laplaceRow` are the cases of the three families.

## Relations

`RowKernel.solveLeaf`, `derivLeaf`, `massLeaf`, `solveScal`, `solveLeafCaps`,
`solveLeafCheck`, `derivGuards`, the expressions and the tables `solveLeafScale`,
`solveScalarScale`, `solveLeafParity` (`SolvePrograms.lean`, which defines the rows
`RowKernel.adjointRow`, `stokesRow`, `laplaceRow` as packed values); `solveLeaves`,
`solveScalars`, `fieldDerivRow`, `SolveLeafShapes`, `SolveRowTables`,
`SolveRowTables.coeff_eq` (`SolveExactRows.lean`). `RowKernel.rowsNear_of_wordsSoundAt`
(`ExactCert/AuxSolve/SolveRows.lean`) uses `solveRowsNear`, and the numbers of the Laplacian
there use the two comparisons with the Stokes residual.
`RowKernel.solveLeafCap_div_le_of_base_eq` and `solveLeafErr_le_solveCommonLeafErr` there split
a leaf index by `solveLeaf_cases`, as four proofs of this module do.
From the residual program: `RowKernel.leaf_eq_zPack`, `leafRow` (`LeafRows.lean`),
`leafRow_parity` (`RowParity.lean`), `sum_abs_leafRow_div_sub_le`, `leafErr`, `seriesBound`,
`AngularNear` (`LeafNear.lean`), `sum_abs_leafRow_div_le` (`LeafSizes.lean`),
`scalarGuards_spec`, `mul_add_lt_nF`, `StagesNear`, `residualRowsNear_of_stages`
(`RowsSound.lean`), `weightedVelocityEntry`, `leafU_series_velocityFamily_eq_zPack`,
`weightedVelocityEntry_parity`, `abs_weightedVelocityEntry_le`, `velocityFamily_lt`,
`massRow_eq_rowCombination_sourceStage` (`VelocityRowSound.lean`),
`stageReals`, `sourceStage` (`StageNear.lean`), `familyLaurent` (`VectorNear.lean`),
`VelocityRowsNear`, `residualSlotParity` (`RowsNear.lean`). From the even program:
`OperatorKernel.leafF_seriesOf_zPack` (`OperatorLeafSpec.lean`),
`sum_abs_round_div_sub_le_of_stored`, `sum_abs_cast_mul_div_sub_le_of_stored`, `SeriesNear`,
`abs_scal_sub_opScalars_le` (`OperatorLeafNear.lean`), `abs_scal_div_le`
(`OperatorRowNear.lean`), `pack_eq_zPack_of_len_le` (`OperatorRowSpec.lean`),
`sum_abs_scaledRow_sub_le` (`OperatorRowScaled.lean`), `natBle_false`
(`AngularRowSound.lean`). Staged for SymLean:
`RowExpr.sum_abs_cast_coeff_div_sub_le`, `RowExpr.abs_coeff_le_of_size`,
`sum_abs_le_of_zAbsSum_zPack_le`, `RowExpr.coeff_parity_of_lt`, `PackedRowNear`.

## What stays open

No record is shown to satisfy the hypotheses in this module, and no number is evaluated:
`solveLeafErr` is a formula in the numbers of the stages and of the stored rows, and `E` is a
hypothesis. In `solveInputsNear_of_stages` the proposition `StagesNear`, the node words, and
the sizes, parities and distances of the stored angular rows are hypotheses, as in
`residualRowsNear_of_stages`. Every statement about the 32 leaves
asks for the stages of the profile, also for the Stokes and the Laplacian rows, which read no
leaf of the profile: a row expression is not shown here to depend only on the leaves that it
reads.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset

/-! ### Lengths, vectors and words -/

/-- A leaf index from `24` on has `4L + 1` slots: the three table leaves of the residual
program and every index after them. -/
theorem opLeafLen_of_ge {L K i : ℕ} (h : 24 ≤ i) : opLeafLen L K i = 4 * L + 1 := by
  have hb : Nat.beq i 23 = false := by
    cases h' : Nat.beq i 23
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h') (by omega)
  rw [opLeafLen, natBle_false (show ¬i ≤ 12 by omega), Bool.cond_false,
    natBle_false (show ¬i ≤ 22 by omega), Bool.cond_false, hb, Bool.cond_false]

/-- The vectors `12, 13, 14` of scalars are the stages `14, 15, 16`, for every record, node
and family of stages. -/
theorem OperatorKernel.vecRow_twelve_add (K : OperatorKernel) (a : ℕ) (st : ℕ → ℕ → ℤ) {c : ℕ}
    (hc : c < 3) : K.vecRow a st (12 + c) = st (14 + c) := by
  interval_cases c <;> rfl

/-- **A multiple of a product of two words of a node.** Let the product of the integers `X`,
`Y` be within `D` of the product of `2^62 x` and `2^62 y`, and let the integer `k` be the
number `w ≥ 0`. Then `k X Y 2^18` over `2^142` is within `w D / 2^124` of `w x y`. For all
integers and numbers. -/
theorem abs_mul_wordProduct_div_sub_le {X Y k : ℤ} {x y w D : ℝ} (hk : (k : ℝ) = w)
    (hw : 0 ≤ w) (h : |(X : ℝ) * Y - 2 ^ 62 * x * (2 ^ 62 * y)| ≤ D) :
    |((k * (X * Y) * ((2 ^ 18 : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ 142 - w * (x * y)| ≤
      w * D / 2 ^ 124 := by
  have e : ((k * (X * Y) * ((2 ^ 18 : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ 142 - w * (x * y) =
      w * ((X : ℝ) * Y - 2 ^ 62 * x * (2 ^ 62 * y)) / 2 ^ 124 := by
    subst hk
    push_cast
    ring
  rw [e, abs_div, abs_mul, abs_of_nonneg hw, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 124)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (by positivity)

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination polarLaurent)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_le_add_of_abs_sub_le
  abs_mul_le_of_abs_le_one)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (NodeWords)

/-! ### Three packed row expressions near the rows of three tables -/

/-- **Three packed row expressions are near the Laurent rows of three tables.** Let `e k`,
`k < 3`, be row expressions over leaves and scalars indexed by naturals, and let

* every leaf `x i` be the packed row, in slots of width `W`, of integers `cl i` on `n i` slots
  (`hx`) whose nonzero entries sit on the slots of the parity `π i` (`hc`);
* the integers of the leaves over the grids `2 ^ ps i` be within `ε₁ i` of real rows `ρ i` in
  the sum of absolute values (`hρ`), with sums of absolute values at most `S i` (`hS`);
* the integer scalars `z k` over the grids `2 ^ ss k` be within `δ k` of numbers `ζ k` (`hζ`)
  and at most `Z k` in absolute value (`hZ`);
* every sum of an expression add rows of one scale and of one parity, the scale of each
  expression be `sc`, its parity `r k`, and its number of slots at most `2T + 1` (`hscaled`,
  `hscale`, `hparity`, `hpar`, `hlen`);
* the entries of `e k` at the rows `ρ` and the numbers `ζ` be `σ > 0` times the Laurent row on
  the window `T` of the table `p k` at `β` (`hexact`);
* `E` bound `RowExpr.err1 ε₁ S δ Z` of the three expressions (`hE`);
* an entry of a row be at most `2 ^ g` by the sizes (`hSx`), `2 ^ g` fit the slots when a row
  is read on `N ≥ 2T + 1` slots (`hg`, `hN`, `hfit`), and the sums of absolute values that a
  check reads on the three packed values be at most `cap` (`hcap`).

Then the three integers `RowExpr.pack W x z (e k)` are packed rows near the Laurent rows of
the tables: `VelocityRowsNear` on the window `T`, with the scale `σ 2 ^ sc`, the parities `r`,
the cap `cap` and the distance `E / σ`. Nothing is asked of the leaves beyond the hypotheses:
the statement is for every program. -/
theorem velocityRowsNear_pack {W N T sc g cap Nβ Nθ : ℕ} {n ps ss π : ℕ → ℕ} {x z : ℕ → ℤ}
    {cl : ℕ → ℕ → ℤ} {ρ : ℕ → ℕ → ℝ} {ζ ε₁ S δ Z : ℕ → ℝ} {e : ℕ → RowExpr ℕ ℕ}
    {r : Fin 3 → ℕ} {σ E β : ℝ} {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (hσ : 0 < σ)
    (hx : ∀ i, x i = zPack W (n i) (cl i))
    (hc : ∀ i, ∀ q < n i, cl i q ≠ 0 → q % 2 = π i)
    (hρ : ∀ i, ∑ q ∈ range (n i), |(cl i q : ℝ) / 2 ^ ps i - ρ i q| ≤ ε₁ i)
    (hS : ∀ i, ∑ q ∈ range (n i), |(cl i q : ℝ) / 2 ^ ps i| ≤ S i)
    (hζ : ∀ k, |(z k : ℝ) / 2 ^ ss k - ζ k| ≤ δ k) (hZ : ∀ k, |(z k : ℝ) / 2 ^ ss k| ≤ Z k)
    (hscaled : ∀ k : Fin 3, RowExpr.Scaled ps ss (e k))
    (hscale : ∀ k : Fin 3, RowExpr.scale ps ss (e k) = sc)
    (hlen : ∀ k : Fin 3, RowExpr.len n (e k) ≤ 2 * T + 1)
    (hparity : ∀ k : Fin 3, RowExpr.Parity π (e k))
    (hpar : ∀ k : Fin 3, RowExpr.par π (e k) = r k)
    (hexact : ∀ k : Fin 3, ∀ q < 2 * T + 1,
      RowExpr.coeff n ρ ζ (e k) q = σ * velocityLaurentRow p β T k q)
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S δ Z (e k) ≤ E) (hg : g + 1 < W)
    (hN : 2 * T + 1 ≤ N) (hfit : N * 2 ^ g < 2 ^ W - 1)
    (hSx : ∀ k : Fin 3, 2 ^ sc * RowExpr.size S Z (e k) ≤ (2 : ℝ) ^ g)
    (hcap : ∀ k < 3, zAbsSum W N (RowExpr.pack W x z (e k)) ≤ cap) :
    VelocityRowsNear W T (σ * 2 ^ sc) r cap (fun k ↦ RowExpr.pack W x z (e k)) p β (E / σ) := by
  intro k
  have hpack : RowExpr.pack W x z (e k) = zPack W (2 * T + 1) (RowExpr.coeff n cl z (e k)) :=
    pack_eq_zPack_of_len_le z hx (e k) (hlen k)
  have hb : ∀ q < 2 * T + 1, |RowExpr.coeff n cl z (e k) q| ≤ 2 ^ g :=
    fun q _ ↦ RowExpr.abs_coeff_le_of_size hS hZ _ (hscaled k) (by
      rw [hscale k]
      exact_mod_cast hSx k) q
  have hcap' := hcap k k.isLt
  rw [hpack] at hcap'
  refine ⟨_, hpack,
    fun q hq ↦ (RowExpr.coeff_parity_of_lt z hc (e k) (hparity k) hq).trans (hpar k),
    sum_abs_le_of_zAbsSum_zPack_le hg hN hb hfit hcap', ?_⟩
  have h := RowExpr.sum_abs_cast_coeff_div_sub_le hρ hS hζ hZ (e k) (hscaled k) (hlen k)
  rw [hscale k] at h
  have h' : ∑ q ∈ range (2 * T + 1),
      |((RowExpr.coeff n cl z (e k) q : ℤ) : ℝ) / 2 ^ sc -
        σ * velocityLaurentRow p β T k q| ≤ E := by
    refine le_trans (le_of_eq (sum_congr rfl fun q hq ↦ ?_)) (h.trans (hE k))
    rw [hexact k q (mem_range.mp hq)]
  exact sum_abs_scaledRow_sub_le hσ h'

/-- `RowKernel.residualRowsNear_of_leaves`, the statement for the three rows of the residual
program, is `velocityRowsNear_pack` at the 27 leaves, the five scalars and the three
expressions `velExprOf` of that program. -/
example : type_of% @RowKernel.residualRowsNear_of_leaves := by
  intro K M L N Kp Nβ Nθ hL hK B A lam β hs h₁ h₂ a j cl hx hc ε₁ S δ Z hρ hS hζ hZ E hE g hg
    hfit hSx hcheck
  subst hK
  have hn : 2 * (2 * L + 2 * K.base.K + 1) + 1 = K.base.nX := by
    have e' : K.base.nX = 4 * (K.base.L + K.base.K) + 3 := rfl
    rw [e', hL]
    omega
  exact velocityRowsNear_pack (e := velExprOf K.base.K) (pow_pos hs 2) hx hc hρ hS hζ hZ
    (fun k ↦ scaled_velExprOf K.base.K k) (fun k ↦ scale_velExprOf K.base.K k)
    (fun k ↦ len_velExprOf_le L K.base.K k) (fun k ↦ parity_velExprOf K.base.K k)
    (fun k ↦ par_velExprOf K.base.K k)
    (fun k q hq ↦ coeff_velExprOf_residualLeaves B A h₁ h₂ lam β k hq) hE hg hn.le hfit hSx
    (fun k hk ↦ (K.sizeGuards_spec hcheck).2 k hk)

/-! ### The tables of the 32 leaves and of the nine scalars -/

/-- Below the leaf `27` the grids of the 32 leaves are those of the residual program. -/
theorem solveLeafScale_of_lt {i : ℕ} (hi : i < 27) : solveLeafScale i = opLeafScale i := by
  interval_cases i <;> rfl

/-- The three derivative leaves `27, 28, 29` are on the grid `2^-80`. -/
theorem solveLeafScale_deriv {c : ℕ} (hc : c < 3) : solveLeafScale (27 + c) = 80 := by
  interval_cases c <;> rfl

/-- The two mass leaves `30, 31` are on the grid `2^-222`. -/
theorem solveLeafScale_mass {c : ℕ} (hc : c < 2) : solveLeafScale (30 + c) = 222 := by
  interval_cases c <;> rfl

/-- The grids of the first five of the nine scalars are those of the residual program. -/
theorem solveScalarScale_of_lt {k : ℕ} (hk : k < 5) : solveScalarScale k = opScalarScale k := by
  interval_cases k <;> rfl

/-- Below the leaf `27` the parities of the 32 leaves are those of the residual program. -/
theorem solveLeafParity_of_lt {i : ℕ} (hi : i < 27) :
    solveLeafParity i = residualLeafParity i := by
  interval_cases i <;> rfl

/-- A derivative leaf `27 + c` has the parity of the stored rows of the family of the
component `c`. -/
theorem fieldFamilyParity_velocityFamily_deriv :
    ∀ c < 3, fieldFamilyParity (velocityFamily c) = solveLeafParity (27 + c) := by
  decide

/-- A mass leaf `30 + c` has the parity of the stored rows of the family of the component
`c`. -/
theorem fieldFamilyParity_velocityFamily_mass :
    ∀ c < 2, fieldFamilyParity (velocityFamily c) = solveLeafParity (30 + c) := by
  decide

/-- The first five of the nine exact scalars are those of the residual program, at every
scale and every `β`. -/
theorem solveScalars_of_lt (s β : ℝ) {k : ℕ} (hk : k < 5) :
    solveScalars s β k = opScalars s β k := by
  interval_cases k <;> rfl

/-- The distances of the nine scalars from the exact scalars at the scale `22`: those of the
residual program for the first five; `969 / 2^62` for `22² sin β cos β` and `22² sin² β`,
`485 / 2^62` for their halves. Zero past the ninth. -/
def solveScalarErr (k : ℕ) : ℝ :=
  match k with
  | 5 => 969 / 2 ^ 62
  | 6 => 969 / 2 ^ 62
  | 7 => 485 / 2 ^ 62
  | 8 => 485 / 2 ^ 62
  | k => opScalarErr k

/-- Bounds of the absolute values of the nine scalars over their grids, at the scale `22`:
those of the residual program for the first five; the exact sizes `484`, `484`, `242`, `242`
and the distances `solveScalarErr` for the other four. Zero past the ninth. -/
def solveScalarSize (k : ℕ) : ℝ :=
  match k with
  | 5 => 484 + 969 / 2 ^ 62
  | 6 => 484 + 969 / 2 ^ 62
  | 7 => 242 + 485 / 2 ^ 62
  | 8 => 242 + 485 / 2 ^ 62
  | k => opScalarSize k

/-- The distances of the first five scalars are those of the residual program. -/
theorem solveScalarErr_of_lt {k : ℕ} (hk : k < 5) : solveScalarErr k = opScalarErr k := by
  interval_cases k <;> rfl

/-- The sizes of the first five scalars are those of the residual program. -/
theorem solveScalarSize_of_lt {k : ℕ} (hk : k < 5) : solveScalarSize k = opScalarSize k := by
  interval_cases k <;> rfl

/-! ### The three families of expressions -/

/-- Rows of zeros have the shapes of the 32 leaves, for all sizes. -/
theorem solveLeafShapes_zero (L K : ℕ) : SolveLeafShapes L K (fun _ _ ↦ 0) := by
  intro i _
  cases solveLeafIsCos i
  · intro q _
    exact neg_zero.symm
  · intro q _
    rfl

/-- **The facts about a family of three row expressions** over the 32 leaves and the nine
scalars that the soundness of its rows uses, for a field with `L` and a profile with `K`
angular columns: the expression `e k` of each component `k < 3` adds rows of one scale and of
one parity in every sum, has the scale `222` and the parity `residualSlotParity k`, and has at
most `2 (2L + 2K + 1) + 1` slots. -/
structure SolveRowExprs (L K : ℕ) (e : ℕ → RowExpr ℕ ℕ) : Prop where
  /-- Every sum of an expression adds rows of the same scale. -/
  scaled : ∀ k : Fin 3, RowExpr.Scaled solveLeafScale solveScalarScale (e k)
  /-- The scale of an expression is `222`. -/
  scale_eq : ∀ k : Fin 3, RowExpr.scale solveLeafScale solveScalarScale (e k) = 222
  /-- An expression has at most `2 (2L + 2K + 1) + 1` slots. -/
  len_le : ∀ k : Fin 3, RowExpr.len (opLeafLen L K) (e k) ≤ 2 * (2 * L + 2 * K + 1) + 1
  /-- Every sum of an expression adds rows of the same parity. -/
  parity : ∀ k : Fin 3, RowExpr.Parity solveLeafParity (e k)
  /-- The parity of the expression of the component `k` is `residualSlotParity k`. -/
  par_eq : ∀ k : Fin 3, RowExpr.par solveLeafParity (e k) = residualSlotParity k

/-- **The expressions of the adjoint residual** have the record `SolveRowExprs`, for all
sizes: scales and parities are closed computations on the tables of the 32 leaves and of the
nine scalars, and the number of slots is that of a series on the window `2L + 2K + 1`. -/
theorem solveRowExprs_adjointExprOf (L K : ℕ) : SolveRowExprs L K (adjointExprOf K) where
  scaled k := by
    fin_cases k
    · change RowExpr.Scaled solveLeafScale solveScalarScale (adjointExpr0 K)
      simp only [adjointExpr0, prodE, widenE, RowExpr.Scaled, RowExpr.scale]
      decide
    · change RowExpr.Scaled solveLeafScale solveScalarScale (adjointExpr1 K)
      simp only [adjointExpr1, prodE, prodCosE, widenE, RowExpr.Scaled, RowExpr.scale]
      decide
    · change RowExpr.Scaled solveLeafScale solveScalarScale (adjointExpr2 K)
      simp only [adjointExpr2, prodE, prodCosE, widenE, RowExpr.Scaled, RowExpr.scale]
      decide
  scale_eq k := by fin_cases k <;> rfl
  len_le k := ((solveLeafShapes_zero L K).isSeries_adjointExprOf k).len_le
  parity k := by
    fin_cases k
    · change RowExpr.Parity solveLeafParity (adjointExpr0 K)
      simp only [adjointExpr0, prodE, widenE, RowExpr.Parity, RowExpr.par,
        add_two_mul_add_one_mod_two]
      decide
    · change RowExpr.Parity solveLeafParity (adjointExpr1 K)
      simp only [adjointExpr1, prodE, prodCosE, widenE, RowExpr.Parity, RowExpr.par,
        add_two_mul_add_one_mod_two]
      decide
    · change RowExpr.Parity solveLeafParity (adjointExpr2 K)
      simp only [adjointExpr2, prodE, prodCosE, widenE, RowExpr.Parity, RowExpr.par,
        add_two_mul_add_one_mod_two]
      decide
  par_eq k := by
    fin_cases k
    · change (1 + (2 * K + 1)) % 2 = 0
      omega
    · change (1 + (2 * K + 1)) % 2 = 0
      omega
    · change (0 + (2 * K + 1)) % 2 = 1
      omega

/-- **The expressions of the Stokes residual** have the record `SolveRowExprs`, for all
sizes. -/
theorem solveRowExprs_stokesExprOf (L K : ℕ) : SolveRowExprs L K (stokesExprOf K) where
  scaled k := by
    fin_cases k <;> simp only [stokesExprOf, widenE, RowExpr.Scaled, RowExpr.scale] <;> decide
  scale_eq k := by fin_cases k <;> rfl
  len_le k := ((solveLeafShapes_zero L K).isSeries_stokesExprOf k).len_le
  parity k := by
    fin_cases k <;>
      simp only [stokesExprOf, widenE, RowExpr.Parity, RowExpr.par,
        add_two_mul_add_one_mod_two] <;>
      decide
  par_eq k := by
    fin_cases k
    · change (1 + (2 * K + 1)) % 2 = 0
      omega
    · change (1 + (2 * K + 1)) % 2 = 0
      omega
    · change (0 + (2 * K + 1)) % 2 = 1
      omega

/-- **The expressions of the Laplacian** have the record `SolveRowExprs`, for all sizes: an
expression of the Laplacian is the expression of the Stokes residual without its second term,
so its facts are those of the other three terms. -/
theorem solveRowExprs_laplaceExprOf (L K : ℕ) : SolveRowExprs L K (laplaceExprOf K) where
  scaled k := by
    obtain ⟨⟨⟨hA, -, -⟩, hD, hAD⟩, hD', hAD'⟩ := (solveRowExprs_stokesExprOf L K).scaled k
    exact ⟨⟨hA, hD, hAD⟩, hD', hAD'⟩
  scale_eq k := (solveRowExprs_stokesExprOf L K).scale_eq k
  len_le k := ((solveLeafShapes_zero L K).isSeries_laplaceExprOf k).len_le
  parity k := by
    obtain ⟨⟨⟨hA, -, -⟩, hD, hAD⟩, hD', hAD'⟩ := (solveRowExprs_stokesExprOf L K).parity k
    exact ⟨⟨hA, hD, hAD⟩, hD', hAD'⟩
  par_eq k := (solveRowExprs_stokesExprOf L K).par_eq k

/-- **The error bound of an expression of the Laplacian is at most that of the expression of
the Stokes residual**, for all `K`, `k` and all distances `ε₁`, `δ` and sizes `S`, `Z` that are
not negative at the leaf `24 + k` and at the scalar `2`. The expression of the Laplacian is the
expression of the Stokes residual without the term `.smul 2 (widenE K (24 + k))`,
`RowExpr.err1` adds over a sum, and the bound of that term is
`Z 2 * ε₁ (24 + k) + δ 2 * (S (24 + k) + ε₁ (24 + k))`. -/
theorem err1_laplaceExprOf_le_err1_stokesExprOf {ε₁ S δ Z : ℕ → ℝ} (K k : ℕ)
    (hε : 0 ≤ ε₁ (24 + k)) (hS : 0 ≤ S (24 + k)) (hδ : 0 ≤ δ 2) (hZ : 0 ≤ Z 2) :
    RowExpr.err1 ε₁ S δ Z (laplaceExprOf K k) ≤ RowExpr.err1 ε₁ S δ Z (stokesExprOf K k) := by
  simp only [laplaceExprOf, stokesExprOf, widenE, RowExpr.err1, RowExpr.size, Nat.add_eq]
  linarith [mul_nonneg hZ hε, mul_nonneg hδ (add_nonneg hS hε)]

/-- **The size bound of an expression of the Laplacian is at most that of the expression of
the Stokes residual**, for all `K`, `k` and all sizes `S`, `Z` that are not negative at the
leaf `24 + k` and at the scalar `2`: `RowExpr.size` adds over a sum, and the bound of the term
that the Laplacian does not have is `Z 2 * S (24 + k)`. -/
theorem size_laplaceExprOf_le_size_stokesExprOf {S Z : ℕ → ℝ} (K k : ℕ)
    (hS : 0 ≤ S (24 + k)) (hZ : 0 ≤ Z 2) :
    RowExpr.size S Z (laplaceExprOf K k) ≤ RowExpr.size S Z (stokesExprOf K k) := by
  simp only [laplaceExprOf, stokesExprOf, widenE, RowExpr.size, Nat.add_eq]
  linarith [mul_nonneg hZ hS]

/-! ### The exact leaves in the form of the program -/

section ExactLeaves

variable {M L N Kp : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N Kp)

/-- **The polar derivative row in the form of the program** (the leaf `28`): the combination
of the stages `4 μ_l G_l` with the polar rows over `4 μ_l`, for the derivatives `G_l` in `β`
of the polar first-stage values. -/
theorem fieldDerivRow_one_eq_scaled (β : ℝ) :
    fieldDerivRow B 1 β =
      rowCombination (fun l ↦ 4 * angularEigenvalue l * stageValue B 1 .deriv l β)
        (fun l ↦ (1 / (4 * angularEigenvalue l)) • polarLaurent L l) :=
  rowCombination_rescale (fun l ↦ four_mul_angularEigenvalue_ne_zero l) _ _

/-- **A derivative row is the series of an exact stage.** For every stored odd field, every
`λ` and `β` and every component `c < 3`: the row of the derivative in `β` of the velocity
table of the component is the combination of the exact stage `3 + c` with the exact rows of
the family `velocityFamily c`. The stage does not depend on `λ`. -/
theorem fieldDerivRow_eq_rowCombination_stageReals (lam β : ℝ) {c : ℕ} (hc : c < 3) :
    fieldDerivRow B c β =
      rowCombination (stageReals B lam β (3 + c)) (familyLaurent L (velocityFamily c)) := by
  interval_cases c
  · rfl
  · exact fieldDerivRow_one_eq_scaled B β
  · rfl

/-- **The eigenvalue term of a component is the series of an exact stage.** For a stored odd
field of the scale `22`, every `λ` and `β` and every component `c < 3`: `B.scale ^ 2 λ` times
the row of the weighted velocity of the component is the combination of the exact stage
`14 + c`, which is `484 λ sin β` times the stage of the quotient by `cos β`, with the exact
rows of the family `velocityFamily c`. -/
theorem sq_smul_smul_massRow_eq_rowCombination (hB : B.scale = 22) (lam β : ℝ) {c : ℕ}
    (hc : c < 3) :
    B.scale ^ 2 • (lam • massRow B c β) =
      rowCombination (stageReals B lam β (14 + c)) (familyLaurent L (velocityFamily c)) := by
  have e : B.scale ^ 2 • (lam • massRow B c β) =
      rowCombination (fun l ↦ 484 * lam * Real.sin β * sourceStage B c .divCos β l)
        (familyLaurent L (velocityFamily c)) := by
    rw [massRow_eq_rowCombination_sourceStage B β hc, smul_smul,
      smul_rowCombination (B.scale ^ 2 * lam), hB]
    exact rowCombination_congr_left (fun l ↦ by ring) _
  refine e.trans ?_
  interval_cases c <;> rfl

/-- The exact leaves `27, 28, 29` are the rows of the derivatives in `β` of the three
velocity tables. -/
theorem solveLeaves_deriv (lam β : ℝ) {c : ℕ} (hc : c < 3) :
    solveLeaves B A lam β (27 + c) = fieldDerivRow B c β := by
  interval_cases c <;> rfl

/-- The exact leaves `30, 31` are `B.scale ^ 2 λ` times the rows of the weighted velocity of
the radial and of the polar component. -/
theorem solveLeaves_mass (lam β : ℝ) {c : ℕ} (hc : c < 2) :
    solveLeaves B A lam β (30 + c) = B.scale ^ 2 • (lam • massRow B c β) := by
  interval_cases c <;> rfl

end ExactLeaves

/-! ### The bounds of the distances of the 32 leaves -/

/-- **The bound of the distance of the leaf `i` of the 32 leaves** from the exact leaf over
its grid, in the sum of absolute values, from the numbers `E s`, `Ξ s` of the first stages on
the grid `2^-m` and the numbers of the stored rows:

* `i ≤ 26`: the bound `leafErr` of the residual program;
* `i = 27 + c`, `c < 3`: the bound `seriesBound` of the series of the stage `3 + c` on the
  family of the component `c`, plus `(4L + 1) / 2 ^ 81`, the rounding;
* `i = 30 + c`, `c < 2`: the bound of the series of the stage `14 + c` on the family of the
  component `c`;
* `0` from the 32nd on. -/
def solveLeafErr (m L K : ℕ) (E Ξ : ℕ → ℝ) (A₁ : ℕ → ℤ) (η : ℕ → ℝ) (P₁ : ℕ → ℤ)
    (ηP : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ 26 then leafErr m L K E Ξ A₁ η P₁ ηP i
  else if i ≤ 29 then
    seriesBound (E (3 + (i - 27))) (Ξ (3 + (i - 27))) (A₁ (velocityFamily (i - 27)))
        (4 * L + 1) (η (velocityFamily (i - 27))) + ((4 * L + 1 : ℕ) : ℝ) / 2 ^ (80 + 1)
  else if i ≤ 31 then
    seriesBound (E (14 + (i - 30))) (Ξ (14 + (i - 30))) (A₁ (velocityFamily (i - 30)))
      (4 * L + 1) (η (velocityFamily (i - 30)))
  else 0

section SolveLeafErr

variable {m L K : ℕ} {E Ξ : ℕ → ℝ} {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} {i c : ℕ}

/-- The bound of a leaf `i ≤ 26` is that of the residual program. -/
theorem solveLeafErr_of_le (h : i ≤ 26) :
    solveLeafErr m L K E Ξ A₁ η P₁ ηP i = leafErr m L K E Ξ A₁ η P₁ ηP i := by
  unfold solveLeafErr
  rw [ite_eq_left h]

/-- The bound of a derivative leaf: the bound of its series and the rounding. -/
theorem solveLeafErr_deriv (hc : c < 3) :
    solveLeafErr m L K E Ξ A₁ η P₁ ηP (27 + c) =
      seriesBound (E (3 + c)) (Ξ (3 + c)) (A₁ (velocityFamily c)) (4 * L + 1)
        (η (velocityFamily c)) + ((4 * L + 1 : ℕ) : ℝ) / 2 ^ (80 + 1) := by
  unfold solveLeafErr
  rw [ite_eq_right (show ¬27 + c ≤ 26 by omega), ite_eq_left (show 27 + c ≤ 29 by omega),
    Nat.add_sub_cancel_left]

/-- The bound of a mass leaf: the bound of its series. -/
theorem solveLeafErr_mass (hc : c < 2) :
    solveLeafErr m L K E Ξ A₁ η P₁ ηP (30 + c) =
      seriesBound (E (14 + c)) (Ξ (14 + c)) (A₁ (velocityFamily c)) (4 * L + 1)
        (η (velocityFamily c)) := by
  unfold solveLeafErr
  rw [ite_eq_right (show ¬30 + c ≤ 26 by omega), ite_eq_right (show ¬30 + c ≤ 29 by omega),
    ite_eq_left (show 30 + c ≤ 31 by omega), Nat.add_sub_cancel_left]

/-- The bound of a leaf index from `32` on is `0`. -/
theorem solveLeafErr_of_ge (h : 32 ≤ i) : solveLeafErr m L K E Ξ A₁ η P₁ ηP i = 0 := by
  unfold solveLeafErr
  rw [ite_eq_right (show ¬i ≤ 26 by omega), ite_eq_right (show ¬i ≤ 29 by omega),
    ite_eq_right (show ¬i ≤ 31 by omega)]

end SolveLeafErr

/-! ### The four ranges of a leaf index -/

/-- **The four ranges of a leaf index of the solve**: every natural number `i` is at most `26`
(a leaf of the residual program), or `27 + c` with `c < 3` (a derivative leaf), or `30 + c`
with `c < 2` (a mass leaf), or at least `32` (no leaf). The definitions `solveLeaf`,
`solveLeafRow`, `solveLeafCap` and `solveLeafErr` branch on these ranges, and six proofs about
the 32 leaves split by them, each with
`obtain h26 | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | h32 := solveLeaf_cases i`. -/
theorem solveLeaf_cases (i : ℕ) :
    i ≤ 26 ∨ (∃ c < 3, i = 27 + c) ∨ (∃ c < 2, i = 30 + c) ∨ 32 ≤ i := by
  by_cases h26 : i ≤ 26
  · exact Or.inl h26
  by_cases h29 : i ≤ 29
  · exact Or.inr (Or.inl ⟨i - 27, by omega, by omega⟩)
  by_cases h31 : i ≤ 31
  · exact Or.inr (Or.inr (Or.inl ⟨i - 30, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

namespace RowKernel

variable (K : RowKernel)

/-! ### What the checks of a node say -/

/-- The caps of the 32 leaves of a field at a node, index by index: the 27 leaves of the
residual program, the three derivative leaves and the two mass leaves. -/
theorem solveLeafCaps_spec {capD capM a j : ℕ} (h : K.solveLeafCaps capD capM a j = true) :
    (∀ i < 27, zAbsSum K.base.W K.base.nX (K.leaf a j i) ≤ K.base.cap i) ∧
      (∀ c < 3, zAbsSum K.base.W K.base.nX (K.derivLeaf a j c) ≤ capD) ∧
      ∀ c < 2, zAbsSum K.base.W K.base.nX (K.massLeaf a j c) ≤ capM := by
  unfold solveLeafCaps at h
  have h' := Bool.and_eq_true_iff.mp h
  have h'' := Bool.and_eq_true_iff.mp h'.1
  exact ⟨fun i hi ↦ Nat.le_of_ble_eq_true (natAll_spec h''.1 hi),
    fun c hc ↦ Nat.le_of_ble_eq_true (natAll_spec h''.2 hc),
    fun c hc ↦ Nat.le_of_ble_eq_true (natAll_spec h'.2 hc)⟩

/-- A passed check of the leaves of a node: the guards of the scalars, and the caps of the 32
leaves of every field. -/
theorem solveLeafCheck_spec {capD capM a : ℕ} (h : K.solveLeafCheck capD capM a = true) :
    K.scalarGuards a = true ∧ ∀ j < K.base.F, K.solveLeafCaps capD capM a j = true := by
  unfold solveLeafCheck at h
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨h'.1, fun j hj ↦ natAll_spec h'.2 hj⟩

/-- The guards of the three derivative stages `3, 4, 5` at a node, index by index. -/
theorem derivGuards_spec {gD a : ℕ} (h : K.derivGuards gD a = true) :
    ∀ c < 3, zGuard K.base.w K.base.nF gD ((K.stageList a).getD (3 + c) 0) = true := by
  unfold derivGuards at h
  exact fun c hc ↦ natAll_spec h hc

/-- **The entries of a derivative stage are bounded by its guard.** If the stage `3 + c`,
`c < 3`, of a node is the packed row of integers `y` that fit the slots, and the node passes
`derivGuards` at the width `gD`, every entry of `y` below `K.base.nF` is at most
`2 ^ (gD - 1)` in absolute value. -/
theorem abs_derivStage_entry_le {gD a c : ℕ} {y : ℕ → ℤ} (hc : c < 3)
    (hy : (K.stageList a).getD (3 + c) 0 = zPack K.base.w K.base.nF y)
    (hfits : ZFits K.base.w K.base.nF y) (hG : K.derivGuards gD a = true) {q : ℕ}
    (hq : q < K.base.nF) : |y q| ≤ 2 ^ (gD - 1) := by
  have h := K.derivGuards_spec hG c hc
  rw [hy] at h
  exact abs_le_of_zGuard hfits h hq

/-! ### The 32 leaves and the nine scalars, as the program forms them -/

/-- The first five of the nine scalars are those of the residual program. -/
theorem solveScal_of_lt (a : ℕ) {k : ℕ} (hk : k < 5) : K.solveScal a k = K.base.scal a k := by
  interval_cases k <;> rfl

/-- The leaves `i ≤ 26` are the leaves of the residual program. -/
theorem solveLeaf_of_le (a j : ℕ) {i : ℕ} (h : i ≤ 26) : K.solveLeaf a j i = K.leaf a j i := by
  rw [solveLeaf, Nat.ble_eq_true_of_le h, Bool.cond_true]

/-- The leaves `27, 28, 29` are the derivative leaves. -/
theorem solveLeaf_deriv (a j : ℕ) {c : ℕ} (hc : c < 3) :
    K.solveLeaf a j (27 + c) = K.derivLeaf a j c := by
  rw [solveLeaf, natBle_false (show ¬27 + c ≤ 26 by omega), Bool.cond_false,
    Nat.ble_eq_true_of_le (show 27 + c ≤ 29 by omega), Bool.cond_true]
  exact congrArg (K.derivLeaf a j) (Nat.add_sub_cancel_left 27 c)

/-- The leaves `30, 31` are the mass leaves. -/
theorem solveLeaf_mass (a j : ℕ) {c : ℕ} (hc : c < 2) :
    K.solveLeaf a j (30 + c) = K.massLeaf a j c := by
  rw [solveLeaf, natBle_false (show ¬30 + c ≤ 26 by omega), Bool.cond_false,
    natBle_false (show ¬30 + c ≤ 29 by omega), Bool.cond_false,
    Nat.ble_eq_true_of_le (show 30 + c ≤ 31 by omega), Bool.cond_true]
  exact congrArg (K.massLeaf a j) (Nat.add_sub_cancel_left 30 c)

/-- The leaves from the 32nd on are zero. -/
theorem solveLeaf_of_ge (a j : ℕ) {i : ℕ} (h : 32 ≤ i) : K.solveLeaf a j i = 0 := by
  rw [solveLeaf, natBle_false (show ¬i ≤ 26 by omega), Bool.cond_false,
    natBle_false (show ¬i ≤ 29 by omega), Bool.cond_false,
    natBle_false (show ¬i ≤ 31 by omega), Bool.cond_false]

/-! ### The five new leaves as packed rows -/

/-- **A derivative leaf is the packed row of `weightedVelocityEntry`.** For a record with the
sizes `LeafSlots` at bounds `2 ^ gS`, `2 ^ gΛ`, a field `j < F`, a node `a` and a component
`c`: if the stage `3 + c` of the node is the packed row of integers `y` that fit the slots of
the fields, with entries at most `2 ^ gS` on the columns of the field `j`, then
`K.derivLeaf a j c` is the packed row, in the slots of the rows, of the series of `y` on the
stored rows of the family `velocityFamily c`, rounded by `r₂` bits. The case of
`leafU_series_velocityFamily_eq_zPack` (`Exact/OddPrograms/VelocityRowSound.lean`) at the
stage `3 + c` of the node. -/
theorem derivLeaf_eq_zPack {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP) {a j : ℕ}
    (c : ℕ) {y : ℕ → ℤ} (hj : j < K.base.F)
    (hy : (K.stageList a).getD (3 + c) 0 = zPack K.base.w K.base.nF y)
    (hfits : ZFits K.base.w K.base.nF y)
    (hb : ∀ l < K.base.L, |y (K.base.L * j + l)| ≤ 2 ^ gS) :
    K.derivLeaf a j c = zPack K.base.W K.base.nA (K.weightedVelocityEntry y j c) :=
  K.leafU_series_velocityFamily_eq_zPack h c hj hy hfits hb

/-- **A mass leaf is the packed row of a series moved up.** For a record with the sizes
`LeafSlots` at bounds `2 ^ gS`, `2 ^ gΛ`, a field `j < F`, a node `a` and a component `c`: if
the vector `12 + c` of the scalars of the node is the packed row of integers `y` that fit the
slots of the fields, with entries at most `2 ^ gS` on the columns of the field `j`, then
`K.massLeaf a j c` is the packed row, in the slots of the rows, of `2 ^ 62` times the series
of `y` on the stored rows of the family `velocityFamily c`. This is the statement of the even
program for a leaf moved up, at this vector and this family; the leaf `26` is the case of the
vector `14` and the family `6`. -/
theorem massLeaf_eq_zPack {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP) {a j : ℕ}
    (c : ℕ) {y : ℕ → ℤ} (hj : j < K.base.F)
    (hy : (K.scalars a).getD (12 + c) 0 = zPack K.base.w K.base.nF y)
    (hfits : ZFits K.base.w K.base.nF y)
    (hb : ∀ l < K.base.L, |y (K.base.L * j + l)| ≤ 2 ^ gS) :
    K.massLeaf a j c =
      zPack K.base.W K.base.nA fun k ↦ 2 ^ 62 * K.base.fieldSum y (velocityFamily c) j k := by
  have hW₂ : 0 < K.base.W₂ := by
    have := h.round
    omega
  have hL0 : (0 : ℤ) ≤ (K.base.L : ℤ) * (2 ^ gS * 2 ^ gΛ) := by positivity
  have hr0 : (0 : ℤ) ≤ 2 ^ (K.base.r₂ - 1) := by positivity
  have hsize := h.size
  have e : K.massLeaf a j c = K.base.leafF K.base.nA
      (K.base.series (velocityFamily c) ((K.scalars a).getD (12 + c) 0) j) := rfl
  rw [e, hy]
  exact K.base.leafF_seriesOf_zPack h.w_pos hW₂ h.wide h.spreadA hfits hj
    (h.rows _ (velocityFamily_lt c)) hb (h.entries _ (velocityFamily_lt c)) h.fit
    (by linarith)

/-! ### The integer entries of the 32 leaves -/

/-- **The integer entries of the leaf `i` of the 32 leaves of the field `j`**, from the
entries `x v` of the 23 vectors of scalars and the entries `d c` of the three derivative
stages:

* `i ≤ 26`: the entries `leafRow x j i` of the residual program;
* `i = 27 + c`, `c < 3`: the series of `d c` on the family of the component `c`, rounded by
  `r₂` bits;
* `i = 30 + c`, `c < 2`: `2 ^ 62` times the series of the vector `12 + c` on the family of the
  component `c`;
* zero from the 32nd on. -/
def solveLeafRow (x d : ℕ → ℕ → ℤ) (j i k : ℕ) : ℤ :=
  if i ≤ 26 then K.leafRow x j i k
  else if i ≤ 29 then K.weightedVelocityEntry (d (i - 27)) j (i - 27) k
  else if i ≤ 31 then
    2 ^ 62 * K.base.fieldSum (x (12 + (i - 30))) (velocityFamily (i - 30)) j k
  else 0

/-- The entries of a leaf `i ≤ 26` are those of the residual program. -/
theorem solveLeafRow_of_le (x d : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h : i ≤ 26) :
    K.solveLeafRow x d j i = K.leafRow x j i := by
  funext k
  unfold solveLeafRow
  rw [ite_eq_left h]

/-- The entries of a derivative leaf: its series, rounded by `r₂` bits. -/
theorem solveLeafRow_deriv (x d : ℕ → ℕ → ℤ) (j c : ℕ) (hc : c < 3) :
    K.solveLeafRow x d j (27 + c) = K.weightedVelocityEntry (d c) j c := by
  funext k
  unfold solveLeafRow
  rw [ite_eq_right (show ¬27 + c ≤ 26 by omega), ite_eq_left (show 27 + c ≤ 29 by omega),
    Nat.add_sub_cancel_left]

/-- The entries of a mass leaf: `2 ^ 62` times its series. -/
theorem solveLeafRow_mass (x d : ℕ → ℕ → ℤ) (j c : ℕ) (hc : c < 2) :
    K.solveLeafRow x d j (30 + c) =
      fun k ↦ 2 ^ 62 * K.base.fieldSum (x (12 + c)) (velocityFamily c) j k := by
  funext k
  unfold solveLeafRow
  rw [ite_eq_right (show ¬30 + c ≤ 26 by omega), ite_eq_right (show ¬30 + c ≤ 29 by omega),
    ite_eq_left (show 30 + c ≤ 31 by omega), Nat.add_sub_cancel_left]

/-- The entries of a leaf index from `32` on are zero. -/
theorem solveLeafRow_of_ge (x d : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h : 32 ≤ i) :
    K.solveLeafRow x d j i = fun _ ↦ 0 := by
  funext k
  unfold solveLeafRow
  rw [ite_eq_right (show ¬i ≤ 26 by omega), ite_eq_right (show ¬i ≤ 29 by omega),
    ite_eq_right (show ¬i ≤ 31 by omega)]

/-! ### The 32 leaves as packed rows, and their parities -/

/-- **The 32 leaves of a field at a node are the packed rows of `solveLeafRow`.** For a record
with the sizes `LeafSlots`, a field `j < F` and a node `a`: let the vectors of scalars of the
node be the packed rows of integers `x v` with the fits and the bounds of
`RowKernel.leaf_eq_zPack` (`hF`, `hP`, `hbF`, `hbP`), and let the three derivative stages
`3 + c` be the packed rows of integers `d c` that fit the slots of the fields (`hD`), with
entries at most `2 ^ gS` on the columns of the field `j` (`hbD`). Then every leaf `i` is the
packed row, in the slots of the rows, of the integers `solveLeafRow x d j i` on
`opLeafLen L K i` slots. This is the hypothesis `hx` of `velocityRowsNear_pack` for the rows
of this program. -/
theorem solveLeaf_eq_zPack {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP) {a j : ℕ}
    {x d : ℕ → ℕ → ℤ} (hj : j < K.base.F)
    (hF : ∀ v < 17, (K.scalars a).getD v 0 = zPack K.base.w K.base.nF (x v) ∧
      ZFits K.base.w K.base.nF (x v))
    (hP : ∀ v, 17 ≤ v → v < 23 → (K.scalars a).getD v 0 = zPack K.base.v K.base.K (x v) ∧
      ZFits K.base.v K.base.K (x v))
    (hbF : ∀ v < 17, ∀ l < K.base.L, |x v (K.base.L * j + l)| ≤ 2 ^ gS)
    (hbP : ∀ v, 17 ≤ v → v < 23 → ∀ l < K.base.K, |x v l| ≤ 2 ^ gP)
    (hD : ∀ c < 3, (K.stageList a).getD (3 + c) 0 = zPack K.base.w K.base.nF (d c) ∧
      ZFits K.base.w K.base.nF (d c))
    (hbD : ∀ c < 3, ∀ l < K.base.L, |d c (K.base.L * j + l)| ≤ 2 ^ gS) (i : ℕ) :
    K.solveLeaf a j i =
      zPack K.base.W (opLeafLen K.base.L K.base.K i) (K.solveLeafRow x d j i) := by
  obtain h26 | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | h32 := solveLeaf_cases i
  · rw [K.solveLeaf_of_le a j h26, K.solveLeafRow_of_le x d j h26]
    exact K.leaf_eq_zPack h hj hF hP hbF hbP i
  · rw [K.solveLeaf_deriv a j hc, K.solveLeafRow_deriv x d j c hc,
      opLeafLen_of_ge (show 24 ≤ 27 + c by omega)]
    exact K.derivLeaf_eq_zPack h c hj (hD c hc).1 (hD c hc).2 (hbD c hc)
  · have hv : 12 + c < 17 := by omega
    rw [K.solveLeaf_mass a j hc, K.solveLeafRow_mass x d j c hc,
      opLeafLen_of_ge (show 24 ≤ 30 + c by omega)]
    exact K.massLeaf_eq_zPack h c hj (hF _ hv).1 (hF _ hv).2 (hbF _ hv)
  · rw [K.solveLeaf_of_ge a j h32, K.solveLeafRow_of_ge x d j h32, zPack_zero]

/-- **A nonzero entry of a leaf of the 32 leaves sits on a slot of the parity of the leaf.**
For a record with `r₂ ≥ 1` whose stored rows of the fields and of the profile have nonzero
entries only on the slots of the parities `fieldFamilyParity` and `profileFamilyParity`, all
integer vectors `x` and stages `d`, every field `j`, every leaf `i` and every slot `q` below
the length of the leaf: if the entry `q` of `solveLeafRow x d j i` is not zero, then `q` has
the parity `solveLeafParity i`. -/
theorem solveLeafRow_parity (hr : 1 ≤ K.base.r₂)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    (hplam : ∀ f < 7, ∀ l < K.base.K, ∀ k < K.base.nP,
      signedSlot K.base.W₂ k (K.base.plam f l) ≠ 0 → k % 2 = profileFamilyParity f)
    (x d : ℕ → ℕ → ℤ) (j : ℕ) {i q : ℕ} (hq : q < opLeafLen K.base.L K.base.K i)
    (h : K.solveLeafRow x d j i q ≠ 0) : q % 2 = solveLeafParity i := by
  obtain h26 | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | h32 := solveLeaf_cases i
  · rw [K.solveLeafRow_of_le x d j h26] at h
    rw [solveLeafParity_of_lt (show i < 27 by omega)]
    exact K.leafRow_parity hr hlam hplam x j hq h
  · rw [K.solveLeafRow_deriv x d j c hc] at h
    rw [opLeafLen_of_ge (show 24 ≤ 27 + c by omega)] at hq
    exact (K.weightedVelocityEntry_parity hr hlam (d c) j c hq h).trans
      (fieldFamilyParity_velocityFamily_deriv c hc)
  · rw [K.solveLeafRow_mass x d j c hc] at h
    rw [opLeafLen_of_ge (show 24 ≤ 30 + c by omega)] at hq
    have hpar : q % 2 = fieldFamilyParity (velocityFamily c) :=
      parity_of_mul_sum_mul_ne_zero
        (fun l hl hne ↦ hlam _ (velocityFamily_lt c) l hl q hq hne) h
    exact hpar.trans (fieldFamilyParity_velocityFamily_mass c hc)
  · rw [K.solveLeafRow_of_ge x d j h32] at h
    exact absurd rfl h

/-! ### The sizes of the 32 leaves -/

/-- The caps of the 32 leaves that `solveLeafCaps capD capM` tests: the caps of the record
for the 27 leaves of the residual program, `capD` for the three derivative leaves, `capM` for
the two mass leaves. Zero from the 32nd on. -/
def solveLeafCap (capD capM i : ℕ) : ℕ :=
  if i ≤ 26 then K.base.cap i else if i ≤ 29 then capD else if i ≤ 31 then capM else 0

/-- The cap of a leaf `i ≤ 26` is the cap of the record. -/
theorem solveLeafCap_of_le (capD capM : ℕ) {i : ℕ} (h : i ≤ 26) :
    K.solveLeafCap capD capM i = K.base.cap i := by
  unfold solveLeafCap
  rw [ite_eq_left h]

/-- The cap of a derivative leaf is `capD`. -/
theorem solveLeafCap_deriv (capD capM : ℕ) {c : ℕ} (hc : c < 3) :
    K.solveLeafCap capD capM (27 + c) = capD := by
  unfold solveLeafCap
  rw [ite_eq_right (show ¬27 + c ≤ 26 by omega), ite_eq_left (show 27 + c ≤ 29 by omega)]

/-- The cap of a mass leaf is `capM`. -/
theorem solveLeafCap_mass (capD capM : ℕ) {c : ℕ} (hc : c < 2) :
    K.solveLeafCap capD capM (30 + c) = capM := by
  unfold solveLeafCap
  rw [ite_eq_right (show ¬30 + c ≤ 26 by omega), ite_eq_right (show ¬30 + c ≤ 29 by omega),
    ite_eq_left (show 30 + c ≤ 31 by omega)]

/-- **The sizes of the 32 leaves of a field at a node, from the caps of the check.** For a
record with the sizes `LeafSlots`, `W₂ + 62 < W` and `nX 2 ^ (W₂ + 61) < 2 ^ W - 1`, a field
`j < F` and a node `a`: let the vectors and the derivative stages of the node be packed rows
with the fits and the bounds of `solveLeaf_eq_zPack`, and let the field pass `solveLeafCaps`
at the caps `capD`, `capM`. Then for every `i` the absolute values of the entries
`solveLeafRow x d j i` over the grid `2 ^ solveLeafScale i` of the leaf add up to at most
`solveLeafCap capD capM i / 2 ^ solveLeafScale i`. A rounded entry is at most `2 ^ (W₂ - 1)`
and an entry moved up at most `2 ^ (W₂ + 61)`, so the check reads the sums of the absolute
values of the entries. -/
theorem sum_abs_solveLeafRow_div_le {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP)
    (hW : K.base.W₂ + 62 < K.base.W)
    (hX : K.base.nX * 2 ^ (K.base.W₂ + 61) < 2 ^ K.base.W - 1) {a j : ℕ} {x d : ℕ → ℕ → ℤ}
    (hj : j < K.base.F)
    (hF : ∀ v < 17, (K.scalars a).getD v 0 = zPack K.base.w K.base.nF (x v) ∧
      ZFits K.base.w K.base.nF (x v))
    (hP : ∀ v, 17 ≤ v → v < 23 → (K.scalars a).getD v 0 = zPack K.base.v K.base.K (x v) ∧
      ZFits K.base.v K.base.K (x v))
    (hbF : ∀ v < 17, ∀ l < K.base.L, |x v (K.base.L * j + l)| ≤ 2 ^ gS)
    (hbP : ∀ v, 17 ≤ v → v < 23 → ∀ l < K.base.K, |x v l| ≤ 2 ^ gP)
    (hD : ∀ c < 3, (K.stageList a).getD (3 + c) 0 = zPack K.base.w K.base.nF (d c) ∧
      ZFits K.base.w K.base.nF (d c))
    (hbD : ∀ c < 3, ∀ l < K.base.L, |d c (K.base.L * j + l)| ≤ 2 ^ gS) {capD capM : ℕ}
    (hcap : K.solveLeafCaps capD capM a j = true) (i : ℕ) :
    ∑ q ∈ range (opLeafLen K.base.L K.base.K i),
        |(K.solveLeafRow x d j i q : ℝ) / 2 ^ solveLeafScale i| ≤
      (K.solveLeafCap capD capM i : ℝ) / 2 ^ solveLeafScale i := by
  obtain ⟨hc27, hcD, hcM⟩ := K.solveLeafCaps_spec hcap
  have hW₂ : 0 < K.base.W₂ := by
    have := h.round
    omega
  have hL0 : (0 : ℤ) ≤ (K.base.L : ℤ) * (2 ^ gS * 2 ^ gΛ) := by positivity
  have hr0 : (0 : ℤ) ≤ 2 ^ (K.base.r₂ - 1) := by positivity
  have hsize := h.size
  have hnAX : K.base.nA ≤ K.base.nX := by
    have e1 : K.base.nA = 4 * K.base.L + 1 := rfl
    have e2 : K.base.nX = 4 * (K.base.L + K.base.K) + 3 := rfl
    omega
  obtain h26 | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | h32 := solveLeaf_cases i
  · rw [K.solveLeafRow_of_le x d j h26, solveLeafScale_of_lt (show i < 27 by omega),
      K.solveLeafCap_of_le capD capM h26]
    exact K.sum_abs_leafRow_div_le h hW hX hj hF hP hbF hbP hc27 i
  · have hrow := hcD c hc
    rw [K.derivLeaf_eq_zPack h c hj (hD c hc).1 (hD c hc).2 (hbD c hc)] at hrow
    have hb : ∀ q < K.base.nA,
        |K.weightedVelocityEntry (d c) j c q| ≤ 2 ^ (K.base.W₂ + 61) := fun q hq ↦
      (K.abs_weightedVelocityEntry_le h c (hbD c hc) hq).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h1 := sum_abs_le_of_zAbsSum_zPack_le (g := K.base.W₂ + 61) (by omega) hnAX hb hX hrow
    have h2 := sum_abs_intCast_div_le (g := 80) h1
    rw [Int.cast_natCast] at h2
    rw [K.solveLeafRow_deriv x d j c hc, opLeafLen_of_ge (show 24 ≤ 27 + c by omega),
      solveLeafScale_deriv hc, K.solveLeafCap_deriv capD capM hc]
    exact h2
  · have hv : 12 + c < 17 := by omega
    have hrow := hcM c hc
    rw [K.massLeaf_eq_zPack h c hj (hF _ hv).1 (hF _ hv).2 (hbF _ hv)] at hrow
    have hb : ∀ q < K.base.nA,
        |2 ^ 62 * K.base.fieldSum (x (12 + c)) (velocityFamily c) j q| ≤
          2 ^ (K.base.W₂ + 61) := by
      intro q hq
      have hs : |K.base.fieldSum (x (12 + c)) (velocityFamily c) j q| ≤
          2 ^ (K.base.W₂ - 1) :=
        (K.base.abs_fieldSum_le h (velocityFamily_lt c) hq (hbF _ hv)).trans (by linarith)
      exact abs_two_pow_mul_le hs (by omega)
    have h1 := sum_abs_le_of_zAbsSum_zPack_le (g := K.base.W₂ + 61) (by omega) hnAX hb hX hrow
    have h2 := sum_abs_intCast_div_le (g := 222) h1
    rw [Int.cast_natCast] at h2
    rw [K.solveLeafRow_mass x d j c hc, opLeafLen_of_ge (show 24 ≤ 30 + c by omega),
      solveLeafScale_mass hc, K.solveLeafCap_mass capD capM hc]
    exact h2
  · have e : ∀ q, K.solveLeafRow x d j i q = 0 := fun q ↦
      congrFun (K.solveLeafRow_of_ge x d j h32) q
    have h0 : ∑ q ∈ range (opLeafLen K.base.L K.base.K i),
        |(K.solveLeafRow x d j i q : ℝ) / 2 ^ solveLeafScale i| = 0 :=
      sum_eq_zero fun q _ ↦ by rw [e q, Int.cast_zero, zero_div, abs_zero]
    rw [h0]
    positivity

/-! ### The distances of the 32 leaves from the exact leaves -/

section Exact

variable {M L N Kp : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N Kp) {lam β : ℝ}

/-- **A derivative leaf is near the row of the derivative.** For a record with `L` columns and
`1 ≤ r₂`, a stored odd field `B` and a component `c < 3`: let the series of the leaf have the
record `SeriesNear` of its integer scalars `y` on the columns of the field `j` and of its
stored rows, against the exact stage `3 + c` and the exact rows of the family
`velocityFamily c`. Then the integers `weightedVelocityEntry y j c` over the grid `2 ^ p`,
`m + b = r₂ + p`, are within `seriesBound + n / 2 ^ (p + 1)` of the row `fieldDerivRow B c β`,
in the sum over the `n` slots. This is the bound of a rounded leaf of the residual program at
another vector. -/
theorem sum_abs_weightedVelocityEntry_sub_fieldDerivRow_le (hL : K.base.L = L) {m b p n : ℕ}
    (hr : 1 ≤ K.base.r₂) (hp : m + b = K.base.r₂ + p) {y : ℕ → ℤ} {j c : ℕ} (hc : c < 3)
    {E Hs η : ℝ} {A₁ : ℤ}
    (h : SeriesNear m b n (fun l ↦ y (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l))
      (stageReals B lam β (3 + c)) (familyLaurent L (velocityFamily c)) E Hs A₁ η) :
    ∑ k ∈ range n, |(K.weightedVelocityEntry y j c k : ℝ) / 2 ^ p - fieldDerivRow B c β k| ≤
      seriesBound E Hs A₁ n η + n / 2 ^ (p + 1) := by
  subst hL
  rw [fieldDerivRow_eq_rowCombination_stageReals B lam β hc]
  simp only [weightedVelocityEntry, OperatorKernel.fieldSum]
  exact sum_abs_round_div_sub_le_of_stored
    (s := fun l ↦ y (K.base.L * j + l))
    (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l)) hr hp
    h.scal h.size h.rows h.rows_nonneg h.near h.near_nonneg

/-- **A series of the eigenvalue term moved up is near the exact row.** For a stored odd field
`B` of the scale `22`, a record with `L` columns and a component `c < 3`: let the series have
the record `SeriesNear` of its integer scalars `y` on the columns of the field `j` and of its
stored rows, against the exact stage `14 + c` and the exact rows of the family
`velocityFamily c`. Then `2 ^ 62` times the series, over the grid `2 ^ g`, `g = m + b + 62`,
is within `seriesBound` of `B.scale ^ 2 λ` times the row of the weighted velocity of the
component, in the sum over the `n` slots. The statement for the leaf `26` of the residual
program is the case `c = 2`. -/
theorem sum_abs_two_pow_mul_fieldSum_sub_le (hL : K.base.L = L) (hB : B.scale = 22)
    {m b g n : ℕ} (hg : m + b + 62 = g) {y : ℕ → ℤ} {j c : ℕ} (hc : c < 3) {E Hs η : ℝ}
    {A₁ : ℤ}
    (h : SeriesNear m b n (fun l ↦ y (K.base.L * j + l))
      (fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l))
      (stageReals B lam β (14 + c)) (familyLaurent L (velocityFamily c)) E Hs A₁ η) :
    ∑ k ∈ range n,
        |((2 ^ 62 * K.base.fieldSum y (velocityFamily c) j k : ℤ) : ℝ) / 2 ^ g -
          (B.scale ^ 2 • (lam • massRow B c β)) k| ≤
      seriesBound E Hs A₁ n η := by
  subst hL hg
  rw [sq_smul_smul_massRow_eq_rowCombination B hB lam β hc]
  simp only [OperatorKernel.fieldSum]
  exact sum_abs_cast_mul_div_sub_le_of_stored (s := fun l ↦ y (K.base.L * j + l))
    (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l)) 62
    h.scal h.size h.rows h.rows_nonneg h.near h.near_nonneg

/-- **The leaves from the 32nd on are zero on both sides**: the integers `solveLeafRow x d j i`
and the exact leaf `i` vanish for `i ≥ 32`, over every grid. -/
theorem sum_abs_solveLeafRow_sub_of_ge (x d : ℕ → ℕ → ℤ) (j : ℕ) {i : ℕ} (h : 32 ≤ i)
    (n g : ℕ) :
    ∑ k ∈ range n, |(K.solveLeafRow x d j i k : ℝ) / 2 ^ g - solveLeaves B A lam β i k| = 0 := by
  rw [K.solveLeafRow_of_ge x d j h, solveLeaves_of_le B A lam β h]
  simp only [Int.cast_zero, zero_div, Pi.zero_apply, sub_zero, abs_zero, sum_const_zero]

/-- **The 32 leaves of a field at a node are near the exact leaves.** At a node with node
words, for a field `B` of the scale `22` and a record with `L` columns of the fields and `Kp`
of the profile, with `r₂ = 80`: let the first stages `s < 17` of the field `j` have the
records `ColsNear` on the grid `2^-m` against `stageReals B lam β s`, with the numbers `E s`,
`Ξ s`, the first stages `17 ≤ s < 23` of the profile the records against
`profileStageReals A β s`, and the stored angular rows the record `AngularNear` on the grid
`2^-b`, with `m + b = 160`. Then for every `i` the integers
`solveLeafRow (K.base.vecRow a st) (fun c ↦ st (3 + c)) j i`, over the grid
`2 ^ solveLeafScale i` of the leaf, are within `solveLeafErr m L Kp E Ξ A₁ η P₁ ηP i` of the
exact leaf `solveLeaves B A lam β i`, in the sum over the `opLeafLen L Kp i` slots. Below the
leaf `27` this is `sum_abs_leafRow_div_sub_le`; a derivative leaf reads the stage `3 + c`
and a mass leaf the stage `14 + c`, which is the vector `12 + c`. -/
theorem sum_abs_solveLeafRow_div_sub_le {a j : ℕ}
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    (hL : K.base.L = L) (hK : K.base.K = Kp) (hB : B.scale = 22) {m b : ℕ}
    (hmb : m + b = 160) (hr₂ : K.base.r₂ = 80) {st : ℕ → ℕ → ℤ} {E Ξ : ℕ → ℝ}
    (hst : ∀ s < 17, ColsNear m (fun l : Fin L ↦ st s (K.base.L * j + l))
      (stageReals B lam β s) (E s) (Ξ s))
    (hpr : ∀ s, 17 ≤ s → s < 23 → ColsNear m (fun l : Fin Kp ↦ st s l)
      (profileStageReals A β s) (E s) (Ξ s))
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear L Kp b A₁ η P₁ ηP) (i : ℕ) :
    ∑ q ∈ range (opLeafLen L Kp i),
        |(K.solveLeafRow (K.base.vecRow a st) (fun c ↦ st (3 + c)) j i q : ℝ) /
            2 ^ solveLeafScale i - solveLeaves B A lam β i q| ≤
      solveLeafErr m L Kp E Ξ A₁ η P₁ ηP i := by
  obtain h26 | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | h32 := solveLeaf_cases i
  · have h27 : i < 27 := by omega
    rw [K.solveLeafRow_of_le _ _ j h26, solveLeafScale_of_lt h27,
      solveLeaves_of_lt B A lam β h27, solveLeafErr_of_le h26]
    exact K.sum_abs_leafRow_div_sub_le B A hw hL hK hB hmb hr₂ hst hpr hN i
  · have hf := velocityFamily_lt c
    rw [K.solveLeafRow_deriv _ _ j c hc, opLeafLen_of_ge (show 24 ≤ 27 + c by omega),
      solveLeafScale_deriv hc, solveLeaves_deriv B A lam β hc, solveLeafErr_deriv hc]
    exact K.sum_abs_weightedVelocityEntry_sub_fieldDerivRow_le B hL (by omega) (by omega) hc
      (SeriesNear.of_colsNear (s := fun l ↦ st (3 + c) (K.base.L * j + l))
        (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l))
        (hst (3 + c) (by omega)) (hN.rows _ hf) (hN.rows_nonneg _ hf) (hN.near _ hf)
        (hN.near_nonneg _ hf))
  · have hc3 : c < 3 := by omega
    have hf := velocityFamily_lt c
    rw [K.solveLeafRow_mass _ _ j c hc, K.base.vecRow_twelve_add a st hc3,
      opLeafLen_of_ge (show 24 ≤ 30 + c by omega), solveLeafScale_mass hc,
      solveLeaves_mass B A lam β hc, solveLeafErr_mass hc]
    exact K.sum_abs_two_pow_mul_fieldSum_sub_le B hL hB (by omega) hc3
      (SeriesNear.of_colsNear (s := fun l ↦ st (14 + c) (K.base.L * j + l))
        (Λ := fun l k ↦ signedSlot K.base.W₂ k (K.base.lam (velocityFamily c) l))
        (hst (14 + c) (by omega)) (hN.rows _ hf) (hN.rows_nonneg _ hf) (hN.near _ hf)
        (hN.near_nonneg _ hf))
  · rw [solveLeafErr_of_ge h32]
    exact le_of_eq (K.sum_abs_solveLeafRow_sub_of_ge B A _ _ j h32 _ _)

end Exact

/-! ### The nine scalars -/

/-- **The nine scalars of the row expressions of the program** over their grids are within
`solveScalarErr` of the exact scalars `solveScalars 22 β`, for node words of `β`. The first
five are those of the residual program; the other four are `484` and `242` times the products
of the two words, which are within `2^63 + 1` of the products of `2^62 sin β` and
`2^62 cos β`; the scalars past the ninth are `0` on both sides. -/
theorem abs_solveScal_sub_solveScalars_le {a : ℕ} {β : ℝ}
    (h : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β)) (k : ℕ) :
    |(K.solveScal a k : ℝ) / 2 ^ solveScalarScale k - solveScalars 22 β k| ≤
      solveScalarErr k := by
  by_cases h5 : k < 5
  · rw [K.solveScal_of_lt a h5, solveScalarScale_of_lt h5, solveScalars_of_lt 22 β h5,
      solveScalarErr_of_lt h5]
    exact K.base.abs_scal_sub_opScalars_le h k
  have hS2 : |(K.base.sinB a : ℝ) * K.base.sinB a -
      2 ^ 62 * Real.sin β * (2 ^ 62 * Real.sin β)| ≤ 2 ^ 63 + 1 := by
    have h2 := h.eS2
    rw [sq, sq] at h2
    exact h2
  rcases Nat.lt_or_ge k 9 with h9 | h9
  · have h5' : 5 ≤ k := by omega
    interval_cases k
    · change |((484 * (K.base.sinB a * K.base.cosB a) * ((2 ^ 18 : ℕ) : ℤ) : ℤ) : ℝ) /
        2 ^ 142 - 22 ^ 2 * Real.sin β * Real.cos β| ≤ 969 / 2 ^ 62
      have h1 := abs_mul_wordProduct_div_sub_le (k := 484) (w := 484) (by norm_num)
        (by norm_num) h.eSC
      rw [show (484 : ℝ) * (Real.sin β * Real.cos β) = 22 ^ 2 * Real.sin β * Real.cos β by
        ring] at h1
      exact h1.trans (by norm_num)
    · change |((484 * (K.base.sinB a * K.base.sinB a) * ((2 ^ 18 : ℕ) : ℤ) : ℤ) : ℝ) /
        2 ^ 142 - 22 ^ 2 * Real.sin β ^ 2| ≤ 969 / 2 ^ 62
      have h1 := abs_mul_wordProduct_div_sub_le (k := 484) (w := 484) (by norm_num)
        (by norm_num) hS2
      rw [show (484 : ℝ) * (Real.sin β * Real.sin β) = 22 ^ 2 * Real.sin β ^ 2 by
        ring] at h1
      exact h1.trans (by norm_num)
    · change |((242 * (K.base.sinB a * K.base.cosB a) * ((2 ^ 18 : ℕ) : ℤ) : ℤ) : ℝ) /
        2 ^ 142 - 22 ^ 2 / 2 * Real.sin β * Real.cos β| ≤ 485 / 2 ^ 62
      have h1 := abs_mul_wordProduct_div_sub_le (k := 242) (w := 242) (by norm_num)
        (by norm_num) h.eSC
      rw [show (242 : ℝ) * (Real.sin β * Real.cos β) =
        22 ^ 2 / 2 * Real.sin β * Real.cos β by ring] at h1
      exact h1.trans (by norm_num)
    · change |((242 * (K.base.sinB a * K.base.sinB a) * ((2 ^ 18 : ℕ) : ℤ) : ℤ) : ℝ) /
        2 ^ 142 - 22 ^ 2 / 2 * Real.sin β ^ 2| ≤ 485 / 2 ^ 62
      have h1 := abs_mul_wordProduct_div_sub_le (k := 242) (w := 242) (by norm_num)
        (by norm_num) hS2
      rw [show (242 : ℝ) * (Real.sin β * Real.sin β) = 22 ^ 2 / 2 * Real.sin β ^ 2 by
        ring] at h1
      exact h1.trans (by norm_num)
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
    change |((0 : ℤ) : ℝ) / 2 ^ solveScalarScale (n + 9) - (0 : ℝ)| ≤ 0
    norm_num

/-- **The sizes of the nine scalars of the row expressions of the program**: over their grids
they are at most `solveScalarSize` in absolute value, for node words of `β`. The first five
are those of the residual program; each of the other four is within its distance
`solveScalarErr` of a number of absolute value at most `484` or `242`. -/
theorem abs_solveScal_div_le {a : ℕ} {β : ℝ}
    (h : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β)) (k : ℕ) :
    |(K.solveScal a k : ℝ) / 2 ^ solveScalarScale k| ≤ solveScalarSize k := by
  by_cases h5 : k < 5
  · rw [K.solveScal_of_lt a h5, solveScalarScale_of_lt h5, solveScalarSize_of_lt h5]
    exact K.base.abs_scal_div_le h k
  have hsc := abs_le.mp (abs_mul_le_of_abs_le_one h.hs h.hc)
  have hss := abs_le.mp (abs_mul_le_of_abs_le_one h.hs h.hs)
  rcases Nat.lt_or_ge k 9 with h9 | h9
  · have h5' : 5 ≤ k := by omega
    have hx : |solveScalars 22 β k| ≤ solveScalarSize k - solveScalarErr k := by
      interval_cases k
      · change |22 ^ 2 * Real.sin β * Real.cos β| ≤ 484 + 969 / 2 ^ 62 - 969 / 2 ^ 62
        rw [add_sub_cancel_right, abs_le]
        constructor <;> linarith [hsc.1, hsc.2]
      · change |22 ^ 2 * Real.sin β ^ 2| ≤ 484 + 969 / 2 ^ 62 - 969 / 2 ^ 62
        rw [add_sub_cancel_right, abs_le]
        constructor <;> nlinarith [hss.1, hss.2]
      · change |22 ^ 2 / 2 * Real.sin β * Real.cos β| ≤ 242 + 485 / 2 ^ 62 - 485 / 2 ^ 62
        rw [add_sub_cancel_right, abs_le]
        constructor <;> linarith [hsc.1, hsc.2]
      · change |22 ^ 2 / 2 * Real.sin β ^ 2| ≤ 242 + 485 / 2 ^ 62 - 485 / 2 ^ 62
        rw [add_sub_cancel_right, abs_le]
        constructor <;> nlinarith [hss.1, hss.2]
    exact (abs_le_add_of_abs_sub_le hx (K.abs_solveScal_sub_solveScalars_le h k)).trans
      (le_of_eq (sub_add_cancel _ _))
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
    change |((0 : ℤ) : ℝ) / 2 ^ solveScalarScale (n + 9)| ≤ 0
    norm_num

/-! ### The inputs of the rows of a field at a node -/

/-- **The inputs of the row expressions of a field at a node are near the exact inputs.** For
a stored odd field `B`, a profile `A`, numbers `λ` and `β`, a node `a` and a field `j` of the
record: there are integers `cl i` such that

* every leaf of the 32 leaves is the packed row of `cl i` on `opLeafLen L Kp i` slots, with
  nonzero entries only on the slots of the parity `solveLeafParity i`;
* over the grids `2 ^ solveLeafScale i` the integers are within `ε₁ i` of the exact leaves
  `solveLeaves B A lam β i` in the sum of absolute values, with sums of absolute values at
  most `S i`;
* the nine scalars of the node over their grids are within `solveScalarErr` of the exact
  scalars `solveScalars B.scale β` and at most `solveScalarSize` in absolute value.

These are the hypotheses of `velocityRowsNear_pack` that do not depend on the expression. -/
def SolveInputsNear {M L N Kp : ℕ} (B : Eigenpair.CandidateCoefficients M L)
    (A : SpectralProfile.CandidateCoefficients N Kp) (lam β : ℝ) (a j : ℕ) (ε₁ S : ℕ → ℝ) :
    Prop :=
  ∃ cl : ℕ → ℕ → ℤ,
    (∀ i, K.solveLeaf a j i = zPack K.base.W (opLeafLen L Kp i) (cl i)) ∧
    (∀ i, ∀ q < opLeafLen L Kp i, cl i q ≠ 0 → q % 2 = solveLeafParity i) ∧
    (∀ i, ∑ q ∈ range (opLeafLen L Kp i),
      |(cl i q : ℝ) / 2 ^ solveLeafScale i - solveLeaves B A lam β i q| ≤ ε₁ i) ∧
    (∀ i, ∑ q ∈ range (opLeafLen L Kp i), |(cl i q : ℝ) / 2 ^ solveLeafScale i| ≤ S i) ∧
    (∀ k, |(K.solveScal a k : ℝ) / 2 ^ solveScalarScale k - solveScalars B.scale β k| ≤
      solveScalarErr k) ∧
    ∀ k, |(K.solveScal a k : ℝ) / 2 ^ solveScalarScale k| ≤ solveScalarSize k

/-- **The inputs of the rows of a field at a node are near the exact inputs, from the 23
stages.** For a record `K` with 150 angular columns, the profile size `Kp`, one slot width for
all stages of the fields (`hwt`) and rows on the grid `2^-80` (`hr₂`), a stored odd field `B`
of the scale `22` with the radial size of the record, a profile `A`, numbers `λ` and `β`, a
node `a` with node words of `β` (`hw`) and a field `j` of the record, let

* the 23 stages of the node be packed rows of integers `st s` near the exact stages on the
  grid `2^-m`, with the distances `E s` and the sizes `Ξ s`: the proposition `StagesNear` of
  the residual program (`hst`), with bounds `2 ^ bF`, `2 ^ bT`, `2 ^ bP` of the entries that
  leave room in the slots (`hwF`, `hwT`, `hwP`);
* the stored angular rows have the sizes `LeafSlots` (`hslots`) for bounds of the entries of
  the vectors that the guard widths give (`hgS`, `hgP`), the parities of the odd family
  (`hlam`, `hplam`) and the distances `AngularNear` from the exact rows on the grid `2^-b`,
  `m + b = 160` (`hN`, `hmb`), and the entries of the leaves fit the slots of the rows (`hW`,
  `hX`);
* the node pass the guards of the three derivative stages at a width `gD ≤ gS + 1`
  (`hderiv`, `hgD`): the stages `3, 4, 5` are not vectors of scalars, and the bound `2 ^ bF`
  of their entries is the bound of every stage of the fields;
* the node pass the check of the leaves at the caps `capD`, `capM` (`hcheck`);
* `ε₁ i` be at least the distances `solveLeafErr` (`hε`) and `S i` at least the sizes
  `solveLeafCap capD capM i / 2^(grid of the leaf i)` that the check tests (`hSle`).

Then the inputs of the rows of the field `j` at the node `a` have `SolveInputsNear` with the
distances `ε₁` and the sizes `S`. The two mass leaves need no hypothesis beyond those of the
residual program: the vectors `12, 13` are the stages `14, 15`, and the guards of the scalars
bound their entries. The hypotheses `hwt` and `hwT` are about the width `wt`, as in
`residualRowsNear_of_stages`. -/
theorem solveInputsNear_of_stages {N Kp : ℕ} (hL : K.base.L = 150) (hK : K.base.K = Kp)
    (hwt : K.base.wt = K.base.w) (hr₂ : K.base.r₂ = 80)
    (B : Eigenpair.CandidateCoefficients K.base.M 150)
    (A : SpectralProfile.CandidateCoefficients N Kp) {lam β : ℝ} (hB : B.scale = 22)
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
    {gD capD capM : ℕ} (hgD : gD ≤ gS + 1) (hderiv : K.derivGuards gD a = true)
    (hcheck : K.solveLeafCheck capD capM a = true) {ε₁ S : ℕ → ℝ}
    (hε : ∀ i, solveLeafErr m 150 Kp E Ξ A₁ η P₁ ηP i ≤ ε₁ i)
    (hSle : ∀ i, (K.solveLeafCap capD capM i : ℝ) / 2 ^ solveLeafScale i ≤ S i) :
    K.SolveInputsNear B A lam β a j ε₁ S := by
  obtain ⟨hstF, hstP, hbF, hbT, hbP, hcF, hcP⟩ := hst
  obtain ⟨hguard, hcaps⟩ := K.solveLeafCheck_spec hcheck
  obtain ⟨hgF, hgPr⟩ := K.scalarGuards_spec hguard
  have hcap := hcaps j hj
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
  -- the three derivative stages: packed rows that fit, with the bound of the guard
  have hD : ∀ c < 3, (K.stageList a).getD (3 + c) 0 =
        zPack K.base.w K.base.nF (st (3 + c)) ∧
      ZFits K.base.w K.base.nF (st (3 + c)) := fun c hc ↦
    ⟨hstF (3 + c) (by omega), zFits_of_abs_le (by omega) (hbF (3 + c) (by omega))⟩
  have hbD : ∀ c < 3, ∀ l < K.base.L, |st (3 + c) (K.base.L * j + l)| ≤ 2 ^ gS :=
    fun c hc l hl ↦
    (K.abs_derivStage_entry_le hc (hD c hc).1 (hD c hc).2 hderiv (K.mul_add_lt_nF hj hl)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  -- the leaves: packed rows, parities, distances, sizes
  have hx : ∀ i, K.solveLeaf a j i = zPack K.base.W (opLeafLen K.base.L K.base.K i)
      (K.solveLeafRow (K.base.vecRow a st) (fun c ↦ st (3 + c)) j i) := fun i ↦
    K.solveLeaf_eq_zPack hslots hj hvF hvP hxF hxP hD hbD i
  have hc : ∀ i, ∀ q < opLeafLen K.base.L K.base.K i,
      K.solveLeafRow (K.base.vecRow a st) (fun c ↦ st (3 + c)) j i q ≠ 0 →
        q % 2 = solveLeafParity i :=
    fun i q hq h ↦ K.solveLeafRow_parity (by rw [hr₂]; norm_num) hlam hplam _ _ j hq h
  have hS : ∀ i, ∑ q ∈ range (opLeafLen K.base.L K.base.K i),
      |(K.solveLeafRow (K.base.vecRow a st) (fun c ↦ st (3 + c)) j i q : ℝ) /
        2 ^ solveLeafScale i| ≤ S i := fun i ↦
    (K.sum_abs_solveLeafRow_div_le hslots hW hX hj hvF hvP hxF hxP hD hbD hcap i).trans
      (hSle i)
  rw [hL, hK] at hx hc hS
  have hρ := fun i ↦ (K.sum_abs_solveLeafRow_div_sub_le B A (lam := lam) hw hL hK hB hmb hr₂
    hcF hcP hN i).trans (hε i)
  refine ⟨_, hx, hc, hρ, hS, fun k ↦ ?_, K.abs_solveScal_div_le hw⟩
  rw [hB]
  exact K.abs_solveScal_sub_solveScalars_le hw k

/-! ### The rows -/

/-- **The three rows of a family of expressions are near the rows of its tables.** For a
record `K` with the angular sizes `L` of the fields and `Kp` of the profile, a stored odd
field `B` of the scale `22` and a profile `A` with these sizes, numbers `λ` and `β`, a node `a`
and a field `j` whose inputs have `SolveInputsNear` with the distances `ε₁` and the sizes `S`
(`h`), let

* `e` be a family of three expressions with the record `SolveRowExprs` (`he`) that computes
  `B.scale ^ 2` times the tables `p` (`ht`, the record `SolveRowTables`);
* `E` bound `RowExpr.err1 ε₁ S solveScalarErr solveScalarSize` of the three expressions
  (`hE`);
* an entry of a row be at most `2 ^ g`, by the sizes (`hSx`), and `2 ^ g` fit the slots of the
  rows (`hg`, `hfit`);
* the sums of absolute values of the three packed values pass the kernel check at the cap
  `capR` (`hcap`).

Then the three integers `RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (e k)` have
`VelocityRowsNear` on the window `2L + 2Kp + 1`, with the scale `22² · 2^222`, the parities
`residualSlotParity`, the cap `capR` and the distance `E / 22²` from the Laurent rows of the
tables `p` at `β`. For the families `adjointExprOf K.base.K`, `stokesExprOf K.base.K` and
`laplaceExprOf K.base.K` these integers are `K.adjointRow a j k`, `K.stokesRow a j k` and
`K.laplaceRow a j k`, by definition. The record is used through `SolveRowTables.coeff_eq`
only; for entries that are known in another way the statement is `velocityRowsNear_pack`. -/
theorem solveRowsNear {M L N Kp Nβ Nθ : ℕ} (hL : K.base.L = L) (hK : K.base.K = Kp)
    (B : Eigenpair.CandidateCoefficients M L) (A : SpectralProfile.CandidateCoefficients N Kp)
    {lam β : ℝ} (hB : B.scale = 22) {a j : ℕ} {ε₁ S : ℕ → ℝ}
    (h : K.SolveInputsNear B A lam β a j ε₁ S) {e : ℕ → RowExpr ℕ ℕ}
    (he : SolveRowExprs L Kp e) {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (ht : SolveRowTables B A lam e p) {E : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S solveScalarErr solveScalarSize (e k) ≤ E)
    {g : ℕ} (hg : g + 1 < K.base.W) (hfit : K.base.nX * 2 ^ g < 2 ^ K.base.W - 1)
    (hSx : ∀ k : Fin 3, 2 ^ 222 * RowExpr.size S solveScalarSize (e k) ≤ (2 : ℝ) ^ g)
    {capR : ℕ}
    (hcap : natAll 3 (fun k ↦ Nat.ble (zAbsSum K.base.W K.base.nX
      (RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (e k))) capR) = true) :
    VelocityRowsNear K.base.W (2 * L + 2 * Kp + 1) (22 ^ 2 * 2 ^ 222) residualSlotParity capR
      (fun k ↦ RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (e k)) p β
      (E / 22 ^ 2) := by
  obtain ⟨cl, hx, hc, hρ, hS, hζ, hZ⟩ := h
  have hn : 2 * (2 * L + 2 * Kp + 1) + 1 = K.base.nX := by
    have e' : K.base.nX = 4 * (K.base.L + K.base.K) + 3 := rfl
    rw [e', hL, hK]
    omega
  have hs : 0 < B.scale := by
    rw [hB]
    norm_num
  have h' := velocityRowsNear_pack (e := e) (p := p) (β := β) (pow_pos hs 2) hx hc hρ hS hζ hZ
    he.scaled he.scale_eq he.len_le he.parity he.par_eq (fun k q hq ↦ ht.coeff_eq β k hq) hE hg
    hn.le hfit hSx (fun k hk ↦ Nat.le_of_ble_eq_true (natAll_spec hcap hk))
  rw [hB] at h'
  exact h'

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
