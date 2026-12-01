/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorFormSound
public import Upstream.SymLean.Numerics.RowExprGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The integer velocity rows of the row program of the operator are near the exact rows

## Motivation

The kernel program of a row of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) holds
the three velocity rows of each field as integers on the grid `2^-222`: the entries of the
expressions `velExpr0`, `velExpr1`, `velExpr2` at its integer leaves and scalars. How far are
these rows from `B.scale ^ 2` times the exact velocity rows less the table, in the sum of the
absolute differences of the entries, if every leaf is within `ε₁ i` of the exact leaf?

## The idea

Over the grid `2^-222` the integer entries of an expression are the entries of the same
expression at the leaves and scalars over their grids, because every sum of the three
expressions adds rows of one scale. At the exact leaves and scalars the entries are
`B.scale ^ 2` times the exact rows. So the distance is the distance of the entries of one
expression at two families of leaves and scalars, which is `RowExpr.err1`: sums add, a
multiple by a scalar `k` gives `Z_k err + δ_k (size + err)`, a product of two leaves gives
`ε_f (S_p + ε_p) + S_f ε_p`. For the three expressions this bound is a closed formula in the
numbers `ε₁ i`, `S i` of the leaves and `δ k`, `Z k` of the scalars. The sizes `S i` come from
the caps that the check of a row tests on the packed leaves, and the numbers of the scalars
from the two words of the node.

## Main results

* `opProdErr`, `opProdCosErr`, `opSmulErr`, `err1_velExpr0`, `err1_velExpr1`, `err1_velExpr2`
  (all `ε₁`, `S`, `δ`, `Z`, all `K`): `RowExpr.err1` of the three expressions as closed
  formulas.
* `sum_abs_coeff_sub_le_of_exact` (all even fields, profiles and tables, all `β`, all integer
  leaves and scalars, every row expression `e` with sums of one scale `g` whose entries at the
  exact leaves are a row `x`): the sum over `n ≥ len` slots of `|coeff … e q / 2 ^ g - x q|` is
  at most `RowExpr.err1 ε₁ S δ Z e`.
* `sum_abs_coeff_velExpr0_sub_le`, `sum_abs_coeff_velExpr1_sub_le`,
  `sum_abs_coeff_velExpr2_sub_le` (the same scope, nonzero scale): its three cases, with
  `g = 222` and `x = B.scale ^ 2 * evVelRow B A (tableLaurentRow c) k β`. The hypotheses on
  the leaves and the scalars are stated once, for the three.
* `opScalarSize`, `OperatorKernel.abs_scal_div_le` (scope: all records and nodes): the sizes
  of the five scalars of a program over their grids.
* `OperatorKernel.sum_abs_velRow_zero_sub_le`, `sum_abs_velRow_one_sub_le`,
  `sum_abs_velRow_two_sub_le` (scope: all records, all nodes with node words, fields of the
  scale `22`): the same with the scalars `K.scal a` of the program, `opScalarErr` and
  `opScalarSize`.
* `OperatorKernel.opLeafLen_le_nX`, `OperatorKernel.sum_abs_leaf_div_le` (scope: all records):
  a packed leaf whose `zAbsSum` on the slots of a row is at most the cap has size at most the
  cap over its grid.
* `len_velExpr0_le`, `len_velExpr1_le`, `len_velExpr2_le` (all `L`, `K`): the three
  expressions have at most `2 (2L + 2K + 1) + 1` slots.

## Relations

`RowExpr.sum_abs_cast_coeff_div_sub_le`, `zAbsSum_zPack_of_le`
(`Upstream/SymLean/Numerics/RowExprGrid.lean`); `RowExpr.err1`
(`Upstream/SymLean/Numerics/RowExprL1.lean`); `coeff_velExpr0`, `coeff_velExpr1`,
`coeff_velExpr2`, `opLeaves`, `opScalars` (`Exact/InverseResidual/OperatorRowsNear.lean`);
`scaled_velExpr0`, `scale_velExpr0`, `opLeafScale`, `opScalarScale`,
`OperatorKernel.velRow_eq_zPack` (`Exact/InverseResidual/OperatorRowSpec.lean`, which makes
the integers here the entries of `K.velRow a j k`); `opScalarErr`,
`OperatorKernel.abs_scal_sub_opScalars_le`, `abs_nodeC0_sub_le`, `abs_mul_cosWord_sub_le`
(`Exact/InverseResidual/OperatorLeafNear.lean`); `sum_abs_intCast_div_le`
(`Exact/InverseResidual/OperatorFormSound.lean`); `OperatorKernel.sizeGuards_spec`
(`Exact/InverseResidual/OperatorCheckSpec.lean`, the caps); the distances `ε₁ i` of the 27
leaves are those of `Exact/InverseResidual/OperatorLeafNear.lean` and `OperatorLeafSums.lean`.

## What stays open

The bound of the entries `2 ^ g` that `sum_abs_leaf_div_le` asks for is a hypothesis. The
pressure rows are in `Exact/InverseResidual/OperatorPressNear.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_le_add_of_abs_sub_le
  abs_mul_le_of_abs_le_one)
open NavierStokes.Nonuniqueness.Determinant (NodeWords)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The bound of the three expressions as closed formulas -/

/-- The bound of the distance of the product of the leaves `f` and `p` in the sum of absolute
values: `ε_f (S_p + ε_p) + S_f ε_p`. -/
def opProdErr (ε S : ℕ → ℝ) (f p : ℕ) : ℝ := ε f * (S p + ε p) + S f * ε p

/-- The bound of the distance of the product of the leaf `f` with the product of the leaves
`p` and `23` (the row of `2 cos θ`). -/
def opProdCosErr (ε S : ℕ → ℝ) (f p : ℕ) : ℝ :=
  ε f * (S p * S 23 + opProdErr ε S p 23) + S f * opProdErr ε S p 23

/-- The bound of the distance of the multiple by the scalar `k` of a row of size `sz` and
distance `er`: `Z_k er + δ_k (sz + er)`. -/
def opSmulErr (δ Z : ℕ → ℝ) (k : ℕ) (sz er : ℝ) : ℝ := Z k * er + δ k * (sz + er)

/-- **`RowExpr.err1` of the radial expression**, term by term in the order of `velExpr0`. -/
theorem err1_velExpr0 (ε S δ Z : ℕ → ℝ) (K : ℕ) :
    RowExpr.err1 ε S δ Z (velExpr0 K) =
      ε 0 + opSmulErr δ Z 0 (S 6 * S 13) (opProdErr ε S 6 13) +
        opSmulErr δ Z 2 (Z 1 * (S 9 * S 14))
          (opSmulErr δ Z 1 (S 9 * S 14) (opProdErr ε S 9 14)) +
        opSmulErr δ Z 3 (Z 1 * (S 4 * S 14))
          (opSmulErr δ Z 1 (S 4 * S 14) (opProdErr ε S 4 14)) +
        opSmulErr δ Z 3 (Z 1 * (S 5 * S 15))
          (opSmulErr δ Z 1 (S 5 * S 15) (opProdErr ε S 5 15)) +
        opSmulErr δ Z 0 (S 3 * S 16) (opProdErr ε S 3 16) +
        opSmulErr δ Z 2 (Z 1 * (S 4 * S 19))
          (opSmulErr δ Z 1 (S 4 * S 19) (opProdErr ε S 4 19)) +
        opSmulErr δ Z 2 (S 24) (ε 24) :=
  rfl

/-- **`RowExpr.err1` of the polar expression**, term by term in the order of `velExpr1`. -/
theorem err1_velExpr1 (ε S δ Z : ℕ → ℝ) (K : ℕ) :
    RowExpr.err1 ε S δ Z (velExpr1 K) =
      ε 1 + opSmulErr δ Z 0 (S 7 * S 13) (opProdErr ε S 7 13) +
        opSmulErr δ Z 1 (S 10 * S 14) (opProdErr ε S 10 14) +
        opSmulErr δ Z 1 (S 3 * S 14) (opProdErr ε S 3 14) +
        opSmulErr δ Z 2 (Z 4 * (S 12 * (S 15 * S 23)))
          (opSmulErr δ Z 4 (S 12 * (S 15 * S 23)) (opProdCosErr ε S 12 15)) +
        opSmulErr δ Z 0 (S 3 * S 17) (opProdErr ε S 3 17) +
        opSmulErr δ Z 1 (S 4 * S 20) (opProdErr ε S 4 20) +
        opSmulErr δ Z 1 (S 4 * S 13) (opProdErr ε S 4 13) +
        opSmulErr δ Z 2 (Z 4 * (S 5 * (S 22 * S 23)))
          (opSmulErr δ Z 4 (S 5 * (S 22 * S 23)) (opProdCosErr ε S 5 22)) +
        opSmulErr δ Z 2 (S 25) (ε 25) :=
  rfl

/-- **`RowExpr.err1` of the azimuthal expression**, term by term in the order of
`velExpr2`. -/
theorem err1_velExpr2 (ε S δ Z : ℕ → ℝ) (K : ℕ) :
    RowExpr.err1 ε S δ Z (velExpr2 K) =
      ε 2 + opSmulErr δ Z 0 (S 8 * S 13) (opProdErr ε S 8 13) +
        opSmulErr δ Z 1 (S 11 * S 14) (opProdErr ε S 11 14) +
        opSmulErr δ Z 1 (S 3 * S 15) (opProdErr ε S 3 15) +
        opSmulErr δ Z 4 (S 4 * (S 22 * S 23)) (opProdCosErr ε S 4 22) +
        opSmulErr δ Z 0 (S 3 * S 18) (opProdErr ε S 3 18) +
        opSmulErr δ Z 1 (S 4 * S 21) (opProdErr ε S 4 21) +
        opSmulErr δ Z 1 (S 5 * S 13) (opProdErr ε S 5 13) +
        opSmulErr δ Z 4 (S 12 * (S 14 * S 23)) (opProdCosErr ε S 12 14) +
        opSmulErr δ Z 2 (S 26) (ε 26) :=
  rfl

/-! ### The three rows at integer leaves and scalars -/

section Rows

variable {M L N K Kt : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ) {β : ℝ} {cl : ℕ → ℕ → ℤ} {z : ℕ → ℤ}
  {ε₁ S δ Z : ℕ → ℝ} {n : ℕ}

/-- **A row expression at integer leaves against its exact row.** Let the integer leaves
`cl i` over their grids `2 ^ opLeafScale i` be within `ε₁ i` of the exact leaves
`opLeaves B A c β i` in the sum of absolute values, with sums of absolute values at most
`S i`, and the integer scalars `z k` over `2 ^ opScalarScale k` within `δ k` of the exact
scalars `opScalars B.scale β k` and at most `Z k`. For an expression `e` whose sums add rows
of one scale, of scale `g`, whose entries at the exact leaves and scalars are `x q`: the
entries of `e` at these integers, over `2 ^ g`, are within `RowExpr.err1 ε₁ S δ Z e` of `x`,
in the sum over `n ≥ len` slots. -/
theorem sum_abs_coeff_sub_le_of_exact {e : RowExpr ℕ ℕ} {g : ℕ} {x : ℕ → ℝ}
    (he : RowExpr.Scaled opLeafScale opScalarScale e)
    (hg : RowExpr.scale opLeafScale opScalarScale e = g)
    (hx : ∀ q, RowExpr.coeff (opLeafLen L K) (opLeaves B A c β) (opScalars B.scale β) e q = x q)
    (hρ : ∀ i, ∑ q ∈ range (opLeafLen L K i),
      |(cl i q : ℝ) / 2 ^ opLeafScale i - opLeaves B A c β i q| ≤ ε₁ i)
    (hS : ∀ i, ∑ q ∈ range (opLeafLen L K i), |(cl i q : ℝ) / 2 ^ opLeafScale i| ≤ S i)
    (hζ : ∀ k, |(z k : ℝ) / 2 ^ opScalarScale k - opScalars B.scale β k| ≤ δ k)
    (hZ : ∀ k, |(z k : ℝ) / 2 ^ opScalarScale k| ≤ Z k)
    (hn : RowExpr.len (opLeafLen L K) e ≤ n) :
    ∑ q ∈ range n,
        |((RowExpr.coeff (opLeafLen L K) cl z e q : ℤ) : ℝ) / 2 ^ g - x q| ≤
      RowExpr.err1 ε₁ S δ Z e := by
  have h := RowExpr.sum_abs_cast_coeff_div_sub_le hρ hS hζ hZ e he hn
  refine le_of_eq_of_le (sum_congr rfl fun q _ ↦ ?_) h
  rw [hx q, hg]

variable (hs : B.scale ≠ 0)
  (hρ : ∀ i, ∑ q ∈ range (opLeafLen L K i),
    |(cl i q : ℝ) / 2 ^ opLeafScale i - opLeaves B A c β i q| ≤ ε₁ i)
  (hS : ∀ i, ∑ q ∈ range (opLeafLen L K i), |(cl i q : ℝ) / 2 ^ opLeafScale i| ≤ S i)
  (hζ : ∀ k, |(z k : ℝ) / 2 ^ opScalarScale k - opScalars B.scale β k| ≤ δ k)
  (hZ : ∀ k, |(z k : ℝ) / 2 ^ opScalarScale k| ≤ Z k)
include hs hρ hS hζ hZ

/-- **The radial velocity row of integer leaves against the exact row.** Under the hypotheses
`hρ`, `hS`, `hζ`, `hZ` of `sum_abs_coeff_sub_le_of_exact` on the integer leaves and scalars and
`B.scale ≠ 0`: the entries of `velExpr0 K` at these integers, over `2 ^ 222`, are within
`RowExpr.err1 ε₁ S δ Z (velExpr0 K)` of `B.scale ^ 2` times the radial velocity row less the
table, in the sum over `n ≥ len` slots. -/
theorem sum_abs_coeff_velExpr0_sub_le (hn : RowExpr.len (opLeafLen L K) (velExpr0 K) ≤ n) :
    ∑ q ∈ range n,
        |((RowExpr.coeff (opLeafLen L K) cl z (velExpr0 K) q : ℤ) : ℝ) / 2 ^ 222 -
          B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 0 β q| ≤
      RowExpr.err1 ε₁ S δ Z (velExpr0 K) :=
  sum_abs_coeff_sub_le_of_exact B A c (scaled_velExpr0 K) (scale_velExpr0 K)
    (coeff_velExpr0 B A c hs β) hρ hS hζ hZ hn

/-- **The polar velocity row of integer leaves against the exact row**: the statement of
`sum_abs_coeff_velExpr0_sub_le` for `velExpr1 K` and the polar row. -/
theorem sum_abs_coeff_velExpr1_sub_le (hn : RowExpr.len (opLeafLen L K) (velExpr1 K) ≤ n) :
    ∑ q ∈ range n,
        |((RowExpr.coeff (opLeafLen L K) cl z (velExpr1 K) q : ℤ) : ℝ) / 2 ^ 222 -
          B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 1 β q| ≤
      RowExpr.err1 ε₁ S δ Z (velExpr1 K) :=
  sum_abs_coeff_sub_le_of_exact B A c (scaled_velExpr1 K) (scale_velExpr1 K)
    (coeff_velExpr1 B A c hs β) hρ hS hζ hZ hn

/-- **The azimuthal velocity row of integer leaves against the exact row**: the statement of
`sum_abs_coeff_velExpr0_sub_le` for `velExpr2 K` and the azimuthal row. -/
theorem sum_abs_coeff_velExpr2_sub_le (hn : RowExpr.len (opLeafLen L K) (velExpr2 K) ≤ n) :
    ∑ q ∈ range n,
        |((RowExpr.coeff (opLeafLen L K) cl z (velExpr2 K) q : ℤ) : ℝ) / 2 ^ 222 -
          B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 2 β q| ≤
      RowExpr.err1 ε₁ S δ Z (velExpr2 K) :=
  sum_abs_coeff_sub_le_of_exact B A c (scaled_velExpr2 K) (scale_velExpr2 K)
    (coeff_velExpr2 B A c hs β) hρ hS hζ hZ hn

end Rows

/-! ### The scalars, the rows and the caps of a program -/

/-- Bounds of the absolute values of the five scalars of the row expressions of a program
over their grids, at the scale `22`: the exact sizes `22`, `22`, `1`, `2`, `11` and the
distances `opScalarErr`. -/
def opScalarSize (k : ℕ) : ℝ :=
  match k with
  | 0 => 22 + 45 / 2 ^ 62
  | 1 => 22 + 22 / 2 ^ 62
  | 2 => 1
  | 3 => 2
  | 4 => 11 + 11 / 2 ^ 62
  | _ => 0

/-- A value chosen by a test is at most `m` if both choices are. -/
theorem cond_le_of_le {b : Bool} {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) : cond b x y ≤ m := by
  cases b
  · exact hy
  · exact hx

namespace OperatorKernel

variable (K : OperatorKernel)

/-- **The sizes of the five scalars of the row expressions of a program**: over their grids
they are at most `opScalarSize` in absolute value, for node words of `β`. -/
theorem abs_scal_div_le {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) (k : ℕ) :
    |(K.scal a k : ℝ) / 2 ^ opScalarScale k| ≤ opScalarSize k := by
  match k with
  | 0 =>
    change |(K.c0 a : ℝ) / 2 ^ 62| ≤ 22 + 45 / 2 ^ 62
    have h1 : |22 * Real.sin β * Real.cos β| ≤ 22 := by
      have h2 := abs_le.mp (abs_mul_le_of_abs_le_one hw.hs hw.hc)
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    exact abs_le_add_of_abs_sub_le h1 (abs_nodeC0_sub_le hw)
  | 1 =>
    change |(K.c1 a : ℝ) / 2 ^ 62| ≤ 22 + 22 / 2 ^ 62
    have h1 : |22 * Real.cos β| ≤ 22 := by
      have h2 := abs_le.mp hw.hc
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    exact abs_le_add_of_abs_sub_le h1
      (abs_mul_cosWord_sub_le hw (k := 22) (w := 22) (by norm_num) (by norm_num))
  | 2 =>
    change |((-1 : ℤ) : ℝ) / 2 ^ 0| ≤ 1
    norm_num
  | 3 =>
    change |((2 : ℤ) : ℝ) / 2 ^ 0| ≤ 2
    norm_num
  | 4 =>
    change |(K.c4 a : ℝ) / 2 ^ 62| ≤ 11 + 11 / 2 ^ 62
    have h1 : |11 * Real.cos β| ≤ 11 := by
      have h2 := abs_le.mp hw.hc
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    exact abs_le_add_of_abs_sub_le h1
      (abs_mul_cosWord_sub_le hw (k := 11) (w := 11) (by norm_num) (by norm_num))
  | n + 5 =>
    change |((0 : ℤ) : ℝ) / 2 ^ opScalarScale (n + 5)| ≤ 0
    norm_num

section ProgramRows

variable {M N Kt : ℕ} (B : DecayingCoefficients M K.L) (A : CandidateCoefficients N K.K)
  (c : Fin 3 → Fin (Kt + 1) → Fin K.L → ℝ) {a : ℕ} {β : ℝ} {cl : ℕ → ℕ → ℤ} {ε₁ S : ℕ → ℝ}
  {n : ℕ}
  (hB : B.scale = 22) (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
  (hρ : ∀ i, ∑ q ∈ range (opLeafLen K.L K.K i),
    |(cl i q : ℝ) / 2 ^ opLeafScale i - opLeaves B A c β i q| ≤ ε₁ i)
  (hS : ∀ i, ∑ q ∈ range (opLeafLen K.L K.K i), |(cl i q : ℝ) / 2 ^ opLeafScale i| ≤ S i)
include hB hw hρ hS

/-- **The radial velocity row of a program against the exact row.** For a field of the scale
`22` (`hB`), node words of `β` (`hw`), and integer leaves `cl i` within `ε₁ i` of the exact
leaves over their grids (`hρ`) with sizes at most `S i` (`hS`): the entries of `velExpr0 K.K`
at the leaves `cl` and at the scalars `K.scal a` of the program (the entries of
`K.velRow a j 0` when the leaves of the program are the packed rows of `cl`), over `2 ^ 222`,
are within `RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExpr0 K.K)` of `B.scale ^ 2` times
the radial velocity row less the table, in the sum over `n ≥ len` slots. -/
theorem sum_abs_velRow_zero_sub_le (hn : RowExpr.len (opLeafLen K.L K.K) (velExpr0 K.K) ≤ n) :
    ∑ q ∈ range n,
        |((RowExpr.coeff (opLeafLen K.L K.K) cl (K.scal a) (velExpr0 K.K) q : ℤ) : ℝ) /
            2 ^ 222 - B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 0 β q| ≤
      RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExpr0 K.K) :=
  sum_abs_coeff_velExpr0_sub_le B A c (by rw [hB]; norm_num) hρ hS
    (fun k ↦ by rw [hB]; exact K.abs_scal_sub_opScalars_le hw k) (K.abs_scal_div_le hw) hn

/-- **The polar velocity row of a program against the exact row**: the statement of
`sum_abs_velRow_zero_sub_le` for `velExpr1 K.K` and the polar row. -/
theorem sum_abs_velRow_one_sub_le (hn : RowExpr.len (opLeafLen K.L K.K) (velExpr1 K.K) ≤ n) :
    ∑ q ∈ range n,
        |((RowExpr.coeff (opLeafLen K.L K.K) cl (K.scal a) (velExpr1 K.K) q : ℤ) : ℝ) /
            2 ^ 222 - B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 1 β q| ≤
      RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExpr1 K.K) :=
  sum_abs_coeff_velExpr1_sub_le B A c (by rw [hB]; norm_num) hρ hS
    (fun k ↦ by rw [hB]; exact K.abs_scal_sub_opScalars_le hw k) (K.abs_scal_div_le hw) hn

/-- **The azimuthal velocity row of a program against the exact row**: the statement of
`sum_abs_velRow_zero_sub_le` for `velExpr2 K.K` and the azimuthal row. -/
theorem sum_abs_velRow_two_sub_le (hn : RowExpr.len (opLeafLen K.L K.K) (velExpr2 K.K) ≤ n) :
    ∑ q ∈ range n,
        |((RowExpr.coeff (opLeafLen K.L K.K) cl (K.scal a) (velExpr2 K.K) q : ℤ) : ℝ) /
            2 ^ 222 - B.scale ^ 2 * evVelRow B A (tableLaurentRow c) 2 β q| ≤
      RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExpr2 K.K) :=
  sum_abs_coeff_velExpr2_sub_le B A c (by rw [hB]; norm_num) hρ hS
    (fun k ↦ by rw [hB]; exact K.abs_scal_sub_opScalars_le hw k) (K.abs_scal_div_le hw) hn

end ProgramRows

/-- A leaf has at most as many slots as a velocity row. -/
theorem opLeafLen_le_nX (i : ℕ) : opLeafLen K.L K.K i ≤ K.nX := by
  have hX : K.nX = 4 * (K.L + K.K) + 3 := rfl
  rw [hX]
  unfold opLeafLen
  exact cond_le_of_le (by omega)
    (cond_le_of_le (by omega) (cond_le_of_le (by omega) (by omega)))

/-- **The size of a leaf of a program from its cap.** If the leaf `i` of the field `j` at the
node `a` is the packed row of the integers `cl`, of absolute value at most `2 ^ g` with
`g + 1 < W` and `nX 2 ^ g < 2 ^ W - 1`, and the sum of absolute values that the check of the
row computes on the `nX` slots is at most the cap `K.cap i`, then the sum of the absolute
values of `cl q` over the grid of the leaf is at most the cap over that grid. -/
theorem sum_abs_leaf_div_le {a j i g : ℕ} {cl : ℕ → ℤ}
    (hl : K.leaf a j i = zPack K.W (opLeafLen K.L K.K i) cl) (hg : g + 1 < K.W)
    (hc : ∀ q < opLeafLen K.L K.K i, |cl q| ≤ 2 ^ g) (hX : K.nX * 2 ^ g < 2 ^ K.W - 1)
    (hcap : zAbsSum K.W K.nX (K.leaf a j i) ≤ K.cap i) :
    ∑ q ∈ range (opLeafLen K.L K.K i), |(cl q : ℝ) / 2 ^ opLeafScale i| ≤
      (K.cap i : ℝ) / 2 ^ opLeafScale i := by
  rw [hl] at hcap
  have h1 := zAbsSum_zPack_of_le hg (K.opLeafLen_le_nX i) hc hX
  have h2 : ∑ q ∈ range (opLeafLen K.L K.K i), |cl q| ≤ ((K.cap i : ℕ) : ℤ) := by
    rw [← h1]
    exact_mod_cast hcap
  have h3 := sum_abs_intCast_div_le (g := opLeafScale i) h2
  rw [Int.cast_natCast] at h3
  exact h3

end OperatorKernel

/-! ### The number of slots of the three expressions -/

/-- The radial expression has at most `2 (2L + 2K + 1) + 1` slots. -/
theorem len_velExpr0_le (L K : ℕ) :
    RowExpr.len (opLeafLen L K) (velExpr0 K) ≤ 2 * (2 * L + 2 * K + 1) + 1 := by
  have e0 : opLeafLen L K 0 = 4 * L + 1 := rfl
  have e3 : opLeafLen L K 3 = 4 * L + 1 := rfl
  have e4 : opLeafLen L K 4 = 4 * L + 1 := rfl
  have e5 : opLeafLen L K 5 = 4 * L + 1 := rfl
  have e6 : opLeafLen L K 6 = 4 * L + 1 := rfl
  have e9 : opLeafLen L K 9 = 4 * L + 1 := rfl
  have e13 : opLeafLen L K 13 = 4 * K + 1 := rfl
  have e14 : opLeafLen L K 14 = 4 * K + 1 := rfl
  have e15 : opLeafLen L K 15 = 4 * K + 1 := rfl
  have e16 : opLeafLen L K 16 = 4 * K + 1 := rfl
  have e19 : opLeafLen L K 19 = 4 * K + 1 := rfl
  have e24 : opLeafLen L K 24 = 4 * L + 1 := rfl
  simp only [velExpr0, prodE, widenE, RowExpr.len, e0, e3, e4, e5, e6, e9, e13, e14, e15, e16,
    e19, e24]
  omega

/-- The polar expression has at most `2 (2L + 2K + 1) + 1` slots. -/
theorem len_velExpr1_le (L K : ℕ) :
    RowExpr.len (opLeafLen L K) (velExpr1 K) ≤ 2 * (2 * L + 2 * K + 1) + 1 := by
  have e1 : opLeafLen L K 1 = 4 * L + 1 := rfl
  have e3 : opLeafLen L K 3 = 4 * L + 1 := rfl
  have e4 : opLeafLen L K 4 = 4 * L + 1 := rfl
  have e5 : opLeafLen L K 5 = 4 * L + 1 := rfl
  have e7 : opLeafLen L K 7 = 4 * L + 1 := rfl
  have e10 : opLeafLen L K 10 = 4 * L + 1 := rfl
  have e12 : opLeafLen L K 12 = 4 * L + 1 := rfl
  have e13 : opLeafLen L K 13 = 4 * K + 1 := rfl
  have e14 : opLeafLen L K 14 = 4 * K + 1 := rfl
  have e15 : opLeafLen L K 15 = 4 * K + 1 := rfl
  have e17 : opLeafLen L K 17 = 4 * K + 1 := rfl
  have e20 : opLeafLen L K 20 = 4 * K + 1 := rfl
  have e22 : opLeafLen L K 22 = 4 * K + 1 := rfl
  have e23 : opLeafLen L K 23 = 3 := rfl
  have e25 : opLeafLen L K 25 = 4 * L + 1 := rfl
  simp only [velExpr1, prodE, prodCosE, widenE, RowExpr.len, e1, e3, e4, e5, e7, e10, e12, e13,
    e14, e15, e17, e20, e22, e23, e25]
  omega

/-- The azimuthal expression has at most `2 (2L + 2K + 1) + 1` slots. -/
theorem len_velExpr2_le (L K : ℕ) :
    RowExpr.len (opLeafLen L K) (velExpr2 K) ≤ 2 * (2 * L + 2 * K + 1) + 1 := by
  have e2 : opLeafLen L K 2 = 4 * L + 1 := rfl
  have e3 : opLeafLen L K 3 = 4 * L + 1 := rfl
  have e4 : opLeafLen L K 4 = 4 * L + 1 := rfl
  have e5 : opLeafLen L K 5 = 4 * L + 1 := rfl
  have e8 : opLeafLen L K 8 = 4 * L + 1 := rfl
  have e11 : opLeafLen L K 11 = 4 * L + 1 := rfl
  have e12 : opLeafLen L K 12 = 4 * L + 1 := rfl
  have e13 : opLeafLen L K 13 = 4 * K + 1 := rfl
  have e14 : opLeafLen L K 14 = 4 * K + 1 := rfl
  have e15 : opLeafLen L K 15 = 4 * K + 1 := rfl
  have e18 : opLeafLen L K 18 = 4 * K + 1 := rfl
  have e21 : opLeafLen L K 21 = 4 * K + 1 := rfl
  have e22 : opLeafLen L K 22 = 4 * K + 1 := rfl
  have e23 : opLeafLen L K 23 = 3 := rfl
  have e26 : opLeafLen L K 26 = 4 * L + 1 := rfl
  simp only [velExpr2, prodE, prodCosE, widenE, RowExpr.len, e2, e3, e4, e5, e8, e11, e12, e13,
    e14, e15, e18, e21, e22, e23, e26]
  omega

end NavierStokes.Nonuniqueness.Exact.InverseResidual
