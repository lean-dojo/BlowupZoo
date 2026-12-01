/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowBound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafPast
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVelFamily
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorPressCut
import Mathlib.Tactic.NormNum

/-!
# The rows of the program of the November record near the exact rows, from the leaves

## Motivation

`November.even_residual_le_of_rowsNear` gives the bound (4.77) of arXiv:2509.25116v3 (p. 43) from
`OpRowsNear j i ex ey` at every mesh row `i` of every field `j`: five integer rows of the
program of the November record with parities, sizes and distances from the exact rows. The
program builds these rows from 27 leaves and five scalars. Which statements about the leaves
of one mesh row give `OpRowsNear`, and with which numbers?

## The idea

Top down. The three velocity rows are the family `opVelCoeff` of the entries of the three row
expressions at the integer leaves and at the scalars of the node; their packed form, parity
and distance are the statements of `OperatorVelFamily.lean`, fed with the leaves as packed
rows, the parities of the leaves, their sizes `S` and their distances `ε₁` from the exact
leaves, and with the two words of the node for the scalars. The distance of the family is
`RowExpr.err1` of the three expressions over `22²`, so one number `E` above the three values
with `E / 22² ≤ ex` is asked. The size `2^235` of a row is the cap of the check of the row in
the kernel (`opKernel_sizeGuards`), not a number computed from the sizes of the leaves: those
multiply to far more. The check reads the sum of the absolute values from the packed row, which
is right once every entry is at most `2^300` in absolute value, and that crude bound is what
`RowExpr.size` is asked for. A pressure row is the row of the entries `2^62 ∑_l s_l Λ_l k`;
what the rows need of it is one record `OpPressNear`. A leaf past the 26th does not exist: its
packed row, the exact leaf and the integers are zero, so the statements about the leaves are
asked for the 27 leaves only (`OpLeafNear`).

The rows live on the grid `2^-222`, and `222 = 80 + 80 + 62`. A leaf moved up is `2^62` times
a series of a vector of scalars (grid `2^-80`) on stored angular rows (grid `2^-80`). A product
term of a row is a rounded series of the field times a rounded series of the profile (grid
`2^-80` each) times a scalar of the node (grid `2^-62`), as the expression `velExpr0` shows
(`Exact/InverseResidual/OperatorExprs.lean`). The factor `22` of the statements is the scale
of the 18 fields (`operatorEven_scale`).

## Main results

One example (the November data), conditional on its hypotheses.

* `opKernel_nodeWords`: the two words of every node of the record are node words of
  `betaNode 1410 a` (no hypothesis).
* `opField_of_lt`, `opField_fin`: the field `opField j` of the statements about the first
  stages is `operatorEven j` (no hypothesis).
* `opKernel_W_gt`, `opKernel_nX_mul_lt`: `301 < 640` and `2003 · 2^300 < 2^640 - 1`, the fit of
  a row with entries of absolute value at most `2^300`; `opKernel_caps_cast`: the two caps of
  the rows are `2^235`.
* `opKernel_sum_abs_le`: for a packed row of at most `2003` slots with integers of absolute
  value at most `2^300`, the absolute values sum to at most `2^235` when the check of the
  kernel on the packed row passes with a cap `2^235`.
* `OpPressNear` (structure): what the rows need of one pressure row.
* `opRowsNear_of_leaves`: `OpRowsNear j i ex ey` from the four statements about every leaf
  index, the two numbers of the velocity rows and the records of the two pressure rows.
* `OpLeafNear` (structure), `opRowsNear_of_leafRecords`: the same from one record for each of
  the 27 leaves.

## Relations

`OpRowsNear` (`ExactCert/OperatorRows/RowBound.lean`);
`OperatorKernel.velRow_eq_zPack_opVelCoeff`, `hasLaurentParity_opVelCoeff`,
`sum_abs_opVelCoeff_le`, `sum_abs_scaledRow_opVelCoeff_sub_le`
(`Exact/InverseResidual/OperatorVelFamily.lean`); `zPack_opPressCoeff`,
`hasLaurentParity_opPressCoeff`, `sum_abs_scaledRow_opPressCoeff_sub_le`, `opPressCoeff_of_lt`
(`Exact/InverseResidual/OperatorPressCut.lean`); `OperatorKernel.abs_scal_sub_opScalars_le`
(`Exact/InverseResidual/OperatorLeafNear.lean`), `OperatorKernel.abs_scal_div_le`
(`Exact/InverseResidual/OperatorRowNear.lean`); `operatorEven_scale`
(`Exact/Candidates/ResidualSplit.lean`); `nodeWords_of_abs_sub_le`
(`Exact/InverseResidual/OperatorLeafNear.lean`), `abs_sin_betaNode_sub_le`,
`abs_cos_betaNode_sub_le` (`Exact/InverseResidual/NodeModes.lean`), `opKernel_wordsSound`,
`opKernel_sizeGuards` (`ExactCert/OperatorRows/Instance.lean`); `OperatorKernel.leaf_of_le`,
`opLeaves_of_le` (`Exact/InverseResidual/OperatorLeafPast.lean`); SymLean `zPack_congr`,
`zPack_zero`; `sum_abs_le_of_zAbsSum_zPack_le` (`Upstream/SymLean/Numerics/RowExprSize.lean`).
The records are proved in `LeafRounded.lean` and `LeafMoved.lean`, and put together in
`EvenResidualBound.lean`.

## What stays open

Nothing in this module: its statements are conditional and their hypotheses are named. The
records of the 27 leaves and of the two pressure rows of the November record are proved in the
modules that follow.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode NodeWords)
open NavierStokes.Nonuniqueness.EvenResidual
open PDE.Analysis

/-! ### The node words of the record -/

/-- **The two words of every node of the November record are node words**: the signed words
`opKernel.sinB a`, `opKernel.cosB a` over `2^62` are within `2⁻⁶²` of the sine and the cosine
of `betaNode 1410 a`, by the soundness of the words of the mesh. This is the hypothesis `hw`
of `opRowsNear_of_leaves`; `opRowsNear_of_leafRecords` supplies it. -/
theorem opKernel_nodeWords (a : ℕ) :
    NodeWords (opKernel.sinB a) (opKernel.cosB a) (Real.sin (betaNode 1410 a))
      (Real.cos (betaNode 1410 a)) :=
  nodeWords_of_abs_sub_le (abs_sin_betaNode_sub_le (by decide) opKernel_wordsSound a)
    (abs_cos_betaNode_sub_le (by decide) opKernel_wordsSound a)

/-! ### The field of the statements about the first stages -/

/-- The field `opField j` of the statements about the first stages of the record is
`operatorEven ⟨j, hj⟩`, for an index `j < 18`. -/
theorem opField_of_lt {j : ℕ} (hj : j < 18) : opField j = operatorEven ⟨j, hj⟩ := by
  rw [opField, dite_eq_left hj]

/-- The field `opField j` at the index of a field `j : Fin 18` is `operatorEven j`. -/
theorem opField_fin (j : Fin 18) : opField j = operatorEven j :=
  opField_of_lt j.isLt

/-! ### The fit of a row, and what the rows need of a pressure row -/

/-- The slots of the record are wide enough for entries of absolute value at most `2^300`. -/
theorem opKernel_W_gt : 300 + 1 < opKernel.W := by
  rw [show opKernel.W = 640 from rfl]
  norm_num

-- The fit of the rows compares `2003 · 2^300` with `2^640`, above the default limit `256` up to
-- which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- **A row of the record with entries of absolute value at most `2^300` fits its slots**:
`2003 · 2^300 < 2^640 - 1`, the hypothesis under which the check of the kernel reads the sum of
the absolute values of a packed row of `2003` slots of `640` bits. -/
theorem opKernel_nX_mul_lt : opKernel.nX * 2 ^ 300 < 2 ^ opKernel.W - 1 := by
  rw [show opKernel.nX = 2003 from rfl, show opKernel.W = 640 from rfl]
  norm_num

/-- The caps of the velocity rows and of the pressure rows of the record are `2^235`, as
integers. -/
theorem opKernel_caps_cast :
    ((opKernel.capX : ℕ) : ℤ) = 2 ^ 235 ∧ ((opKernel.capY : ℕ) : ℤ) = 2 ^ 235 := by
  have h : (((2 : ℕ) ^ 235 : ℕ) : ℤ) = 2 ^ 235 := by push_cast
  exact ⟨h, h⟩

/-- **The size of a packed row of the record from the cap of its check.** Let a row of
`n ≤ 2003` slots be the packed row of integers `c` of absolute value at most `2^300`, and let
the sum of absolute values that the check of the kernel computes on the packed row be at most
a cap equal to `2^235`. Then the absolute values of the integers sum to at most `2^235`. This
is how the sizes of the velocity rows and of the pressure rows are read from the kernel. -/
theorem opKernel_sum_abs_le {n cap : ℕ} (hn : n ≤ opKernel.nX) {c : ℕ → ℤ}
    (hc : ∀ q < n, |c q| ≤ 2 ^ 300) (hcap₀ : ((cap : ℕ) : ℤ) = 2 ^ 235)
    (hcap : zAbsSum opKernel.W opKernel.nX (zPack opKernel.W n c) ≤ cap) :
    ∑ q ∈ range n, |c q| ≤ 2 ^ 235 :=
  le_of_le_of_eq (sum_abs_le_of_zAbsSum_zPack_le opKernel_W_gt hn hc opKernel_nX_mul_lt hcap)
    hcap₀

/-- **What the rows need of one pressure row.** For the pressure row `k` of the field `j` at
the mesh row `i` of the November record, integer scalars `s`, integer rows `Λ`, an exact row
`X` and a distance `Ey`: the row of the program is the packed row of `2^62 ∑_l s_l Λ_l q` on
`601` slots; the nonzero `Λ_l q` sit at even slots; the sum of the absolute values of the
entries is at most `2^235`; and the entries over `2^222` lie within `Ey` of `22 X` in the sum
of absolute values, where `22` is the scale of the fields (`operatorEven_scale`). -/
structure OpPressNear (j : Fin 18) (i : Fin (1410 + 1)) (k : ℕ) (s : ℕ → ℤ) (Λ : ℕ → ℕ → ℤ)
    (X : ℕ → ℝ) (Ey : ℝ) : Prop where
  /-- The pressure row of the program is the packed row of the integers. -/
  packed : opKernel.pressRow i j k = zPack opKernel.W (2 * (2 * 150) + 1) fun q ↦
    2 ^ 62 * ∑ l ∈ range 150, s l * Λ l q
  /-- A nonzero entry of a stored row sits at an even slot. -/
  parity : ∀ l < 150, ∀ q < 2 * (2 * 150) + 1, Λ l q ≠ 0 → q % 2 = 0
  /-- The sum of the absolute values of the entries is at most `2^235`. -/
  size : ∑ q ∈ range (2 * (2 * 150) + 1), |2 ^ 62 * ∑ l ∈ range 150, s l * Λ l q| ≤ 2 ^ 235
  /-- The entries over `2^222` are within `Ey` of `22` times the exact row, in the sum of
  absolute values. -/
  near : ∑ q ∈ range (2 * (2 * 150) + 1),
    |((2 ^ 62 * ∑ l ∈ range 150, s l * Λ l q : ℤ) : ℝ) / 2 ^ 222 - 22 * X q| ≤ Ey

/-! ### The rows from statements about every leaf index -/

/-- **The rows of the program near the exact rows, from the leaves.** At the mesh row `i` of
the field `j` of the November record, let

* `hw`: the words of the node be node words of `β_i = betaNode 1410 i`;
* `hx`, `hc`, `hρ`, `hS`: every leaf be the packed row of integers `cl l`, whose nonzero
  entries below the length sit at slots of the parity `opLeafParity l`, which over the grid of
  the leaf lie within `ε₁ l` of the exact leaf in the sum of absolute values and have a sum of
  absolute values of at most `S l`;
* `hE`, `hex`: `E` be at least `RowExpr.err1 ε₁ S opScalarErr opScalarSize` of the three row
  expressions, with `E / 22² ≤ ex`;
* `hSx`: `2^222 RowExpr.size S opScalarSize` of the three expressions be at most `2^300` (a
  crude bound of the entries; the size `2^235` of the rows is the cap of the kernel);
* `hp0`, `hp1`, `hey`: the two pressure rows have records `OpPressNear` with the exact rows
  `evPressRow0`, `evPressRow1` and a distance `Ey` with `Ey / 22 ≤ ey`.

Then `OpRowsNear j i ex ey` holds, with the velocity rows `opVelCoeff` and the pressure rows
`opPressCoeff`. -/
theorem opRowsNear_of_leaves (j : Fin 18) (i : Fin (1410 + 1)) {ex ey E Ey : ℝ}
    {cl : ℕ → ℕ → ℤ} {ε₁ S : ℕ → ℝ} {s0 s1 : ℕ → ℤ} {Λ0 Λ1 : ℕ → ℕ → ℤ}
    (hw : NodeWords (opKernel.sinB i) (opKernel.cosB i) (Real.sin (betaNode 1410 i))
      (Real.cos (betaNode 1410 i)))
    (hx : ∀ l, opKernel.leaf i j l = zPack opKernel.W (opLeafLen 150 350 l) (cl l))
    (hc : ∀ l, ∀ q < opLeafLen 150 350 l, cl l q ≠ 0 → q % 2 = opLeafParity l)
    (hρ : ∀ l, ∑ q ∈ range (opLeafLen 150 350 l),
      |(cl l q : ℝ) / 2 ^ opLeafScale l - opLeaves (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (betaNode 1410 i) l q| ≤ ε₁ l)
    (hS : ∀ l, ∑ q ∈ range (opLeafLen 150 350 l), |(cl l q : ℝ) / 2 ^ opLeafScale l| ≤ S l)
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExprOf 350 k) ≤ E)
    (hex : E / 22 ^ 2 ≤ ex)
    (hSx : ∀ k : Fin 3,
      2 ^ 222 * RowExpr.size S opScalarSize (velExprOf 350 k) ≤ ((2 ^ 300 : ℤ) : ℝ))
    (hp0 : OpPressNear j i 0 s0 Λ0 (evPressRow0 (operatorEven j) (betaNode 1410 i)) Ey)
    (hp1 : OpPressNear j i 1 s1 Λ1 (evPressRow1 (operatorEven j) (betaNode 1410 i)) Ey)
    (hey : Ey / 22 ≤ ey) : OpRowsNear j i ex ey := by
  have hB : (operatorEven j).scale = 22 := operatorEven_scale j
  have hs : 0 < (operatorEven j).scale := operatorEven_scale_pos j
  have hζ : ∀ k, |(opKernel.scal i k : ℝ) / 2 ^ opScalarScale k -
      opScalars (operatorEven j).scale (betaNode 1410 i) k| ≤ opScalarErr k := fun k ↦ by
    rw [hB]
    exact opKernel.abs_scal_sub_opScalars_le hw k
  have hZ : ∀ k, |(opKernel.scal i k : ℝ) / 2 ^ opScalarScale k| ≤ opScalarSize k :=
    opKernel.abs_scal_div_le hw
  unfold OpRowsNear
  refine ⟨opVelCoeff 150 350 cl (opKernel.scal i),
    opPressCoeff (2 * (2 * 150) + 1) 62 150 s0 Λ0,
    opPressCoeff (2 * (2 * 150) + 1) 62 150 s1 Λ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact opKernel.velRow_eq_zPack_opVelCoeff hx 0
  · exact opKernel.velRow_eq_zPack_opVelCoeff hx 1
  · exact opKernel.velRow_eq_zPack_opVelCoeff hx 2
  · exact hp0.packed.trans (zPack_opPressCoeff opKernel.W).symm
  · exact hp1.packed.trans (zPack_opPressCoeff opKernel.W).symm
  · exact hasLaurentParity_opVelCoeff (opKernel.scal i) hc
  · exact hasLaurentParity_opPressCoeff hp0.parity
  · exact hasLaurentParity_opPressCoeff hp1.parity
  · -- the size of a velocity row is the cap of the kernel; its entries are at most `2^300`
    intro k
    have hcrude := sum_abs_opVelCoeff_le hS hZ hSx k
    have hentry : ∀ q < 2 * (2 * 150 + 2 * 350 + 1) + 1,
        |opVelCoeff 150 350 cl (opKernel.scal i) k q| ≤ 2 ^ 300 := fun q hq ↦
      (single_le_sum (fun q _ ↦ abs_nonneg (opVelCoeff 150 350 cl (opKernel.scal i) k q))
        (mem_range.mpr hq)).trans hcrude
    have hcap := (opKernel_sizeGuards (Nat.le_of_lt_succ i.isLt) j.isLt).2.1 k k.isLt
    rw [opKernel.velRow_eq_zPack_opVelCoeff hx k] at hcap
    have hn : 2 * (2 * opKernel.L + 2 * opKernel.K + 1) + 1 ≤ opKernel.nX := Nat.le_of_eq rfl
    exact opKernel_sum_abs_le hn hentry opKernel_caps_cast.1 hcap
  · exact le_of_eq_of_le (sum_congr rfl fun k hk ↦ by
      rw [opPressCoeff_of_lt (mem_range.mp hk)]) hp0.size
  · exact le_of_eq_of_le (sum_congr rfl fun k hk ↦ by
      rw [opPressCoeff_of_lt (mem_range.mp hk)]) hp1.size
  · intro k
    have h := sum_abs_scaledRow_opVelCoeff_sub_le (operatorEven j) profile
      (tableCoeffs inverseTableLayout inverseTableRow j) hs hρ hS hζ hZ hE k
    rw [hB] at h
    exact h.trans hex
  · exact (sum_abs_scaledRow_opPressCoeff_sub_le (by norm_num) hp0.near).trans hey
  · exact (sum_abs_scaledRow_opPressCoeff_sub_le (by norm_num) hp1.near).trans hey

/-! ### The rows from one record for each of the 27 leaves -/

/-- **What the rows need of one leaf.** For the leaf `l` of the field `j` at the mesh row `i`
of the November record, integers `c`, a distance `ε` and a size `S`: the leaf is the packed
row of `c`; the nonzero entries below the length sit at slots of the parity of the leaf; over
the grid of the leaf the entries lie within `ε` of the exact leaf in the sum of absolute
values; and their sum of absolute values is at most `S`. The grid of the leaf is
`2^-opLeafScale l`: `2^-222` for the leaves moved up (`0, 1, 2` and `24, 25, 26`), `2^-80` for
the rounded series (`3` to `22`) and `1` for the row of `2 cos θ` (`23`). -/
structure OpLeafNear (j : Fin 18) (i : Fin (1410 + 1)) (l : ℕ) (c : ℕ → ℤ) (ε S : ℝ) :
    Prop where
  /-- The leaf of the program is the packed row of the integers. -/
  packed : opKernel.leaf i j l = zPack opKernel.W (opLeafLen 150 350 l) c
  /-- A nonzero entry below the length sits at a slot of the parity of the leaf. -/
  parity : ∀ q < opLeafLen 150 350 l, c q ≠ 0 → q % 2 = opLeafParity l
  /-- The entries over the grid of the leaf are within `ε` of the exact leaf, in the sum of
  absolute values. -/
  near : ∑ q ∈ range (opLeafLen 150 350 l),
    |(c q : ℝ) / 2 ^ opLeafScale l - opLeaves (operatorEven j) profile
      (tableCoeffs inverseTableLayout inverseTableRow j) (betaNode 1410 i) l q| ≤ ε
  /-- The sum of the absolute values of the entries over the grid of the leaf is at most `S`. -/
  size : ∑ q ∈ range (opLeafLen 150 350 l), |(c q : ℝ) / 2 ^ opLeafScale l| ≤ S

/-- **The rows of the program near the exact rows, from the 27 leaf records.** The statement
of `opRowsNear_of_leaves` with the four statements about the leaves asked for the indices
`l < 27` only, as records `OpLeafNear j i l (cl l) (ε₁ l) (S l)` (`h27`), and without the
hypothesis on the node words (`opKernel_nodeWords`). For the indices from `27` on the integers
are chosen zero (`hcl`) and the numbers `ε₁ l`, `S l` not negative (`hε`, `hS0`); the leaf of
the program and the exact leaf are zero there (`OperatorKernel.leaf_of_le`, `opLeaves_of_le`). -/
theorem opRowsNear_of_leafRecords (j : Fin 18) (i : Fin (1410 + 1)) {ex ey E Ey : ℝ}
    {cl : ℕ → ℕ → ℤ} {ε₁ S : ℕ → ℝ} {s0 s1 : ℕ → ℤ} {Λ0 Λ1 : ℕ → ℕ → ℤ}
    (h27 : ∀ l < 27, OpLeafNear j i l (cl l) (ε₁ l) (S l))
    (hcl : ∀ l, 27 ≤ l → ∀ q, cl l q = 0)
    (hε : ∀ l, 27 ≤ l → 0 ≤ ε₁ l) (hS0 : ∀ l, 27 ≤ l → 0 ≤ S l)
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExprOf 350 k) ≤ E)
    (hex : E / 22 ^ 2 ≤ ex)
    (hSx : ∀ k : Fin 3,
      2 ^ 222 * RowExpr.size S opScalarSize (velExprOf 350 k) ≤ ((2 ^ 300 : ℤ) : ℝ))
    (hp0 : OpPressNear j i 0 s0 Λ0 (evPressRow0 (operatorEven j) (betaNode 1410 i)) Ey)
    (hp1 : OpPressNear j i 1 s1 Λ1 (evPressRow1 (operatorEven j) (betaNode 1410 i)) Ey)
    (hey : Ey / 22 ≤ ey) : OpRowsNear j i ex ey := by
  have hexact : ∀ l, 27 ≤ l → ∀ q, opLeaves (operatorEven j) profile
      (tableCoeffs inverseTableLayout inverseTableRow j) (betaNode 1410 i) l q = 0 :=
    fun l hl q ↦ by rw [opLeaves_of_le _ _ _ _ hl, Pi.zero_apply]
  refine opRowsNear_of_leaves j i (cl := cl) (opKernel_nodeWords i) (fun l ↦ ?_)
    (fun l q hq hne ↦ ?_)
    (fun l ↦ ?_) (fun l ↦ ?_) hE hex hSx hp0 hp1 hey
  · by_cases hl : l < 27
    · exact (h27 l hl).packed
    · have h0 : zPack opKernel.W (opLeafLen 150 350 l) (cl l) = 0 :=
        (zPack_congr fun q _ ↦ hcl l (not_lt.mp hl) q).trans (zPack_zero _ _)
      rw [opKernel.leaf_of_le i j (not_lt.mp hl), h0]
  · by_cases hl : l < 27
    · exact (h27 l hl).parity q hq hne
    · exact absurd (hcl l (not_lt.mp hl) q) hne
  · by_cases hl : l < 27
    · exact (h27 l hl).near
    · refine le_of_eq_of_le (sum_eq_zero fun q _ ↦ ?_) (hε l (not_lt.mp hl))
      rw [hcl l (not_lt.mp hl) q, hexact l (not_lt.mp hl) q, Int.cast_zero, zero_div,
        sub_zero, abs_zero]
  · by_cases hl : l < 27
    · exact (h27 l hl).size
    · refine le_of_eq_of_le (sum_eq_zero fun q _ ↦ ?_) (hS0 l (not_lt.mp hl))
      rw [hcl l (not_lt.mp hl) q, Int.cast_zero, zero_div, abs_zero]

end NavierStokes.Nonuniqueness.Exact.November
